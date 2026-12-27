import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38553 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408225) (lf 8559964871516177481748) (lf 155653)) (node (lf 2885984291) (lf 1080987065200279648) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140421) (lf 15301640256) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407411765419) (lf 1080983764853276736) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 83572212203544) (lf 7453340372176197894166) (lf 614411)) (node (lf 11879702695) (lf 981868287690752024) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1035927976698888236) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 8855464092651374805076) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 15033171975) (lf 1071957877122252832) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 100059853537308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105180088500219139439820828) (lf 981884780365217846) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 140204243271902) (lf 9150639029324633423974) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 828750302635262088) (lf 126452897726522) (lf 111062486171696) (lf 828750302635262088)) (node (lf 14295867589) (lf 1144034160575987740) (lf 14295867589) (lf 14295867589)) (node (lf 13134604253569890156580) (lf 1026937269984591930) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195179) (lf 122054918258696) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7453250299084138692628) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1144040758518464614) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 117661971955796) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1117024657037197376) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112159649513604) (lf 1080947482513244184) (lf 8560289131788860375062) (lf 112159649513604)) (node (lf 91882494649641645491191824) (lf 8634031073187070640152) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308438262509764628) (lf 131948912050220) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958549) (lf 8855446079352376918102) (lf 958549) (lf 958549))) (node (node (lf 117108257235077) (lf 16643981319) (lf 96768029491236) (lf 117108257235077)) (node (lf 35738356244535) (lf 126450682773532) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612375) (lf 8486457137089800208438) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 792721503199559712) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 125353654517824) (lf 1044949475108126800) (lf 18143888187405)) (node (lf 12027736550504854511622) (lf 1144042956669141020) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 1144034160575987770) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 8559964867118130970636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 5903651740395191353366) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 954846689523630104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 139652339056726) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8412697194487219961932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 123154631229468) (lf 8560081968405024210970) (lf 1695903)) (node (lf 1515699) (lf 9150611964845915668504) (lf 1515699) (lf 1515699)) (node (lf 135804653068439) (lf 1035945568885194796) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 8486511200076538052698) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782161559) (lf 126453166161964) (lf 122056931524646) (lf 118209782161559)) (node (lf 139650795946142) (lf 954875276826345500) (lf 139650795946142) (lf 139650795946142)) (node (lf 1585320401457348640) (lf 8486511180285328752694) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195157) (lf 104465953677374) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 8781695118660283990078) (lf 6375596055)) (node (lf 15637979273) (lf 16643981356) (lf 15637979273) (lf 15637979273)) (node (lf 131407143297191) (lf 1144042956669141050) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 87970325725196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3383707) (lf 93468555034646) (lf 581639)) (node (lf 26941055082509) (lf 119856968712216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 131956697071716) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 8486466160781729382484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 1105978) (lf 93469226123296) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 15704342556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 1117024657037197356) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905708339384) (lf 9372026973210245202010) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1261025489527685128) (lf 1026920779659116598) (lf 111062083518506) (lf 1261025489527685128)) (node (lf 15235342531) (lf 1080980466318344220) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 119852807749690) (lf 7181459523) (lf 7181459523)) (node (lf 3440925) (lf 828747002958528520) (lf 3440925) (lf 3440925))) (node (node (lf 35736342732817) (lf 1080981567642140758) (lf 130855843250256) (lf 35736342732817)) (node (lf 120410416455883) (lf 13690830906) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 1026937269984591936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391829) (lf 12349177868) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7010456383720266088468) (lf 286739)) (node (lf 11476967587) (lf 1053967666459263076) (lf 11476967587) (lf 11476967587)) (node (lf 12249052440094493458444) (lf 16643981376) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130857655943338) (lf 1035951066443415616) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 918817895927611416) (lf 8560145016600784257046) (lf 1663115)) (node (lf 12819226795) (lf 1143997876692008984) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 4295442476) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 9150621005030519259220) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 15301927012) (lf 111061412429856) (lf 14161207443)) (node (lf 12416639129) (lf 1008906378532012060) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701911) (lf 1116992771199598646) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148553160883421374) (lf 9150666053121420951658) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590831888008332066826) (lf 128652189450298) (lf 127555160834096) (lf 85232590831888008332066826)) (node (lf 14295801989) (lf 1080987063388209180) (lf 14295801989) (lf 14295801989)) (node (lf 125909316706469) (lf 1117009263874179130) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391789) (lf 6272559594774731063308) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3441009) (lf 12349243412) (lf 1597587)) (node (lf 125355399856260) (lf 1117021359777448042) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 8412670172889455689804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187979) (lf 1105948) (lf 828750302701420570) (lf 1187979)) (node (lf 131953275027600) (lf 8265105198911463276568) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112082825364) (lf 981896874993221676) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 9150611998930776129622) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 17046683655) (lf 8560145024297365651492) (lf 1237015)) (node (lf 35738356211743) (lf 139646432919580) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699579599) (lf 8265105215404137693238) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 1044923082332766240) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875817996) (lf 131950724382784) (lf 1071984267011932264) (lf 10478164982626875817996)) (node (lf 15503843527) (lf 12214255660) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 1117015860944044090) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 6493947545257412608012) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 8559982887014198624278) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1026904284635299864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418129) (lf 128657491050586) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762365821102) (lf 9371927886321861476428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1140957193) (lf 128652189450268) (lf 104463939911706) (lf 1140957193)) (node (lf 1466517) (lf 9150666008041444212760) (lf 1466517) (lf 1466517)) (node (lf 1108003719927611542) (lf 1026940568519524396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 9371954915616207143002) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 136348502523948) (lf 8781650069469870669862) (lf 118209782210711)) (node (lf 175926223028256) (lf 1026932871938015260) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 8855464076158700388406) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 1044939575409836094) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 1008922874092453972) (lf 8781560015069509140550) (lf 12819112095)) (node (lf 1044949476048404616) (lf 112162400469046) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8781695141208057757862) (lf 954875276826345536) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 91268860657676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3539327) (lf 7010555464011580047382) (lf 1630343)) (node (lf 1351106279510409228) (lf 128653061865496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16175079633) (lf 131956831289446) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 8265123246295321624660) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14026940553) (lf 1105984) (lf 7453277327278972731424) (lf 14026940553)) (node (lf 105015777091735) (lf 3892674588) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 954863182198292534) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007707) (lf 9371972933313251541088) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929289) (lf 1116992772206690358) (lf 130853293113386) (lf 88520954929289)) (node (lf 1613893) (lf 1008923970718318620) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 128649974513722) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 6272631650169745866760) (lf 3211553) (lf 3211553))) (node (node (lf 87045020344130017658339344) (lf 1008926172627337306) (lf 8781695136252470034526) (lf 87045020344130017658339344)) (node (lf 129207314784459) (lf 15033172026) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145189) (lf 1117009263874179136) (lf 16175145189) (lf 16175145189)) (node (lf 3539285) (lf 8191210129628363997196) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 828750302298767380) (lf 1106053)) (node (lf 12013854883) (lf 1117018061242564708) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 119860458373196) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 1053967664244621376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 981868290710913048) (lf 111060741341206) (lf 42334217805837)) (node (lf 16040583343) (lf 1035911484024553496) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 128649974464556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 9371999948313946046548) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 15435874315) (lf 127554087092256) (lf 1220629)) (node (lf 136351858475160) (lf 1144014369366392860) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 8265060179407863906358) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 936823497538797576) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 136348770959418) (lf 12752191550) (lf 981871590588432522)) (node (lf 125907840311429) (lf 1080989262411497500) (lf 125907840311429) (lf 125907840311429)) (node (lf 1044961022799544484) (lf 1117010363385823290) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244337) (lf 81373255860236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3539313) (lf 8560181044298291658772) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1117024658043895920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 139652204838996) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 9150539935839179931724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695889) (lf 100064618266652) (lf 8560009910810986151962) (lf 1695889)) (node (lf 3959873587) (lf 8265123213309972791320) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 981901273039798316) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 9371981935014948159574) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984211) (lf 100064886702124) (lf 855785095410728998) (lf 47832446984211)) (node (lf 34638576148511) (lf 119852807749660) (lf 34638576148511) (lf 34638576148511)) (node (lf 9371954918371161194654) (lf 8855401025763917086774) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293453) (lf 11141079078) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 981896878281670732) (lf 8560181067388035842110) (lf 2214846491)) (node (lf 14027382981) (lf 14227767340) (lf 14027382981) (lf 14027382981)) (node (lf 131407277777063) (lf 1080989262411497530) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 7674539165976971395084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8560009908611962896406) (lf 11074183301)) (node (lf 95668988559498) (lf 1143997876691763224) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448525) (lf 125359358771296) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913489) (lf 9371954907919625748556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 136348770959388) (lf 90170691190816) (lf 2214731785)) (node (lf 12416491669) (lf 524316) (lf 12416491669) (lf 12416491669)) (node (lf 51133398212635) (lf 1117012562409111596) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988264583272) (lf 9150612001129799385178) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7896026205551489900678) (lf 100064618299446) (lf 96768432144426) (lf 7896026205551489900678)) (node (lf 4765294659) (lf 1117004865827602460) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 9150620988537844842550) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490073) (lf 6493884492663606050824) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 1053958870366240852) (lf 130855172161606) (lf 14966579355)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1026932871938015296) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 7453250294686092181516) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188963496369373188) (lf 117656804573195) (lf 8781442895090918227990) (lf 1188963496369373188)) (node (lf 4228259887) (lf 963853888912719896) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 136355146301546) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506722107568) (lf 9150566961834990714964) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7674638256168252833928) (lf 13691347020) (lf 8560081971703559094304) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 119852807585820) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 1026920777309962294) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 9150666047623862812768) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349909) (lf 9328656442) (lf 1044936280431722544) (lf 101715631349909)) (node (lf 55531042021381) (lf 1117010363385823260) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 981896874993221690) (lf 15772442819) (lf 15772442819)) (node (lf 3195173) (lf 7453250292487068925960) (lf 3195173) (lf 3195173))) (node (node (lf 123705863905425) (lf 1053962168901124186) (lf 123705863905425) (lf 123705863905425)) (node (lf 8043708269824413548682) (lf 16107044922) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 1035945568885194816) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 114358605185036) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 8560009907512451268628) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1053968765970890854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260748) (lf 128656551526476) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856897103) (lf 1117019159478976576) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112709673787525) (lf 1035911486239457304) (lf 8781587010278994346006) (lf 112709673787525)) (node (lf 62126769446957) (lf 9150503878454858579992) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879364) (lf 116553870213164) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1728691) (lf 8486484176279750525014) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 16107044871) (lf 7010528450110397169700) (lf 10268876947)) (node (lf 11585104751532957909018) (lf 117653516009500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 9371864823832450269238) (lf 140202833862871) (lf 140202833862871)) (node (lf 3350935) (lf 855760903269236748) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 116557561364544) (lf 1044943977549987910) (lf 18143888236565)) (node (lf 56630687883331) (lf 1080990361923141660) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 1035947767908483130) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 6272568601973985820684) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 127553281785876) (lf 1409392645)) (node (lf 819750800901554310) (lf 1144050654123114616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 126458199326806) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 8855401037858544992332) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 9328656412) (lf 6494019610548032061466) (lf 1302663)) (node (lf 1466531) (lf 8486511163792654336024) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1053958868151468076) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114800375) (lf 9150666042126304673878) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279848181766) (lf 119856096297004) (lf 8560145025396877279270) (lf 84023517546408279848181766)) (node (lf 140200551833759) (lf 128649974513692) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 8486484158687564480566) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 11812118576) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1035940073541779532) (lf 8560226103384309628990) (lf 2080595991)) (node (lf 14027382921) (lf 15301640236) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 1080990361923141690) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473789) (lf 91269531746326) (lf 1105927)) (node (lf 1053937981793255562) (lf 10201071640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948559) (lf 136354475212896) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792662138960) (lf 9150639015030982262860) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436088337) (lf 1138732) (lf 6494019613846566944800) (lf 5436088337)) (node (lf 30239992635415) (lf 14630469660) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 1117018059967332396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905775456441) (lf 9150621008329054142554) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 954863185889493046) (lf 7453340383171314171946) (lf 13745439023113)) (node (lf 14161584323) (lf 1008922871206674460) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 9372062982216054931510) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 8559955857719852957704) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 127556905664586) (lf 1318945)) (node (lf 58829979623499) (lf 131953610063926) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 1144026463994478656) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 96766418878476) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 10200743943) (lf 12349259798) (lf 1138699)) (node (lf 4228243495) (lf 819738699360550936) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 139654620758136) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8634085149367948017748) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 14362402902) (lf 909828290536620064) (lf 1812127763)) (node (lf 135802505322647) (lf 131948911886364) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321693) (lf 1144014369366425654) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 8855491123045232099428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 720660063086346376) (lf 119856096297018) (lf 8560145030894435418160) (lf 720660063086346376)) (node (lf 15369543875) (lf 1035947767908483100) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264581) (lf 1117004865827602490) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211559) (lf 12349145096) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821472912) (lf 1144034161180262490) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478159274122) (lf 14227767360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355992209000575352874) (lf 1144031961552699456) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3490139) (lf 8781695091172493295628) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 6125012668180596998164) (lf 286725)) (node (lf 3422855203) (lf 1117015862219309152) (lf 3422855203) (lf 3422855203)) (node (lf 44535388872717) (lf 15435874368) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 1117012562409111616) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 819738704125280280) (lf 7674701301061115166742) (lf 1155211)) (node (lf 12819243183) (lf 1026904284635545624) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1080963973643681836) (lf 14295916739) (lf 14295916739)) (node (lf 1007715) (lf 9150611997831264501844) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 15033491552) (lf 7674701306558673305632) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 918834384642424860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1008906378532094006) (lf 1826911) (lf 1826911)) (node (lf 140204243271870) (lf 9150666050922397696102) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 126453166161978) (lf 8560199074089963962416) (lf 1269787)) (node (lf 15369609413) (lf 1026943867054456860) (lf 15369609413) (lf 15369609413)) (node (lf 13134604255219358924836) (lf 1035944469373550650) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3260715) (lf 127552476479496) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3342703) (lf 93468420816916) (lf 1335435)) (node (lf 1315106069256880132) (lf 1080992562489983082) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6376005711) (lf 119860995244116) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1144050653250650176) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385035) (lf 1116976279532273688) (lf 8781695096670051434518) (lf 385035)) (node (lf 11879694480) (lf 9150539907251877609496) (lf 11879694480) (lf 11879694480)) (node (lf 117112149942421) (lf 136347495432236) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 9150593984532266614870) (lf 2023543) (lf 2023543))) (node (node (lf 14295441557) (lf 16644104312) (lf 8560081973902582349860) (lf 14295441557)) (node (lf 35738356244527) (lf 128649974464540) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245099679) (lf 9150539923744552026166) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 792721503602212896) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521677) (lf 126453166161984) (lf 14899675230) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 1117024657037197340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 1026943867054456890) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 6051225687487578062860) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 828747003898052630) (lf 9463472261)) (node (lf 1400875) (lf 963853888912588824) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 123159932829786) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 8634058123372137234508) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695919) (lf 125353654517788) (lf 855785094605422618) (lf 1695919)) (node (lf 12416606373) (lf 9371972893730832941080) (lf 12416606373) (lf 12416606373)) (node (lf 1108007568553951430) (lf 1080981565829988396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 8634085152666482901082) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488019) (lf 128652189450284) (lf 127554489745446) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 963882476215304220) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738600452128) (lf 9150593966940080570422) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227925) (lf 1507451) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1144026464867303500) (lf 122058944790596) (lf 6375858207)) (node (lf 15638077577) (lf 17046683692) (lf 15638077577) (lf 15638077577)) (node (lf 135805189808295) (lf 1117024657037197370) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 7010501415318493364236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3408255) (lf 8560054944608236683286) (lf 1122439)) (node (lf 1351106279510458404) (lf 123155503644696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353741) (lf 136354743648356) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 8855401042256591503444) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 475147) (lf 7010555469509138186272) (lf 14026940557)) (node (lf 101717107957927) (lf 16107044892) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489244874) (lf 1144050653250650156) (lf 122060489244874) (lf 122060489244874)) (node (lf 16712007864) (lf 9372063002007264231514) (lf 16712007864) (lf 16712007864))) (node (node (lf 88520954929301) (lf 1080963975187660854) (lf 8560199070791429079082) (lf 88520954929301)) (node (lf 14161633475) (lf 1117009263874179100) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 123151745286202) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 828750301493461000) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 1117010364392734806) (lf 127558247841886) (lf 53330676293661)) (node (lf 129206509478091) (lf 14227767354) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145191) (lf 1035944469373550656) (lf 16175145191) (lf 16175145191)) (node (lf 3424597) (lf 1044936278015803404) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 7453178241490100633620) (lf 548883)) (node (lf 12013838499) (lf 1080989263955099748) (lf 12013838499) (lf 12013838499)) (node (lf 12249052438445024641036) (lf 17046683712) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 129207784521898) (lf 1117015860944044096) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 918817896196046872) (lf 8781505945485701529622) (lf 1155085)) (node (lf 16040452267) (lf 918817891968090136) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 116553870164012) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 9371981933915436531796) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 15301959780) (lf 114359947362336) (lf 12013756563)) (node (lf 16711622839) (lf 1026920777309929500) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701903) (lf 1144014369366474806) (lf 69825498701903) (lf 69825498701903)) (node (lf 3187075) (lf 9372026982006338224234) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 131948912001035) (lf 130853695766576) (lf 85232590957989897410068490)) (node (lf 15369543813) (lf 1117015860944044060) (lf 15369543813) (lf 15369543813)) (node (lf 128108474179749) (lf 1144030862041055290) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 828743704692031500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1044936278552674324) (lf 1597603)) (node (lf 56628540137507) (lf 1144042957273284714) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989319) (lf 128657088397396) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 8486457149184428113996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187975) (lf 229387) (lf 7010483408616565243930) (lf 1187975)) (node (lf 131953275027600) (lf 8412679151501408124952) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112082825364) (lf 1053954470104891436) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 9371972927815693402198) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 17046757502) (lf 127554355527716) (lf 47830433718291)) (node (lf 69823350956087) (lf 112155286831132) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579551) (lf 8412679167994082541622) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 1044923082735419424) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 136348770959424) (lf 107764890763326) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 475180) (lf 15503909063) (lf 15503909063)) (node (lf 128108608643239) (lf 1144037459110920250) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 828750302432985110) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1035911484024258584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 131956025983066) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372026984762097385646) (lf 8412724216084984234060) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731789) (lf 131950455947292) (lf 8191210137324945391642) (lf 2214731789)) (node (lf 12013838485) (lf 360476) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553853078) (lf 1035947767908483116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 8486529214475047567450) (lf 16577650871) (lf 16577650871))) (node (node (lf 6715326495144419672198) (lf 136348770959404) (lf 828759099868315690) (lf 6715326495144419672198)) (node (lf 1441187619047604256) (lf 1035940071326973980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101313232) (lf 9150611981338590085174) (lf 15101313232) (lf 15101313232)) (node (lf 3277079) (lf 13959651408) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 1026937272333533268) (lf 114362497499206) (lf 14966595743)) (node (lf 127556637982856) (lf 116560447045686) (lf 127556637982856) (lf 127556637982856)) (node (lf 9076843046387410583718) (lf 963882476215304256) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195211) (lf 6494019602851450667020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 83571943604235) (lf 7674638250666331865110) (lf 9739988966106397196292)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 136354877866086) (lf 15101206673) (lf 15101206673)) (node (lf 132507124957360) (lf 8412697198885266473044) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11879587985) (lf 524299) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 101717107859607) (lf 4295327772) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 963870381587251254) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007675) (lf 9150621011627589025888) (lf 1007675) (lf 1007675))) (node (node (lf 101715631349911) (lf 1116992772475125814) (lf 8781695107665167712298) (lf 101715631349911)) (node (lf 55531042021443) (lf 1026938369496236060) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 136347495432250) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 6493992579054663139336) (lf 3244321) (lf 3244321))) (node (node (lf 87046200935750735069642768) (lf 1026940570868416602) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206509461699) (lf 15301640250) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712016101) (lf 1144030862041055296) (lf 16712016101) (lf 16712016101)) (node (lf 3359063) (lf 8560145011103226118156) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7010483405318030360596) (lf 1138821)) (node (lf 15235080355) (lf 1144039658134208523) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 1080989262411497536) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 80999653353768227677749252) (lf 981868290979348504) (lf 8560199059796312801302) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1116976278525181976) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 136347495383084) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 9150666041026793046100) (lf 2023603) (lf 2023603))) (node (node (lf 46730922074131) (lf 15436177510) (lf 130852622024736) (lf 46730922074131)) (node (lf 34638576050203) (lf 4295442460) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 8412634131997808754742) (lf 140202833862875) (lf 140202833862875)) (node (lf 3252619) (lf 9127813128) (lf 3252619) (lf 3252619))) (node (node (lf 119857371897994) (lf 139647037456442) (lf 999903583229689918) (lf 119857371897994)) (node (lf 125908377182341) (lf 1117018059967332380) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 1144031961552699450) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309873) (lf 5682272791614206427148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 111060607123476) (lf 1409359877)) (node (lf 100617059360931) (lf 1117024658312331376) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 119861129461846) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 9371900864724097204300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302667) (lf 100064886702108) (lf 6272631660065350516762) (lf 1302667)) (node (lf 3691405347) (lf 9150566928849641881624) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 1008922871206674476) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 8855491115348650704982) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 9328607276) (lf 12349390886) (lf 47832447049751)) (node (lf 69823216705591) (lf 123151745286172) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161129118) (lf 9150548930943806783542) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 101166881873968) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1008918476045942860) (lf 8781541996272953114686) (lf 2214846487)) (node (lf 15637995717) (lf 14362001452) (lf 15637995717) (lf 15637995717)) (node (lf 135805324288199) (lf 1117018059967332410) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 84671790792716) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 6272631657866327261206) (lf 13221666949)) (node (lf 1053937981793255562) (lf 10200907800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085573325) (lf 126458870415456) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 9150611993433217990732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 139647037456412) (lf 6494001599448057430048) (lf 3288473609)) (node (lf 1351829) (lf 13690830876) (lf 1351829) (lf 1351829)) (node (lf 52232909840411) (lf 1026943867054456876) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264583272) (lf 9371972930014716657754) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7896026205551422750854) (lf 100064886784054) (lf 8560081977201117233194) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 1144026463994478620) (lf 5033746499) (lf 5033746499)) (node (lf 15101198496) (lf 9371981917422762115126) (lf 15101198496) (lf 15101198496)) (node (lf 3162395) (lf 76974940848136) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 1080980468130512980) (lf 8560289158177139441734) (lf 12819095703)) (node (lf 50033081294923) (lf 125356540198966) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243941) (lf 1053954470104891456) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 93467883945996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10268778629) (lf 136348502523915) (lf 855785094336987158) (lf 10268778629)) (node (lf 7449485359) (lf 1026904284635430936) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 139653681234026) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 9371927890719907987540) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 14228185172) (lf 8781442900588476366880) (lf 1204243)) (node (lf 105015642841239) (lf 123151745122332) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869853) (lf 1035927976698921014) (lf 6241869853) (lf 6241869853)) (node (lf 69826438225983) (lf 9372026976508780085344) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094446217) (lf 112159514787898) (lf 7453340386469849055280) (lf 101715094446217)) (node (lf 11953868503918561476612) (lf 1144031961552699420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 1026932871938015290) (lf 15772442787) (lf 15772442787)) (node (lf 3227941) (lf 7010555456314998652936) (lf 3227941) (lf 3227941))) (node (node (lf 88521290481808) (lf 1080983766665396314) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634004080183119200394) (lf 16643981370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 1053959967663112256) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 8781587004781436207116) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 6272631656766815633428) (lf 1204359)) (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 112713499443340) (lf 131955086458956) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897071) (lf 1144040757645852736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 79174300680324) (lf 1035911486507892760) (lf 122055857782806) (lf 79174300680324)) (node (lf 62126769446929) (lf 9371864807339775852568) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308438262509879316) (lf 117653516058668) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135255098540210) (lf 8855419057754612645974) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108257235091) (lf 16107233392) (lf 93469494558756) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 119852807700508) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025162911) (lf 8043735279319965663286) (lf 123710025162911) (lf 123710025162911)) (node (lf 3449251) (lf 1044912087619141644) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 119856096297024) (lf 13557497930) (lf 18143888236557)) (node (lf 56630687948871) (lf 1117019159478976540) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 1053962166686400570) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522871) (lf 6493929530858903093260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3539315) (lf 130851816718356) (lf 2483134469)) (node (lf 1035923583015338118) (lf 10200776728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 128657222615126) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 9150548943038434689100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433735) (lf 112159514787868) (lf 7010528444612839030810) (lf 1433735)) (node (lf 1466515) (lf 9150593950447406153752) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1117009263874179116) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130791) (lf 9372026971011221946454) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 123154631229484) (lf 8781505954281794551846) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 131948912050204) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690051105) (lf 8855419040162426601526) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260687) (lf 11812167728) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 1053954472319729740) (lf 122058542137406) (lf 4228112411)) (node (lf 15637995657) (lf 15435874348) (lf 15637995657) (lf 15637995657)) (node (lf 127008828350631) (lf 1117019159478976570) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195205) (lf 7010483400919983849484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3506557) (lf 6494019608349008805910) (lf 73735)) (node (lf 26941055131685) (lf 112160387203096) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 139653010145376) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138928) (lf 9150666036628746534988) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436219409) (lf 12214919222) (lf 828755800662294560) (lf 5436219409)) (node (lf 34638307581975) (lf 15033171996) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1080990361923141676) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712122600) (lf 8855491117547673960538) (lf 16712122600) (lf 16712122600))) (node (node (lf 18143619768329) (lf 963870384875814966) (lf 104465013653546) (lf 18143619768329)) (node (lf 15235326147) (lf 1026937269984591900) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 112155286831162) (lf 6778806339) (lf 6778806339)) (node (lf 3326235) (lf 828744803935240200) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749213) (lf 1035945571099918422) (lf 130855440597066) (lf 35736342749213)) (node (lf 99739700883462732043010058) (lf 136351656640566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404901) (lf 963886874261880896) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 8560081960708442816524) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 10201653272) (lf 999900282413105174) (lf 106507)) (node (lf 7449468967) (lf 9150404799263056248856) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 100059450884140) (lf 5839151171) (lf 5839151171)) (node (lf 1007735) (lf 9150593983432754987092) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 14362435670) (lf 12349341728) (lf 3422773267)) (node (lf 135801968320663) (lf 136347495268380) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 918834384642506806) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 9150639028225121796196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828750302635278484) (lf 123154631229498) (lf 8781505959779352690736) (lf 828750302635278484)) (node (lf 117111747289283) (lf 1053962166686400540) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1144026463994478650) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1044936277747367944) (lf 3227943) (lf 3227943))) (node (node (lf 123156108083344) (lf 1026943869671735392) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 14362001472) (lf 1679437) (lf 1679437)) (node (lf 13355992207350703931434) (lf 1008926169741606976) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3178845) (lf 5682272796012252938260) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 6272586620770541846548) (lf 548869)) (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 51132458639373) (lf 15704342592) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857656139978) (lf 1144034160575987776) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1269899) (lf 83571943882776) (lf 104463671476246) (lf 1269899)) (node (lf 16040468655) (lf 1053925882802421784) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1116992771199516716) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 8634112170965712289876) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 15033171979) (lf 104464342564896) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 954863182198259740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1026920777310011446) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204243140798) (lf 9372026979807314968678) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50029859676187) (lf 128651921014842) (lf 114361021104176) (lf 50029859676187)) (node (lf 13758931077) (lf 1035951066443415580) (lf 13758931077) (lf 13758931077)) (node (lf 128108474425541) (lf 1053958868151468090) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309867) (lf 130851011411976) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3375473) (lf 7010555462912068419604) (lf 1597579)) (node (lf 15369281699) (lf 1080992562758418538) (lf 15369281699) (lf 15369281699)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 8043735291414593568844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647179) (lf 1116976279800709144) (lf 6125039693076896153626) (lf 647179)) (node (lf 16107577518) (lf 9371900836136794882072) (lf 16107577518) (lf 16107577518)) (node (lf 14295908548) (lf 139646432968748) (lf 14295908548) (lf 14295908548)) (node (lf 8523817079) (lf 9371954913417183887446) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 16643981323) (lf 855785095276511268) (lf 14295408773)) (node (lf 69823350956091) (lf 131948912001052) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612367) (lf 9371900852629469298742) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 101165808132128) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 128652189450304) (lf 15570763880) (lf 10477894764999764770828)) (node (lf 14430036163) (lf 1144046255204073500) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 1053965465221333050) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 6125012663782550487052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7010456384819777716246) (lf 10000343173)) (node (lf 58827831877675) (lf 981868287690506264) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 125358956118106) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 8855419052257054507084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581133446) (lf 126452897726492) (lf 12349292570) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 9150620972045170425880) (lf 12416606357) (lf 12416606357)) (node (lf 999917328870719638) (lf 1117010363385823276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 8855446081551400173658) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532435) (lf 131950455947308) (lf 130853024677926) (lf 118208171532435)) (node (lf 35738356162593) (lf 981896874993221660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 9371954895824997842998) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 127555697860712) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 963886877818667092) (lf 111063962566726) (lf 10805829787)) (node (lf 127557309087940) (lf 12214288438) (lf 127557309087940) (lf 127557309087940)) (node (lf 9076870068535266394310) (lf 1144046255204073530) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 90169349013516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3441023) (lf 8781415873493153955862) (lf 1237127)) (node (lf 1351106279510458380) (lf 125354526933016) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085556881) (lf 139653278580836) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 9150548947436481200212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715081) (lf 1138746) (lf 7231916398394055458848) (lf 10805715081)) (node (lf 101717107957911) (lf 16643981340) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244826) (lf 100059853570102) (lf 122060489244826) (lf 122060489244826)) (node (lf 1040507) (lf 8486529217773582450784) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 1080963973643681803) (lf 114360618450986) (lf 84122774184073)) (node (lf 15235375299) (lf 1144030862041055260) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 125351036977210) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 87970057289736) (lf 3522845) (lf 3522845))) (node (node (lf 35736342700049) (lf 1117010364661170262) (lf 130856782774366) (lf 35736342700049)) (node (lf 120410282221763) (lf 14362001466) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016103) (lf 1053958868151468096) (lf 16712016103) (lf 16712016103)) (node (lf 3473749) (lf 7305766414088694906892) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 84672327663636) (lf 548899)) (node (lf 15235063971) (lf 1080989264223535204) (lf 15235063971) (lf 15235063971)) (node (lf 12249052440094493409292) (lf 116561923440716) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1071985919098699946) (lf 1144037459110920256) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42333143965709) (lf 954846692946640920) (lf 108861718052886) (lf 42333143965709)) (node (lf 12819226791) (lf 963853888912883736) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 119852807700524) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 8855491114249139077204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 15435874311) (lf 8781587015776552484896) (lf 14161240211)) (node (lf 136901614297241) (lf 1080963973643681820) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451415) (lf 7822338321638029361206) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 9372063010803357253738) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 131950724382778) (lf 8781695110963702595632) (lf 120407194820755)) (node (lf 125908377247941) (lf 1144037459110920220) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603460) (lf 1053959967663112250) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178801) (lf 7010429357724455305228) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 104463537258516) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1144042956669141003) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 131955623329876) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 8634031101774372962380) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 1138716) (lf 7453205266386399789082) (lf 1302673)) (node (lf 16107577488) (lf 9150548914451132366872) (lf 16107577488) (lf 16107577488)) (node (lf 14295793812) (lf 1080976068271767596) (lf 14295793812) (lf 14295793812)) (node (lf 8523800679) (lf 8855473100950141190230) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830836387863) (lf 17046683659) (lf 96768163708966) (lf 47830836387863)) (node (lf 69823350956079) (lf 116553870213148) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371954918371161194702) (lf 8486466144289054965814) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 936838890701586468) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 139647305891904) (lf 8560172060188781084734) (lf 10478164982626875768844)) (node (lf 127008023044291) (lf 524332) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 1035953265466703930) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 7010456379322219577356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7010483406417541988374) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1053925882802176024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 136354072559706) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372022478413690945710) (lf 8855446073854818779212) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473613) (lf 131950724382748) (lf 122056126218266) (lf 3288473613)) (node (lf 1515685) (lf 12214255644) (lf 1515685) (lf 1515685)) (node (lf 9076798001593970114710) (lf 1053962166686400556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 8634103167064992415834) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7895918115861830975622) (lf 139646432804875) (lf 7010555475006696325162) (lf 7895918115861830975622)) (node (lf 1441187619047604256) (lf 1053954470104891420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101313184) (lf 9371972910223507357750) (lf 15101313184) (lf 15101313184)) (node (lf 3293463) (lf 6051162634893771505672) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 1026937272601968724) (lf 122059079008326) (lf 10671579287)) (node (lf 127557309087880) (lf 117659958689846) (lf 127557309087880) (lf 127557309087880)) (node (lf 9076870068535266164902) (lf 981896874993221696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 828755799320117260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 1105931) (lf 96767089967126) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (node (lf 16174948497) (lf 139653412798566) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367650955440) (lf 8486484175180238897236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027071633) (lf 1138752) (lf 96767761055776) (lf 14027071633)) (node (lf 135802102669479) (lf 112155286667292) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 981884780365168694) (lf 6510321755) (lf 6510321755)) (node (lf 1007709) (lf 9371981940512506298464) (lf 1007709) (lf 1007709))) (node (node (lf 101715094462601) (lf 1144014369970962486) (lf 855785096081817648) (lf 101715094462601)) (node (lf 55531042086981) (lf 1035945568885194780) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 139646432968762) (lf 15504007363) (lf 15504007363)) (node (lf 3293473) (lf 91268592222216) (lf 3293473) (lf 3293473))) (node (node (lf 87046201075363972919787536) (lf 1026940571136852058) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314800843) (lf 15435874362) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081641) (lf 981902372551442496) (lf 16712081641) (lf 16712081641)) (node (lf 3424599) (lf 7453367388276404027404) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7453205263087864905748) (lf 1204357)) (node (lf 12013887651) (lf 1144039659006836836) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260804) (lf 125358016593996) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929871) (lf 1117018059967332416) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000833945388945089052676) (lf 1026904286984699928) (lf 114359276273686) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 1143997876692058136) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 139646432919596) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 9372026969911710318676) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 15704580202) (lf 8781695102167609573408) (lf 46731190542357)) (node (lf 32439015923739) (lf 112155286781980) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 8486421108292781178934) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 720652914045222924) (lf 3318163) (lf 3318163))) (node (node (lf 119857170497674) (lf 139647305891898) (lf 1071961177267748926) (lf 119857170497674)) (node (lf 8412670172895966150788) (lf 1144039658134208540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558718357668) (lf 1008926169741606970) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359031) (lf 5903633720499123699724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 114359142055956) (lf 2483101701)) (node (lf 127005875298467) (lf 1144046255204073483) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 123159664394326) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 8265105227498765598796) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433739) (lf 3892543495) (lf 6493992588950267789338) (lf 1433739)) (node (lf 3691405331) (lf 9371927857734559154200) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672278) (lf 1026937269984591916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798647) (lf 9150639020528540401750) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 9328656428) (lf 7305766428382346068006) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 125351036977180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918370892693662) (lf 9371909859828724056118) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162383) (lf 101166881923120) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 1026932874287022156) (lf 111063425695806) (lf 4228128799)) (node (lf 13356277897) (lf 14630469676) (lf 13356277897) (lf 13356277897)) (node (lf 128108608413863) (lf 1144039658134208570) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506497) (lf 8559982881516640485388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 128654538793098) (lf 100065759117336) (lf 128654538793098) (lf 128654538793098)) (node (lf 132505178595533) (lf 128657893703776) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 9150621000632472748108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 139647305891868) (lf 828753601639006240) (lf 5435957257)) (node (lf 101167016476820) (lf 14227767324) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357961290) (lf 1117015860944044076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 206716307161204) (lf 8634112174264247173210) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1253401) (lf 918834388870463542) (lf 8781442906086034505770) (lf 1253401)) (node (lf 13356277955) (lf 963886874261880860) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 9150666024534118629430) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1117009265149542484) (lf 8781650087062056714310) (lf 14966579351)) (node (lf 58829174317131) (lf 126456051843126) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500755045) (lf 1080976068271767616) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 8560054939110678544396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10268844169) (lf 83571943637016) (lf 891813891356016662) (lf 10268844169)) (node (lf 3154468903) (lf 1116976278525018136) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 136355548954736) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 8412724220483030745172) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 14227767307) (lf 855785095008075808) (lf 1543675923)) (node (lf 100617327796375) (lf 125351036813340) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1080963973643714614) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 9372063005305799114848) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349897) (lf 116557292929082) (lf 104465416306736) (lf 101715631349897)) (node (lf 11953940561512599404548) (lf 1008926169741606940) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8634112179769926238370) (lf 1053954470104891450) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309861) (lf 96766150443016) (lf 3309861) (lf 3309861))) (node (node (lf 123156108132504) (lf 1117012563415990362) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634058124478226456714) (lf 17046683706) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13355992209000575549514) (lf 1080981565829988416) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3440987) (lf 127552744914956) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 6493992585651732906004) (lf 1335431)) (node (lf 55528357404707) (lf 1117019160485757030) (lf 55528357404707) (lf 55528357404707)) (node (lf 114362968211596) (lf 136353133035596) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438324327) (lf 1080992560946430016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918813498284261508) (lf 1053925884748972056) (lf 127553416003606) (lf 918813498284261508)) (node (lf 11215908654132681342992) (lf 8043735262827291246616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308434414017740820) (lf 125351036977196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 9150566962934502342742) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 16107044875) (lf 8560054952304818077732) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 123151745237020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 8265096208204882935862) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 936831194120192022) (lf 3482023) (lf 3482023))) (node (node (lf 51129505521691) (lf 123151745286155) (lf 1044946176573243466) (lf 51129505521691)) (node (lf 12027664488512300269574) (lf 1080992560946429980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273252903) (lf 1080983764853276730) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 828744804203675660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 8560289130689348747284) (lf 2483200005)) (node (lf 1035927981061849222) (lf 83567178907672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 9371909871923351961676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695879) (lf 116557561364508) (lf 8560054946807259938842) (lf 1695879)) (node (lf 12282388643) (lf 9371954879332323426328) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 1144030862041055276) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 9372062999808240975958) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615582834835) (lf 125353386082348) (lf 108862791794726) (lf 100615582834835)) (node (lf 139650796011694) (lf 136347495432220) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332689952801) (lf 9371927874227233570870) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293455) (lf 1044931878828441648) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1080976070084001868) (lf 127556100358206) (lf 6375596059)) (node (lf 15638077637) (lf 15704342572) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941383) (lf 1144040757645852730) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227973) (lf 7453205258689818394636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3539325) (lf 7010528442413815775254) (lf 188423)) (node (lf 26941055131661) (lf 116558433779736) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 126459138850916) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792661942320) (lf 9372026965513663807564) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9731940489) (lf 12214255627) (lf 7453250305681208459296) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 15301640220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 1117019159478976556) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905708339384) (lf 9150639022727563657306) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143619751945) (lf 981884783653765174) (lf 108863060230186) (lf 18143619751945)) (node (lf 13624729795) (lf 1035944469373550620) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 116553870213178) (lf 6778806307) (lf 6778806307)) (node (lf 3375389) (lf 82472499068936) (lf 3375389) (lf 3375389))) (node (node (lf 35736342732825) (lf 1053959969609433174) (lf 122059750096976) (lf 35736342732825)) (node (lf 99740291179273090748661770) (lf 139650191573046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 981901273039798336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 8781442889593360089100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 10200743947) (lf 1044936278686892054) (lf 221195)) (node (lf 7449600047) (lf 9371765728147973521432) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 100059853537324) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 9371954912317672259668) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 14630469643) (lf 999900283084193824) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 139646432804892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 954863182198341686) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 9150666049822886068324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828746454143238280) (lf 125351036928011) (lf 107763951239216) (lf 828746454143238280)) (node (lf 125907840311491) (lf 1080983764853276700) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219359170628) (lf 981901273039798330) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3309863) (lf 104462731952136) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1035951068926492768) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 14630469696) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 1026940568519524416) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 828747003763834900) (lf 286731)) (node (lf 11208532131) (lf 1053967666190827620) (lf 11208532131) (lf 11208532131)) (node (lf 12249052440094493458500) (lf 16107044928) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 130857656139946) (lf 1026943867054456896) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1400971) (lf 83572212318232) (lf 8191210135125922136086) (lf 1400971)) (node (lf 11745452199) (lf 1116976278525132824) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1144014369366392876) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8855473099850629562452) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 15033524320) (lf 108862389141536) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 981884780365135900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1035927976698970166) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203706269886) (lf 9372063008604333998182) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738724379) (lf 128649974464523) (lf 122057602613296) (lf 50031738724379)) (node (lf 15369674949) (lf 1053965465221333020) (lf 15369674949) (lf 15369674949)) (node (lf 128108474425509) (lf 1080980466318344250) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375405) (lf 5682263784414951669772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3408241) (lf 96766955749396) (lf 1335443)) (node (lf 15369281669) (lf 1117021359509012586) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 8265096220299510841420) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044590002182) (lf 1143997877296545816) (lf 6272613645666841002010) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 8043744270026546003992) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295908500) (lf 954875276826345516) (lf 14295908500) (lf 14295908500)) (node (lf 8121147495) (lf 8486529212276024311894) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 104464611000356) (lf 954846693886673028)) (node (lf 35738356211759) (lf 136347495383068) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612319) (lf 8043744286519220420662) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 10738425888) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875818004) (lf 131948912050187) (lf 15973417070) (lf 10478164982626875818004)) (node (lf 15503777987) (lf 1144050653250650140) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 1080987063388209210) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 84672461881366) (lf 11074084997)) (node (lf 58827831894059) (lf 1008889885857382424) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 126458467762266) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 9150566957436944203852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 126453166161948) (lf 7453340374375221149722) (lf 1187857)) (node (lf 1466533) (lf 9150638986443679940632) (lf 1466533) (lf 1466533)) (node (lf 1108007568553951382) (lf 1008926169741606956) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 9150593986731289870426) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 131950724382764) (lf 8560289140584953397286) (lf 118209782145171)) (node (lf 175926223028272) (lf 1008918473160097820) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323032608) (lf 8486529194683838267446) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211543) (lf 999903578733396030) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 981901276328181844) (lf 8560199086184591867974) (lf 10805829783)) (node (lf 114362498449544) (lf 12214337590) (lf 114362498449544) (lf 114362498449544)) (node (lf 9076870068535266394278) (lf 1144050653250650170) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 8560027917512914272268) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3506559) (lf 828759098526138390) (lf 1368199)) (node (lf 1351104630041640972) (lf 126454038577176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 128658296356966) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 9371909876321398472788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456905) (lf 524295) (lf 7305703374689027883040) (lf 11879456905)) (node (lf 105015777091751) (lf 17046683676) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 918834384642457654) (lf 122060489179290) (lf 122060489179290)) (node (lf 1007723) (lf 9150612004428334268512) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462613) (lf 1080963975456096310) (lf 127554758180906) (lf 101715094462613)) (node (lf 8338874188302428700867) (lf 981902372551442460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 126450682822714) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 8560009900915381501960) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293657) (lf 1144031962157006934) (lf 130857453863016) (lf 53330676293657)) (node (lf 129206375243971) (lf 14630469690) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 1080980466318344256) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490133) (lf 104463000387596) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 6272613642368306118676) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 117661435084876) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1035953265466703936) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 963853892201398296) (lf 8560181045397803286550) (lf 42334217707533)) (node (lf 16040452263) (lf 1026904284635594776) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 125351036928044) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 9150639019429028773972) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 122056528871456) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1116992771199516700) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 8043699250522946633782) (lf 123710025195735) (lf 123710025195735)) (node (lf 3219847) (lf 9372063014101892137072) (lf 3219847) (lf 3219847))) (node (node (lf 86871821664394) (lf 136348502523962) (lf 891817192172601406) (lf 86871821664394)) (node (lf 117111747289221) (lf 1053967664244621340) (lf 117111747289221) (lf 117111747289221)) (node (lf 127558718603428) (lf 1080981565829988410) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3506545) (lf 8191210134026410508308) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1144042957541720170) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 136353669906516) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 8855392030659290234956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 9328492572) (lf 87971265249306) (lf 1433745)) (node (lf 1466419) (lf 9371909843336049639448) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1117004865827602476) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 9150621006130030886998) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 17046790270) (lf 8560081975002093977638) (lf 47832447000599)) (node (lf 69823350956063) (lf 117653516058652) (lf 69823350956063) (lf 69823350956063)) (node (lf 8265145767599913156766) (lf 8634040096878999814198) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 11006861348) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 954875280517398604) (lf 108864402407486) (lf 1302559)) (node (lf 8486466157489704943750) (lf 13690830892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1053967664244621370) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 87970996813846) (lf 13221601413)) (node (lf 129204361715875) (lf 1116976278524887064) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396716473473078771728) (lf 139652607492186) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 9150593979034708475980) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 136348502523932) (lf 127553684439066) (lf 5435957261)) (node (lf 1515669) (lf 475164) (lf 1515669) (lf 1515669)) (node (lf 1794139) (lf 1080983764853276716) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8855464095949909688410) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 139647305891884) (lf 7453277332776530870314) (lf 7896026202252887867526)) (node (lf 175926222913568) (lf 1080976068271767580) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 8855473083357955145782) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326231) (lf 6272523563778688778248) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 127556637229126) (lf 12819095707)) (node (lf 127557309071496) (lf 119858981978166) (lf 127557309071496) (lf 127557309071496)) (node (lf 9076870067985174806694) (lf 1008918473160097856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 7010528436916257636364) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188959098322862084) (lf 9328607239) (lf 8560081966206000955414) (lf 1188959098322862084)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 131957099724906) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 8855419056655101018196) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027202705) (lf 13691314252) (lf 8191147090228696973344) (lf 14027202705)) (node (lf 135802102669463) (lf 116553870049308) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 1008906378532044854) (lf 6241869909) (lf 6241869909)) (node (lf 208915397509212) (lf 9150639026026098540640) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 88520954912905) (lf 1144014370239397942) (lf 12349472816) (lf 88520954912905)) (node (lf 55530505150469) (lf 1080981565829988380) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007331) (lf 954875276826345530) (lf 15504007331) (lf 15504007331)) (node (lf 3326241) (lf 6494019600652427411464) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954585) (lf 1035947770391609434) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314768067) (lf 15704342586) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465828) (lf 1026938369496236096) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490135) (lf 108861046964236) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 87970862596116) (lf 1335429)) (node (lf 15235113123) (lf 1053968765702455398) (lf 15235113123) (lf 15235113123)) (node (lf 936861435992506508) (lf 126457528238156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574823) (lf 1144039658134208576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 1026904287253135384) (lf 8560226081394077073430) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 7822338305145354944536) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 112155286831148) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 8412697199984778100822) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 15704612970) (lf 828755800930730020) (lf 10182728842672787832836)) (node (lf 11585104751532957909034) (lf 116553870163996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025162959) (lf 9150503894947532996662) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326211) (lf 720652914447876108) (lf 3326211) (lf 3326211))) (node (node (lf 981871590588432522) (lf 112159514787904) (lf 13154844740) (lf 981871590588432522)) (node (lf 1630279) (lf 1053968763756265500) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1026940568519524410) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 6051207673089068548108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 122055723565076) (lf 4630585349)) (node (lf 127005875364007) (lf 1144046256076603504) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 125358687682646) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 8412679180088710447180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 9328607260) (lf 828753601236353050) (lf 1695883)) (node (lf 1499315) (lf 8412724187497681911832) (lf 1499315) (lf 1499315)) (node (lf 12618104419007622332438) (lf 1035944469373550636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 9371999949413457674326) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 116557561364524) (lf 104464745218086) (lf 84023517438318590189256710)) (node (lf 140200551833775) (lf 126450682822684) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371950412022486253726) (lf 8412697182392592056374) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211535) (lf 855780694075883568) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 1026932874555457612) (lf 114361960628286) (lf 6375612447)) (node (lf 15638077639) (lf 15033172012) (lf 15638077639) (lf 15638077639)) (node (lf 131407143526599) (lf 1053968763756265530) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 6272613637970259607564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 90170020102166) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 10201022488) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206735) (lf 131956428636256) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 9371981929517390020684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 1105964) (lf 91270202834976) (lf 3288604689)) (node (lf 1499191) (lf 14362001436) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1080989262411497516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 206716307144808) (lf 8855473103149164445786) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 18143619768341) (lf 954863185621057590) (lf 1044936280029069354) (lf 18143619768341)) (node (lf 13624713411) (lf 981901273039798300) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 9372026953419035902006) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 81372987424776) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1144030862645379156) (lf 122059347443786) (lf 14966841503)) (node (lf 50032947060803) (lf 128655075131446) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642343) (lf 1117004865827602496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178833) (lf 7010555458514021908492) (lf 3178833) (lf 3178833)))) (node (node (node (lf 684626317392527492) (lf 83572212072472) (lf 909828289865531414) (lf 684626317392527492)) (node (lf 4228243499) (lf 819738698957897752) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 139654083887216) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 8486511196778003169364) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 14228217940) (lf 891813892027105312) (lf 1812111379)) (node (lf 105015642742935) (lf 128649974349852) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 1116992771199549494) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 9150621013826612281444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6789122479188201341064) (lf 117656804573242) (lf 8191210149419573297200) (lf 6789122479188201341064)) (node (lf 14295802051) (lf 1026940568519524380) (lf 14295802051) (lf 14295802051)) (node (lf 1876069) (lf 1080976068271767610) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 855785093397463048) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 1117012563684425818) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058123378647646346) (lf 13690830912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355992209000575549482) (lf 1117010363385823296) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3473755) (lf 130851279847436) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 6494019607249497178132) (lf 1597575)) (node (lf 1315075282931302404) (lf 1144040758250029158) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436465227) (lf 139651667968076) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 1117021358502264896) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112159850864778) (lf 1053925885017407512) (lf 130851950936086) (lf 112159850864778)) (node (lf 11216124826914795126800) (lf 8265096191712208519192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726246480931749908) (lf 126450682822700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 8412724221582542372950) (lf 958565) (lf 958565))) (node (node (lf 10268876933) (lf 16107266160) (lf 7010555471708161441828) (lf 10268876933)) (node (lf 1564735) (lf 125351036928028) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 8412670160794827784246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 10067288086) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 123154631229504) (lf 13960151120) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 1117021358502264860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 1117012562409111610) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391803) (lf 82472767504396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8781695095570539806740) (lf 4630683653)) (node (lf 1035927981531652230) (lf 918817891967795224) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 136353804124246) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 8265123241897275113548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 119856096296988) (lf 7010555466210603302938) (lf 1433759)) (node (lf 12282388627) (lf 8486529178191163850776) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1026938369496236076) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 8412724223781565628506) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 125353654517804) (lf 8191246172719034187814) (lf 100615985504407)) (node (lf 139650796011678) (lf 139646432968732) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457348688) (lf 8412724203990356328502) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 104465953628222) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1117004866834595916) (lf 130854635290686) (lf 4228112407)) (node (lf 14027366537) (lf 16107044908) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941351) (lf 1117021358502264890) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 7674566187574735667212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3359103) (lf 7674611229068567592982) (lf 319495)) (node (lf 24741897609229) (lf 117657945423896) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 128658162139236) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792259289136) (lf 9372062994310682837068) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805715085) (lf 12214951990) (lf 7674611234566125731872) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 15435874332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1117021358502264876) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712122552) (lf 9150666044325327929434) (lf 16712122552) (lf 16712122552))) (node (node (lf 1261025489527685140) (lf 1008906381418037302) (lf 8560181056392919564330) (lf 1261025489527685140)) (node (lf 14161600707) (lf 1053958868151468060) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 117653516058682) (lf 7181492323) (lf 7181492323)) (node (lf 3391773) (lf 8559964864919107715080) (lf 3391773) (lf 3391773))) (node (node (lf 53328528777241) (lf 1080981567373705302) (lf 127557308317776) (lf 53328528777241)) (node (lf 113813212455107) (lf 524346) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 1008922871206674496) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 855785093665898508) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 10201686040) (lf 7231979443291280621590) (lf 352267)) (node (lf 11879702699) (lf 83567179153432) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 963870381587218476) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 8634103163766457532500) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 14630871130) (lf 1044936279357980704) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 100059450884124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 963870381587300406) (lf 6241755165) (lf 6241755165)) (node (lf 140203773386943) (lf 9372063007504822370404) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828750302635278472) (lf 125353654517818) (lf 108863462883376) (lf 828750302635278472)) (node (lf 125908377182403) (lf 1117012562409111580) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604255219359170596) (lf 1008922871206674490) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326247) (lf 108860778528776) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 1053965467436007520) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 15033172032) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 1053962166686400576) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375457) (lf 82473304375316) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b641265215810e485298ac04724594c4e077843501892bfe57f832b16254c460a5801500ed4c3e5d68bab064a2f0a957c7bf0e4920c641887b90f6e0d3a3e5c275255d1cee42787ca87eb02241fa40a7814e1cec09b43f981120fe2986cc6918de187463b530b81d6154a984c05b073d4bfe3eb844c8e7f1cfc05352cd85a20c0295dc53d25fd1cd639a80a6a5674acc118483590aa20d43464bc5864a2f12035c05b006a01aa004c15b01a209bc004477d86120c023a6c05b006e01b2004c05b0e9a1ff43be822f0012000c95d474d80b61ca43a692cca60f0c9467642a78cce0a9a389c0a70e2607b295fc00f014e4afc3864259810e0962982c2850c991ef641e87bca60703f496d47c98f561f22980c66305551cde39b80a6a44b029c912844aa5ff029c2279225a44a1cd23a0c2850cd100ce019805b01a206640368741022d4bf6978834ea58b081c96242498626092297dc4ed08f2141426b52f98a0a3ba2952c06725494bde03f8248a5d71a7497552f5864a0d1a40fc8630f3f21543cf4783903e1e0a3c2c7dd0f561cca398c7850ffa1cc2979c0e105451f1e04180e10f8d4bc642187b08da71b4c977c6ef108221544294793815a02e43c946d58d3a11dc27786d48e3f1c7c3f352a585024a92976d24b0a814bae35286d2a527218c3f9c8550fe51e763ce88612525210e42288428e7b1cf405352e98fde201c43347e190aa1f82973c5d51b5d4b961a387238e461e7237cc6af0a121be2971c5d524214b86158833306314b7e06f92c890bf218442f928c8e831d04427872680ef03940b48076a5bb10dc062471981ba1c62954c0ad01664aa296dc06503a60ba40a552d9814e4afc3c0477b907a1dea3c6c8610f391cae427872a853f1e3414f52178d1a1bbc90b8832a5af4b4437c52d58d3a4a34968c6ef242e217a965d1ff10114ad634692b510111f1e026809a8eef017c96847198106010c04d47158f92029c38c873e8e171ddc3be870b0e2a1c943e392ca8e731ce405352cba59601ba3e1c83d0f854b4e3be87fd0f8d4b461028230a59f0d4c25883a2a59b01ac000813485430a84053478f909e1e3a3c9c04500ed16ce2d980a68e9320f43a4473b8e9220f439c45b38e7616cc09a42a18e7a0a8438a8792a59700141cf52c981064aa23a2c84d0e8907ae02e81eaa58f017401a80d102b64aae03580a725561c92962c28d00ce0b9c11c52c3903e1d6295bd2b70eed4b0603180768eab213c3aa4259841209623dfc84d0f7d4afe42787368e274aac3b34193810a064a387c0ad054507ae07c80a70e6a1cdc39c870b0e1e1c4c3b387550e9207ac0c48505026d4af607e814aa57704d403592b98e8a4ade4268724a56b218441952b1810e4ac291ec0892479206642a8818a5671df405387150e794ac61448254a55f081411752ad853a1e36053878d2557213439a52a98096026a953c067051a4a961038238a5470c2c36e52a180ce0a34103823a9057196c38ec71d10554a7e35286f7253b4804368529b870e12920cbc085032d480e21f8536867f1a94901433d867e02fc19e52998c561c0a3cdc38109491c86390879a84230844109869aa52f179436d46d589361f9c36a871f8e3e212294ac4f903be1502949c7ad06914a460a08302a51f061c0d3528d8d4a49da934d2690f391c6e421871b0f620d1a945c0c30a6949e6377854324f2214a944c6bf06161b7a943c7b506914a16105802c8e471c8c3d652838d621be2940c34905be49fe3d6879590c21e5293ec5ed0cd149ee29f87e124f3215440052778dca1be293ac69d0da949ce09782de906f20dc34647618ec21f8e42287e28fe31fc4430875ca4e31ae438147518e3e1d42937c7f9100e1e92936c7df24d721843f8526990c220fa2f0c5e10db5499e07582a2a4cb17b436d52638e361e6416f526189ae1a343fa8845106d497e3ef87eb90c21faa92ec69b24b7009c0148574a4b3085c1458252a4af1adc09784b4a4ab0a241285253850e094a928c3e90829493e37286f50cb2217c4308824a49b14fc925c843108a200a924c08704120a24129524784120942922c06301ce01da265c35d09951f16044843906ba0fe23a5c7c50b67207c3a545a98b5216cc34d5243816e02f401652418d3e160c91fc6ef101a211442b420b8416083434d523d88760fe291dc0690db61aec35e83aea47303940e3816903e548de22180c4a46b040c24852338d1e1a542635231839614ba917c2cb0d3548b6072806302ea01da0fdc0ab017207da0fac1fb015a07d2915c6b90dbd48a605f81f6a44f03ac1555225909a1f5a265c08908720fc2262c4cb0d221312910c3b1098914c60448357244114b629880c10a59488e21a8532a443103c21883f0a43f1bbc1a3885310aa1eba90ec227044a00b290dc4f10dd20f6490cc4d50dde1fc490bc86110a148561458254a427083c12852118d3a1b4c2bf920f9082202e42a880aa41b1ba4278826324171bbc3c5882d10b1482637484f107b21362903c4ed09ad481622b846b0189480e36986f7240320fc8ffc86110bd47f634e86a90da947ee18686de832304340c851f98d2a1a442e585c5051e08e28fbc69d0d561b528fac483090a00b28f9c2990cbd47c637582b106420c5a8f7c4ed0dd2141423c84d4a3db13dc20351eb8532098a368c69d0da1) (ReplayFast.packedGroup 6 0x4f763b18852a7b702b40c753d9909249d29ebc7e309354f563529274a7a7200440187e11086126c33f9274a7a315a42b3802ca75b13e49d653cf8902138a9cfc4ef273d4f3631980c4a7971aa493a93c9a5e20d229e3c1d90a9d099614c8264a78b0a4432353c3a5de49d29dfd3bf09cd4f061b48414a77f1a4438293bd839e4e229ddc3b109494ee63c6875ca76f1bbc33d9274a76b15942c753b38fa61fda9d8c08100fe4e8a9d7c84310354eb603e807b2757078c0d453a98fea4e9e4219274a74b10d423780c4a74715642fd53a1887a191a9cfc47709b14e763618708a737020c06f80c48ed307a43b48092a733013c04e539787ea0fe41ab841ca61303b498452af873e4abc037442980ba12c4214874b02754e562b58604a7270a0c15340438086027226ec1cd020a063a0c8c4dd03214e462b586488217042c0c7538f890e143c271538d81fe4e2e0e2818ea713063c0c9810d09c53ef62b98fbc8b7b16dc2de869aa70f15d434d5033a0660564848538581d607ca9c1c0bf03e54e0633282aaa6ff1b14380537d8a32152a1b0c36106be1a6a126c07f04ee0c4c126537b88fe12929bcc6310e014ade23b84d48e1f02fc387406b83fe01ac95b822ea6ef039c15142a781de0a9a9bac43f075d4dce03281d301894dc62a481f8a6df1b0c28c8704a6db1f74227536b83aa052a9b4d27f068d4d9e31d8700a6cb039c99e5363802a4b029b0c5650b194d7e3128608a67b011499e535d850a0a8a980c28526014c660329318a6b70a0c933535983ae0cea9abc28303ae4c4a91bc1d7246d4d562b5860aa6a711fc3cd53518c4e03123d5c28305451dfe3d5877ea69f03f40a9531183a6019498847698e561da29a6c4fb0ddd4d2e118800d073d4d2617c82f385e61a6a9a3c26f0b36194c3105237852248da9a2c5650c154d0e2b585ca8ee71dcc39645af8b5e0eba9a0c69b0b0e08a299fc20b04514bfe39a92fea67b05cc960533b85d20cea998d33106754ce637f833c86ab0d541d7533789fe4a0a99ac04725814cce19e833b0d864cc61488700a63b0d441cf53098a9207da970c433075d4b5e3618700a5ab1edc37752cf8aae4842963c4690ce14ace22f86708e871bfc1488342822f024c3968743022d4a7e071841301394a0e37792078f6e0d221adc35b06b21a6a8f6c6c30a321c023b9c773043d05be072816f008a4b02430c853100a14fa42ec7d510a50c16071809a85fb0bf4349830490b74b4c1cf485981be07ca0f5c1bd03d5215e02f92b290ab1b9496b470b80c21c2a428c1b3258d092603f8248885310a4967403381ee00ca427c6e525a90cfe372833e909b06cc98e400983660022422c421261120f637592e0906f1b9494f482d8dca4a0a037c05b00dd01c602d807080db016c03645f98dce17e22fdc6e70bf517de37385f68beb1b9c2fa44d58dd213522c0c69f0b0108be02f822e812f01ec04b424b80fe092a0c4c07d0311062e03e818a873f01841cf409380f6024a1eec08107b90e76030839c874701841d143a180c20e82118c05f046104ee02e813a826f017409b413980ba04e209ac05d02690f6e04083da812b01ec04a4823888e47b224ec6a10939128635084a0893f1a8424f449b8d42126a37ac6e50de90c5e375831689b31ba426c44d78dd2135a410c6e9240d0c76375831c86371bac18d43198dd60c6236bc69d0dad126635084988def1b9437b46fb8dca1bea2c1c69f0b0515f634f857c8aff1a7c2bf480d908a20da3f6c8450fd91e664228798900f211440647d190aa21423dcc8550fa11e2642a87888ebf21543af4711907a1c423b9c83d0ee51d0e41e87428e6b213439a47b78f721eda3d3c7b90f4d1d963dc8764900b201c40247f9900e1fe23f7c8070fdd1f9e40387e68fab201c3ea4763900e1d8a40ec82d1039205641688148fa720b43e9480f905a203a38bc8610e2d205e43088168f571eac41147dd8f561f723fec7fd10411dd63fe87748e1b213c38647bb909e1eea3b8c84f0ee11bbe42e86ee90a7216c377485190a61bba41dc8510ddd20e642c86ee9067215c377468d90761a323fdc8390d191c5e419868c8a031fec280400f8e2e003a388c711001d1c36386800e8f97017c3e5532f81ba010c96052fb8dd24bea37cc6e50df101de0318076a52f1aec94b532d8d7a1b7a92cc08724b1494e0439252a4ab021c92a5247810e491a1f8c08907e1028604180a08473019c11c43f381120fca1fbc08907ed09060338240847b019c11e423b80ce08ea11fc067047d0946043825084a7021c1294255810e0952909c0872425095e0438256829701940a5415180ca05420a9c06502a50276041809c813f020c04f414f80ca053a0a6c065029906460428190831f02140c74195810a0652981c1672605178635d85e0a6230a4496e52bd80ca071c0b5814aa02b071c032816325793ef62b8802c8f1720b43c5409b8106026a7c7c6bd0db51e3e3c7819b03323e3a3c7cfbd033e40520b4c065038e05a498847818f1e1e02995c04d2653020c06f809a875f01a41d75327839614da992c48709d11e0e31287068eb31e0c3ac47a98ffa1ea23e6c7ab0f994c8e0239244a643117c20a4753909a1d4a98fc07b019a098401d8092a63b03d40ab8134a63700a41ca5319838e031298bc20704514b661d584c8849b)) (q (ReplayFast.packedGroup 6 0x5326048840d90721f4c20654c78d96130aa62c4ed0a0e1352a61c4f710ba208aa60c6110abe17d2a5fc379071600b2a5ec1ad0ec2127a98dc015263552ee1958348a973013c05053558112021c9aa4829900e20a2a5bc5d7122552d637286e7132a404c4c454b3a2ae3f8c12e9170a9630224043861d0c122622a57c4fd022a50eaa56c5df0b1952ae35a855f242d4a663609298a9531a8ca53c31f0e0552961308fcca947155c34f9216a943111c430549fa8a21502a4ec45d0aa5526e8ff86f68ff71feca0ec7e709314c9627d93c2a5b30f648f750078a06213a7c5d011200e066c7c5527388ba106292fd3d30a813eb627f84f3136113ae7c4896f062613aa39ec6c725b10f5e3fe873c87a70f4c1eb92be867f1a74199833e9f4b242c2ea89129f273e4c7d282db1f5913ae041808509d625ba88fc25f04b63f5a7e1cfc304ba447a861c0890106118c20c500f8ab215fa802c2451f113ea604480850a26139a7c4c087200a3e240cd819f201d3e268028083010e3e240cc8fb69f47020c0438085030e02447d18fa904b63e9a85ac5d10b1d42ce1ec84d49167022404288b2a14b1adc939500389fa1adc0978115096a497c24d4ffb8ab209141ec85fa9f47020c04380851f4642cc12e90b49167120427444eba0060b6c7fd904103423e4a0c2d0a5030a239401080b30296054c05a833b116613aca0e830f11a128e62f386da8b4f169c34d44eba65a23441588089010a13ac3d38319030e4c944fb44eb810a21a427589f7030e430a275c089010a121c87a84eb1472140c41648b3804202cc0a58153116625ac996941d82d6059c4b750a5830a239401080b30296054ca0e949aa007020c04290a5200606847d2549b92d60c844d5549990721c7432c5497848a0c742fb87a3903a1e8a415c82b1071525641c90a7901e15f2802c083010e02147d390a703424012a48c81d0bed523e1908954a9134b4437b50f581120214243852109d5404e044808726bd40262ec891e9f1b1baca40496f810602144a9cf8d21e90616059802102a652440c2895312dd3eee35594969f1b3e34809819f1f7525be47288bf12ba1aac1588129016a02cc041833b13360c84a4782df1f1a0c643cf879692a702cc0108153030a239405a8083010a0ceca4488b312a6061ca4a936f12de0c948048fad034242ac95e90c2a92b02cc05481f72931522635582b10252522445c8321292d52260108187292a4af4a445263a4c6219287ad0f5215552664598187292b020c04294952019525e16f92750e42212aa4ad0af03423eca0c2c0b3016a0cec0c254938fce21248fb49598a3215320c2c0b30042052c09180b30042054ca489493202a052c0b381110d3a23943758185116625644a984f3030e11dc42987630ff2069c26b81e30a0615344af41858d3a1bac09482b10d56061445e88b909de0c849318832830b524434e86eb030a13cc4cc847727ad524e80a80210166052c0b3815312ba22fc0c2899aa92302240429324a91f1aac15883212501523638f849a9f6306840cc8fb0a7af4f5c419548ba82a1262a44c083010a5212a43c69d0da2210487cc80b0fa21a0c2bf50f5a01206847d64f8d8332066c7c6486f833e3f020c2c083290e21bc190818512f121be7ef819b21e90616a43818510de12bc044808300f20c9c195899526de25ec0f18fb921f2067c269901121fa059425f8f6321ee03241a984270e2a0e72a43c0852152430c0f18321065625ec9b78994a90b40a4862819f1fc14ae6143820f04751d363a692b90269520e140947aa903091441d878d062d085610a82170d3551fe8f785050fe620042a0547d80fe09b439e547b840e08eaa3cc535015a11c2a3bc0ef08e151d635686f6a8e70724062547181d651be0e580c4a8db09fc923546b8052510c8fa8126a66b039499a54699fc600e4815485f90be20faa33d1e7228616848e754658bb2160ca31d20f0da151861d2802ca8af0194a2b545f8ab21602a2ed2ef23ed516e14c921ea8b34ebc2fb50618cb640ce38e8846a04740cc8118159213e17cc8305023a04617cc81d5293a526135aa2bc069098951561ff8094a8a70a3419d5451900a214aa27c08705120312a26c28d0471512e0e4833aa8931c343935447815e0cea053c05d014d511602a802ca88715b497bc6c90d351e06136829d0f024bdaa20c1cf05120cea156c7f910ce1fdc40e86130bea19f437a42a5855a02bc152543f866647dc9009276a87b155c2bf543b88ea126aa1ac475286950e62a09437900a219aa1ac6f909361f8c4325433890e1392a18c6130ded50be1c084aca85b0da424c542b8bd650a625286950b19509e240879aa84b120425254238516491aa10c2cf0dbd507e403881aa83b1af4a09541b90721c7432f54198db6505e347858ea82b1f9c4295413861e1b7aa08c4ed0a81503e24084a6a81b0fa49c7540b8fc2202c2be86870931502624084aaa80f0c9418d54058bd216329fac6a50aca0fa427193f50c09500e41d88170bf150060a093ff8d9613329fec6cb06014fee1c3847f09514fe61c384aca7ef11a42a953f58c1e140c37a53f3907220742fd53f188fe129a9f7c2b705a94fb61c68592a7d703fc0c753e988c6154a9f3c6cb02820c029f2c50309c94f8e30985f88f431f8c3d053e18aca18129efc3e909c5) (q (ReplayFast.packedGroup 6 0x1a1c26c5571888655be14580c4aadb111c29f471f8e3e47f2ab5c207047155a618f8cf4aacf0a0411f5565840e08f2ab1d3af24e9558634b85caaabf034c001555d8d320c0aaadc151269e0602aacc0e3013d1c2e21e828b0c02191a001c0030e15555e22181d70dfe14caaaac6c3090e148426155538a4250ca7d9c4ef1f6536b62ec85d71b5955461b6945e9f6713f427d8b4490df3ecc43790aeaa9f1acc35486af1e0d553654e84f31481552e36485630b89552607382aaaa8f3a241b68e54a40712e4901404381ba010aaa2caed15ea0db45775543841208a2aa0c48109c954fe0e893eaa51f13cc947553d8d360d6ca9dc56f00594a76352929d0de9494e1079252a677073c144933aa6ff0d049bf833aaa7310ec26f85328c8b15c41f386048c87190c0618644845f0a0411d422383fe08bc11187710ef154de027809aa9bb1a9c2ab94dd0da11ffe2ab88010ffe202c8ff857d0b321bd2a76c5a129d954d61668592aa6713bc23b8498aa631bd49009274a9e307fca78552f8e361b5aa96c2db068d5146a2885468ed3032c3b4552b89221a6a7d9c1a103323ecaa94c34f0a8e20143da55278d221a641834137838212c409b552585320d3a9ecc6a909661fbc9ec55238e56024aa90c1a101960252a8fc6cb060d547634884a6aa371a54255551980d2019c36385ca812f098404b53c78a064f1aa8bc8470dad54560ff822eaa2709148f848718e3e1b5a053c42b00b2070425888710003034c1378735014e1c94000806caa23081442b477784ea1ddaa87c0bb01720ceaa86c91b053223a2a85c85f25d5542635c86daaa0f02ec05582aaa9ff1b4438b883ea723158c2c753818d2a1a3c26452bf8ac6164a2e6c4df032d08ae363822a8b93173434785c88e4f1c9c3b88222a55f1a9437a51d587d218128e9c6c129fd470e192928ca2930d4c1ed486d8d8608aa006c4f50a81000e0068003255d1d0e37f83068a8b1ae436e40378a8a00dc22280bb017202ac034806500c607e4098887b11b60e648a383cd0bda413c88782ab12360b6c8768655220a1d0c88945458a8a21b2808c475093121b618791a28a8b0c3c8a441318d7e0c2ca7b4037a3a60c3c43d80b9015607e401b813123a6018c1858545228e3d922a2c0b9015607e48a3806900ca413c0ac890329f21514264822b100211cc47987e109ea126a1ccc06700ca018c7b6905902b6435a115c06900ca04ce23f84c8826302f405c86bd202100de032909b272202e4055803703f2443c0ad887a806f01a48e680672282019484d91dd23aa4e448e980bb01720164186886d11b604cc09882db23760d0c35c87010db64e042f283bd230e243c8e1826f01a608ac1cd8399006e4afa9c8c0631f0147a62e593910b9947560328069098a23e28e9d1a3229302f405c86df265a404635c85349eb7055c7ad4ffda022056c0ae8ffca02340440ac904aa28f240c0f388e8a27f474c8a3913f0b3245228e9d1e923a6166c8ea51e98b3a16848f45505817602e4033806506820bf2a81c3472a031edc43454ff80d2019c31585cca9fb0c7c93848e186422382a7dc32111094e0605d80ab270149ee93d8498a9f321ec47c812f11b553de0338065056e0c0aa7ac06900ce53ce2b185ca8c07180430185c4a9e309bc42b470b8e1608c2940c1b903764a0293fd27f069153be34a8699043153b613d8230a9d7006400f8025005652c68fa84a8a92f0224043860f0be652c44c489830ad61832a40c6370ad61712759c35707e133d6362870299b7084411c4ccf891232b61b2869a87af0f5c31047a5a7921b5a179c6ab0f4a4dbc8f6851905220bcc4c68cf519070ce44a2c54b28ae4812179c6a705e62e643d2936f0d4e0bcc7598ed729d60c7c340867b0d3a2512179c7a526de47b41798eb329d60c7c340867b0d3a18d476d8b9d128b061c18c87a70ddd0bcea7587a526de0c7c35586810cf61a74a408c830f4a4dbc340869d0cf60c7ca75948123da1a9c179863f19b50bce3d2936f0d021a7433d831f29d652044a386a30f4a4dbc28c91ed05223acc2f883390c8e0bcc340869d0cf60c7ca7594810c1e2514667949719592516a768465128a0312a76c54f083225149cd42f387f21f142b6848905e61332a75c7a50d46398c6618eb38f4a1a8c24385191d6650caa74c43d0bfa0d941f94eb38a323ab626e84c69cc714642a5847f2776130a661ccc309de13cc5b04cc39cde13f45be47a58d4e1aa43518ead0f4a3a6c28987050e020c7c30786351b1e3acc66194e90902398c27e8b6ea9d31a0433e84e509c6060c1e883190f4617d2661c6a90d0219ec34e948119851e9635386a91d5a1a04351867f0cfa53a43d28d8ea92f19ec33e94ea8f4b1e94380860f0c6a525aa75c3d929cf20e440e85f48f4b0c7c28194e706321e943fc84d709e62dbaa74c6a90cfa1a8c34086a71d5a1c0c3078635292e363a3fbc81d0fed525e75994e7292e330aa73c18716dd53960a68306a9c70f442fa54e180ca053401080c4a9bf019c11d802301895376420880b0af9498627986e90562061c93047f18fe206a2a5ec0912979536e31594d98d821c02a6bc6a70da1535623f94d38d961a6a970c3cb25c20f3aa68c5590af9533e0e4944ea86b13d4a1a54238aca4d14a118604a99b0fa420d54ad8ac652b2a65c7d51021) (ReplayFast.packedGroup 6 0x218c37a56bf8dca1b9c78656bd88760fcab5dc5632c895ae631884590cd14ea636393a8ad6f0a3c11c56b587560f32b4ec2092d395ace2b18590ac8b0eacafb54598a061c129d4c3ab0b95389eb228e26a49b1f4c3f24e69a49a49d2713ce2709ee13b47124e279c4e13c473452f78ac64bda910c3d927513486a2c86d090e31aac3538d20893b21c424e5015a02a4882b58c4f509de3b1ab57c4f509415ab62768e70ad57119c20c56a98d4a1aac3538d52ad4f157c30885f6ad4b1a749e156a388fe57aab50c0b10a5d14f688291b70a7a46eab4fc6ab0d5233fa6ffc6e90dce37fa9dbc84b276d577eaef841aad3b09fc12954a189ee5282b4dc35707e55a6628495e1255d5a5e2848decad2b1a4436d5503aa061bdab49d06125d55a4630b85d70cb15a3e1478648ad1b1f443d7834e8813111c0488408ad171c641e4568986ca1632a9ec6c12a795a1e2849294ad0b0d5c1fb556388fe558a3fac7ed0fe95a0e27c84ed16f5069e27c81a69d2f141c74b4f95825e3e52b40d68109e213b472756819d8e13dc723567f8d9259f62b7869aacf7038404d56798a1a141c7515677acee3b1c2798b8aacef13b427c8b7eacdf1a54348966eaceb59d427684f71c9159d672884f11d9159ce2768ad8ace32cc42768b32acdf08d42e746d38d3a1b4ab36c50d1d3d59ae9769274acd30da4a31566781224eaab32c5630bb61632b31c6a71dd9598635286a71cad597e363869aa50f1d8c943565dacba2d4427b8b8aacbb13fc27c8e4e9c97392c27b84f91691373eb2e8dcf09fe2ccab2ec4f709f22caab2dc4ff15b5392e72584ff17055966364953cacaf120402a805109555956195921e96b3595427684f316b1595673484f916ad1c6e38d86d0aca7183c149866ea8c7518ca68526d89de49b2b28d4d1283b5074408564f88ee592e23a8e9cac2b13f4b25526d86da49b21fad61507e9532e37a94cb0a7d15e62bc9216ac9b0db4a45564b89de13d45ba56498c3a1ab437a564786da502ab22c4ef09f613d471f564388d219b2b20c5ed0dc5580eb018810ac7f142437a563d89ea2c22971c5570d4e4b8ab12c60f2c491d063a08670a60b4c14338563b8d920c0a51cc6bd14710036284800cac73121ca63548b8d42522ab1bc0e10cd958d624386cb0282131ab19c4630a9d58c6231854aac5f118c334562d88be178c334527d88be49f2b15c6b90e01532e222860f0cd1102e20594cb29a157e635395f8ac5358541f95627809a0282b12c2930cd932b61b18cacac2b030c0589614ac47157c30e85f4ac4319a433582812c3f03bc151561d88d219a2b0dc09104cd58662228670ac2f10f40625615854657f2b09d20b04cd1f5604888530faa102ab08c5e90b1d583eb079611168213dc5ac561189f213fc713560f89f613d427e8b46ac1b2d8c27f8e309b93372427f8b2cac17078c9415609888a1022b03c32b25055816218854aac071f9c25056018bc61722affc5630bb6163aafec431087a19baafdc43107e557e62ea86d0a82b505425055f78d8e1712afac35d08720fcaaf9c61d28e957c61e28049079957be9038868abdb1b9c2ac94e7a47e15fa7f9c6e70ab2539a7eecff31fba195c7fc55eb8d861a6aaf4c1e303ba2adaaf3c6c70b9d5796282949eabc71abc2868854abc350dc29f55df87f210c420e53e3a7c62cd274bc5091d2d4e9e35293a6abbb4e342a655db83c657661909592abaf0cacac955d5a4de0c72ae9c6a9278557460e78340ab9f20749d155cd88c2031297ed2fd24e9572e0a084c4ab931ac419586f6ab8f0d941fc54ff8dce157c35394feaac71af426153f3893e1a1e3f388108cef10f414595628ceb1a1c33a86770bf61fdc26c468790764fcc9358686ab8b1b042e755c386ca0d5c2c6556384a600ac1fc54c58d4e558ca6053a98d4a4ea4a6255918bae3a34ac88864ab83175ca6b55bf8d2a1a3c26155bd870652b2addc5d90cb556e62ec95b78fa2210436b4ccf999e0fe2ad5c5dd0ac656aaadad3dd035956ce2ab85d3292956c6a0a849eab5f20644138658ab5b157c9f94e8d8d5a185c37a4e859d0a3a32ad5c6bb0b893a1630b8e849d0f184c30e8e86ab53078c5cf54c588ee5312ad3d2350d354e7e245869aa4db11dc9cf926d09315696245814727fd568e28691928dab045436a555baab605faad0d2d50695492e9258546ab3f1844745485f90be49d26c7c3251b1d2036406881b0bf5003637c94370019567622e854aab3747fcac755998706164aacbc613106d565623083850839564e9e491f6ab23210c975558f8c2e51d2ac6c1c501894fce37393f2ab17078ca2855898dca1f4442092eaab0f210436853e383be2a3a9d7d3af27c555f634f957c834f078c0d355858d721c12ac1c0db053d5606199883d103f207c37b557d8dce55f2abfd017206a14f481b557d8ab24fcaa6ec28b0c9152f627e94bca99313fca64543f8d6250fa126c1bb0499447e2ea94dc9f87447c7e15479886a51e2214c1c10851025e01d8096a00711d4801424984ee0922019c15d006554e60e895388b9b07442e6552180725482731c6c31cc555ee2e9943caaf30cac416557789ea50ea984c1cb2611213602e884caaeb0a2492354b58dd652d20c8c1d1032149662ff9258a4270a1c909557387ea0fcc24083570955000e2d080028d0f)))) (q (q (ReplayFast.packedGroup 6 0x603ea6d862b2532176c9ab866ab01b048c253580b8d72504a96ec0ed25b960260e49330b00f0c3c0f9544b8e021c14148944aa7934f24368580588d2152ac01c5d12c39600614c834aa79b18c49e657ff8bae1b4a3b0c4f308ee045424d8761251d5ff61429470aff7144c2a757f983c613e42a05305a60a19a2bfbd0291ef2056483c57f58a0e20b2bf9c0bf01821922bf8c6072426173abf7c0830112106abf6c085011213a2bf5c14727015fa694f9788afcf04f418157e58d221a4c08757e38ace0dfc2c657e189de13ec4d857df8d2e1a3c18057dd8b7e1a6abedc5030a9929de1928a76afb3075c1a057d78d92172abbbc4f72e4959e6b3c97771d8d35666ac8e22aeb715a4b0856cf8d965b3aaa7d54f2eb521862848860afab081c94857d3856e510a7fec6292f8e19ba131c24504c53d6e28794329eab3ff47b18f5b1ea95f4612d83469b831bac3738dc0af4f1ba43758da0aee70dfca7554a58c46181a9cfd7b90cd94486363939ea237090cbd35119a23239ec27b8e30a23313d427d8e4ea22f452ca5291169fff19343364fc39f8645347e78261223139f6bb98e7d09f639427e9c0891ffd3f167e291511fb2097c8904fc59f8a096c1308fd29f8b3f1412e911a98f70cac1928c7aaf9f2f8427d8be2af9b10d429a57cb815202d415157c984fe0952a69c48729a55ee606197b8af8f09fc1428606af8b1594aff862328da181abe1c27f04a15f061889190839b07340a657bfa2da3f7c1309124af7b01542c657bbaf161eaa9aec64d26b95ee605882a2af6f082412b57b5839a04140a557b386c612427ffc35700593d5ebd890171eae056c7ff57b1af623d740ae904eaf63055c0ac8f64af5f0a2412957ad86c60fc2bd5c30305fe074c0a657a9af365b7ebc496deae5f02b4b9757a78c1e181abd2c14125224ff4bd1c28d047535666e383211ab15e8634e95b6af3f0c941a4579d8aca4f8430582092f0d5e6e15b94d2af330914133564bae56592c7385797955240b2bbcc6c9253e1a6a67bccf72ef15e56bc2869aaf27205c2fb579197ba2fd41908c0a978b5df45e28bc6af1f0c0cbc6c1090d355e2e05780ad06815e26365939eaf0f182c3148250af0b0ae415d802caf031a74b5493c2a53f0af4bc0404f809e4a7abc1c1d502fd193605780b10c9953fe34e94feaf030afc016577f8c9a19b2bbec32b06662f7abbdc28f04755b9635296e4aa631a94a98400180be0002bbccd6b06663422bbbc5091d395dd62828e04aee713d427b8e32aa3f1b2c24582bf0d3551d6281929c8a67555c299852d03aa547a37dc6fb28ea3b642838eeaa5231b2c94857718d320bfabb7c325103e0c6abb6c325065633aa554caa921092ad68c8916f068a43ea558c325062d2a261908a88955305647be4aa7954e2ac42868aa8955f2ad42828aae80d709bc0354cfd9aba0ccc67e4cf786560c9467b576b82924ffabb4ce030a0e382abb3cd610a1a357a080c10102061a6abb2c1c906815d8e08384c8aec30c94ac7575f89e2578abaec6a918815d6e3538eb0a64b1a7499240118022007c0318069072a0f1abacc48d07e55d5e008801f00c601a41ca83caaeab07642a95753887e0f321efc419272e0f7c91e575189924dac261574f879a57c4960574d8d4a1aac6ab574b8d221292ba4c16f078d5d1e2ac85f4ae8b11a41e65743825e41e2ba0c5032af15cfe36485c6ae7b0cac1a3573b88ee11d46f655b98d3e56e2b9cc51929b55cde35f9264ad975b2c41d57358d5e5c6c37a5733aa021bdab98c32b2bde5722b97c0b10a6d4b4619592d12b1d5cb6abd8e18ae5711dc23c8e64ae53174c30895eca413119422980c48fef1fdc904572786d20f2ab92c69d2ba55c8e363869b2a7715b4a9d532187024c82b90d67f00595c7e1bd84aaae3b1abc09795792e374ba425a57198d16135a42fc6a510bd545ea8b857ea74f1be49d388649a4f1aa43558d268feb11e43fa54fd8bc653f2b8bc15506215c561d583c4ae27176414c871aae2318aca6d866b26ae19a2a8bc80f2a2d57b634f87d1107657b441388170cb6096cb7b520fa41e1b5ab87c5d518a55c36368920fa41e403a3fac6b7025e14143fa570b87a24e8aa4dc6b10d6e3a929d9c6872aa11fd63fa84d6880f4ecc2034825a9362092a7ec3ab0b91204e409880b0f6e209c1a394fd0cb54a4e35784790a1a4a4c93b57098d3e516ab83c4f118855c16403957aae07140c42a57018bca3e3aa1cd43924ed5bfe18686dcadfb1af493256fb888e5142b7cc5070a123a6a553c5070a122a9ab4bc5072d2d5bde2ac85f6a47f1b9c91f94d0906320c432f56e3853247ccb718346adeb1ba43738edaa92320e42ac949087c314941f084e68feb1fd425a55cd887a32b41fc445188a25732b79c7f70be95bc60158490addf0f6420356ed86c20ebab75c69f2bd9336e1478cdaadd302c429a56e78bd65422b72d27524021bdab71c71d0f655b8630785032c555b7e244921cadbb17ac7c756db8d821c0ab6cc0c108e153f630794fcadaf0a645fc56d5891257aab69c1570a81532e400886329955b4614c8bfcad9f122434d56cd8c265a4a9e0c3d1278120ae14c882aad9749ac26b54cb8d5e1424a65482f900a20ba92bc4790a0a495ab64d4bf0b195b1e30995c8ad8b0a6432d56c3976e0a645ff56c18fa2) (q (ReplayFast.packedGroup 6 0x236247dc5d10a8a1b7435e9905016602dc29b80b5068623b446f892f11ca23fc47d83212b4528be27c86eb03c65a324cac995048a28bac85c3832fdd27c64bc824513e13dae122897907b225ca7a7d74503ed3d367a78f6b1e9a096c7a84f6b84ba097c7b5558b89f2562ac84c083010e3f0ac83c245129555863499560b20b0224042869109d14a8e35f92a2b2071f0c1cf59018f926292951c5d1254563fe48b88d9048a23927b7c947144a09144c64f69816a02cc19d4f4f9e9e3da41308f6eb16b1b042b598b4b1fb02d40598340b1f7117c1c185e9083a16543e392b2b1f31b9c27f87d0acfb1b04b3e4b1db1f22c7427a8b16b1f313e427e8d7eb1ef00a4246988389d2620c2714b3796762cfcac78b369bbf377c27c8b2cb1eb2d8c27a8b8ab1e713e427a8b5ab1e363c427984ef162d63c658d84fd1af963bec778d9509f22c6ac77c4f309da2c72764cb8109f23b22b38d67109f213cc6fd58ed89ee13fc58e58eb810e02249a25683ad062e1c2798ec2b1d31b9cb5252d78a424b5ab99c3252e665e7ac73c4f90fa163961488606b1c74bc4afc52b5a56a15f2209c3cb079a03742099398b1c3155ca4a58df864a213ac6ec1ef0a3615329e4c6ab279114a62949378b1b711bc55758d9affa19a2c6bc46d0ce1037607180dd07992af62358aaf83e2154a553caa7155e2af2c6ac6c9060d634e1d595e6b1a315ac3035567b0de559c3354d218abe18442eb8d20b19f15acc66c6350c0d173607f85ccb197075c29758c98dd6487ac63d7632ea1631619c814cb1870d8c26d83f8b183040401658bf85fe0c0c0e9978f29aa0532c5ec481094e62ee274953f09c562e61a394a78c1e529ac5bd40b2b0d62d631a85c4b167012c05058b1871a1292bf4d7e90059603e31585db301e19a2bfec4432ff94286361852b0e09328636086350b8d06f60dc81bd2141327e6528c9f2b1e3282c57c47f0d96050426458ad8a0e4abab8dc6af2e3649dac55c4750d5e1be4284971ab1374fc402984a4aee30ccc1588316a16711e485954a5888662527d5c56b29491dc6bb8989b1f55087e3bc8771043d493e2e986170d5a493ac54c4630829629e3119394aee306847d550bd8d225dc270dc07f00fa42f26b3ce1b1ace0ccc683544d840e0bdca264003885a000ac52c1b501b21cfac51c6430c8e110c38252e5a3e20c8497258a1aa0252eac4fc54b01da1532c4ec6a109fa1f426c7cdf51b1e3aea9a1c6492686192a806cf91201a066c80b485b885a07fc1a8885a9f573ee40cc8faab137067c8545033b13240ca858c1a1033e42c2819cc6318ea174c635465fa066197ac4cd89918c2175c62e58998baa17646345897a96e247ac4ac2910c91624e7bc815b20f13dd67ba815b20d9624611f823b05da0842c47c21504a140f621d8eb2a06340f42589030832f133c0cb588d842a4952389c2710e2541160da9044b1170d4c213839eb11304240a9569b88625a6ac43c3d109c562161588318b10707440c7588183aa05423c0c20104b61e02c3fca991c7604bc68b52ad80fe09b412d92acb0fb0efc2a94a4b970a292c0f38b36a44707549114287841e0a1c11c479381fa1e4c0a54a8daad6011c05792c0839b04140e6435d88720d741d74a43951a079c0f18a42951b2a340ef8b2eb0f761ec7068a9503be2cfac3dd87b171a077455e587b83ce078c5285879b0b213a4272859106ae5af2c3bc3e909d161d628984e4b0e7059cc38c0fd029d61be147823eb0db074c0a856058a225814271586b89fa5a92c08c4f3302161a60a0817ea59f1a9c96754118a0a5042c33c41f0899619627c949e89430454250586386161afc36e586189fa2bb21d6c56d075a172abeac309056e5f54937585f8d3e521c33e867b29cd617609184a8b0b71a9437296a4b0b31a5427284e906ca5af2c2bc43b07e1615630b85d7067d57f62b585c68c4f57f43138604a597563c965957ab0a713cc3e853ab8d3a13fcac4475d856213e49d583210eba1e3418c55b78d3a13fcadb55afab5e17d2bd2c0551fa549be18497a48deb2004431853f0ca21bd226bd26f09ad524634f9490a49b13ec411924d202160a6c1493d4aabf09bcaaf52638d62498c4165851842208f2c27c0e50aa50e7621383530739085e12a8251042e1812c26c5650c0d612e312866ab09318943035459863e5162c23c1f903ce61160348065209e12c488358438d5e498c37c584182b6443ac1fc06900ca13144ad4951864a2542c1ec4f70fa1279e36586c513cd60ee30083f2930b1bac3738984aadb13dcab65839830e4beac1bd11f112960d623a84b2b06711141e35831870e5012b35c4f52cd540ce81986d09ecf05640ab8f66b05f019c03286970d1e0c0aa24d44900dd5236a4686d0b05b0ac419082dcb05713ec80858299082609e3f09010b04b1b24a7b551baa36164ac11c387295958562e0977aa8ff13b4a3f4b59ac2a2d6233bc6010ced025e0668096b0431b94bd34dc18dca37028fdc6bf23f551ae015946aa9571b9ca5543d381020f4a3ffc6ad0ffd53b634f949e8b6701742d9528183624a02a01c6e7280507ae03e81ea90b7168442d94ecb03f011c942581d8d3e1f42c0dc6eb09ea50563509414a1f31a7c87c581989e220cac0bc1dd0ec1605635c870105225612c09c6c10c821c0ac08c18709ad) (ReplayFast.packedGroup 6 0x63ac0d589bb2b7a22da0d5c1ab137a56f44c141ab84ce06ac46f88c91176175c374869d016a02a42e882a9117e0a6441d883911ca1e343c5824504c647c410d88cd136e2552466c3830b292326267990b138d22ee46f85d71176250245fc9972b7a268a45dd5bd175d22de46f8a250bae28620d5d92131d6099c047c4cf0356055405a80b30152022404288cd05520cec0c2891711ca226c0478baf126222bc1ec8321030e431a44dc8bb1269023e0448087048a023c4de896707b20c848ac426784ce22cc47f43239f4a0c7c1929299125d099e05480b50546280419194b511be022404289af113623244998267117e22dc7d4894711a924ce0448085127224cc7d4894f128f139c19290069193266c4cc89971f5226b4352932484cf0c8c44d89af140252d446f869d016a02cc04480850ba21f4441c88630fa623241338fa90682139c281895d0122251c4ca884f255e0c9430794972c1219b24a3c083010e3f3c7e58345128d25764b998df1385251e04180871f6e4c243384267940226c4048826692770c249f748c9b1d625fa133c979064652d44d788df0d3a20e43c5883b0f1a06ac0418087131a27c48f8826712ba086c4a3489b915a232410d8323135e52d446f869d10761e340d58083010e236449d899f113625ec12291f112be251e184911692770c8c4d788df0ba224ec0f188ec927752d44d048c9864626bca5a88df0d3a1f4440085d1119224d4457893b03c658642a348c994020c8c4d794b511be1a7441c878b0ba2251c45688c91343586434e9450931b63ac51049479366226c4bd88c101225e62464c1e3132e2324b0d4323940223fc0d5815511be1a7405a80b301522684c7582a9119a0cec0c28947122e239447688d9011f0914044808300f2021c0428299011e523c8a6408f848a453c85c905b1f9645341ea81b901f2023c19183210b65251e4e989bd135226344b38a25128e13ec4e6c2b106423e32466c0a9016a0aa4c7581ab0106021c18489b7137a23347b7894701223f324dbc1ab0612021c476891711b20a6447282452295245ec758916934326844db84fb28061bac46f869d296e1f444008a09139a13ec044808509ce13a428184730a7e522c223836d1419282646f869d011202147d48a3709ce1a94192970294030224041808513fa23fc274847309ce140cc8589a124f649cc4e6c9cd11bd27ee354932493e713dcb7d49898dd61b9c4c449ef8dce51424e6ca010bb227ea3c7c4470a8d06ae0d589cd0f1e237c2e88a15323228244f985d7272227ba50ac9cd11ca15dcbf08a1483572394bf081ab139a15dc50a4f87848a3dc614c92e4942b22b446c9005121506ae0d588ac941327343c7821b241906ae08886e9139a237c34e8021002613cc0c3812710a61d8c0d5992111b2024447849cd8f1e40224e4c477022a126a4d2c8cd1ede3e224d0c8df13a617644e64983b12e237a4bfc8df0112021c9af8fab0c12285430786a513061bda3c7c78f115a5f84c8c8083010a21ba4b8d1f724d247c2464c971119263ac4d28245126923264b88087134223647d58245134922ee45c89a51336265c7b589708f1f27244fe878f144223644bf88bf116e230c45d88c9048a0f64abe497fa96a237c34e8839103a23644788f7113da25fc7b58a089ee323fc48b8ffb11c93dae12288969343237c4d085d5134528860438fab1f49260e46f89830baa25fc19289a09307260c19289a28f1f1e3c4e8c5d12851225e0448083010e02140488fd11f4e0f640c389888f1f63acbf080210026049c3c788bf127227c47c4478fafc227f40098021024e02a404480870f1e21dc45b88bb119222bc1ec8245204243740ae92c11ee11e3ebf08083010a3e243c78897144227444dd89891286045404881871f0d28867b583d9175d27fe22f990c93fb0224041845f083121be437900c939327244f4c9e9011222fc4d784f1264222ea4e4c8b3135f27f427e84ff09f226bc86189c893fb22f427d84f51176430c46049e989f213cc7d690c313d1242e48b98eb1215226e46f808713fe63ac7d589fb0baa27f244bc8df010e224c44583d9113e63ac44b478f8112020c042878f201642b40d08fae912f225c7d585d51135285646f8a210baa2852805c089010602143c7900aa8530e1ca145923875e0f12c90c38d2fdd26de46f89bd0bb226dac8fc38726f5647637486eb12f1646ec8d89b309da26c2c8dc4f109ee27a27d2cfa511bd5f8605980a903e552de46f89a10bb226a2a01c8df12fe17644c649c7afc2271c27889ae946f237c51b85d914294836c7588df0d3a23fc48b891f11ca236412294b72b7a23c41ec920d09e2194ca0150099216402446f5919916600840098126b22f229450188b313aa02cc0548021002626ac0fc81e7024e405c08a88d0b20f641c4c8591582464fe2c89c36926f5644609193f0b21f191c38056f387b25bcc26a590d8112020c1c18416b20b59941d88668a4f713d4044808308325fbc222836924f5606e13b85b2b00f0db4c0d501d84be097480e57938c5658727f9c69f1fe556b612295acab470c94a44496f8d261a5c2e2478784c60914bc9878691f71e348f848df924e4a8c47288fb115a237c47680b501660c8419d95a3300e0b444b75807816602a4c0355a3816a02cc19d88ed11be0c8405482a33212))) (q (ReplayFast.packedGroup 6 0x51ca305053a51a218c3cf87f32e320c62045c08b12f6414c130905aa663005c0138126a64b0a349ac531d815e4e0a981c0df013d4b0e37587d0a57717a49da5291a6621c1293dc4cb24e60f1a0b3c1d328a5052ec398167260642840a5527388620fc2934c1c9288e07da908c0a9016607da906c2452d4d45662e8858f2065453e419914d8d0615f28a5c5f70f460c5a88ec2b72fa65c8288bd3dd251d43a6247848d243943763128cff8d861c0a391d76d19fd0d2e19091f10e460d2a86cd6791de91916015825104ae0a2c32250c787d24d7a85dc027002a08a2856c6eb2d49415629681d7253140862238658a01b1894381500b864207749e45009b14e3eac26586028c5318a49a846e18bd6505c370500586da15f27eac695044e0e4c2c9438f871e12aa7e8c68324213f3e15b8309023e0b527e6c2b706124f9a32dc65b18853f2e0ee933696f319fc33d84fd27ad196e3548b790cb647b46194fc78dae057c3a888489f6f3b0c11b8fad856e0c249f398dd06813e9e028804702f93b1627f88329d870adc18492908cb7196c5bc4dfb85c608d4bc489ba998f0eaca794c83af164dca5bcc6a5189d196e7d38c8316f218ac7628fad1d86183c33e8dfb0cb6209c40c85f71b2a09146634dfb998e0a646fd4faf883a10641ab83f89f5b190431f8fad0a324dbc1d584c5313e23fc9b94fad8d5230ca74cc1f10aa1349e27e8fac99970a641a34b799f4e1a9c7608b791da925169b783390a3225125bcc6a70d523a646cc936f063e398c73686810d3a2de2641cfa70d521a9c340869d19063b143158ec11d323b54731936f1cda0c7c6cc8b7996f23e346654c838d521a9c3558c8318861a8c2e885d91f6e3ebc28f87050672074c69383ab09893edea7a89ea9f5f18fc320808f0ba21aa47d7851918653ebe90280c51866154407296b49f5b04549eb4c83811e34e47608e990a324dbc1488c829f4f18d43538c4696f313f45bc4ec585e63b127d2cce119aa111c6574f978112019c14796169f17022421d946e8eeb1dd47ed8fc704b63f5275dc45d08393ade2828eba9d633adc7588ebb298a3af23a6cec52df23b82068c0d10e993e26348869906013dbebbd86069e2f02fc11d4f159e2a3c5cada48298ba6155c32c88290af9101e27883d9080e42ca715c95531b603126dec0670e5126b613a89ac9b37624c87d4d9388fe62c26b3c09109fe584a6acc38709521a54a024d038c1e613267bd3b530f133c6122977099df11d41b684fb093131f60eb8534952b0fa43054a7f83ba0a6487490f30be64362071c09b015e038c9288252931b63d427e84f91cf524ceb5896ad1cf51f3620a830508351e1e34b868f05fd1d6e308855f0f0d1cbe148947287b7410c0cd8f9c812b24cc4c6832b066629fa002c423019e0ffc26981890eb64b0c3e6872f07b6001404a47758eea454c12f91228eeb098412e911c882310449cc4729840e26ea110c1ff006a01bc11087750e5126ce108823a86a70d4cc8147db84de10842ce89b30fb61f0c3bd934a850b10f414289c29513108498e4a7d8aca164a53cc6ff2e5d29de2fe84e507f1170e2dd85c30d350e7609d874b073928de2dc97dc944b1c043478604944306dc4f44a19884a09f439c4a158b6a08ea1d0c42b09620e82506c6073185282622083ae9403074c0a949ff81ce237a4f8c06705ea1a6c1ad810923ea12421cfc353073d041e083978c93d3108c95d49c380c6039c06249bd80fe09dc39c49bb86b651124dbc1bf0e2903560ea814c80df035403749b381b6195c22749b18876630a4d7c13f060126b603f95109353036c13d8002881f103cb4d477f82125de22d6c77f0461169e2d685a6934703149e69379086a19ba4b9c6e712e5268604d841c8df71bdc35286fa8ee31dc47c5499f9ace36f41908d529337353470b83211b69265e4cb8d05066635924cbc32b064a33c218dcd6706560c6a4cac99518fa32241998ca4932b31ec6438321192912f625c84bd042126364998a89152924ce4998a7c930733dc6ac497f9a060ccc6b1497b92f6097c12d8f9a92f73e5c12e905492f31b2c26349738dd21bac6cd4785819e0ffc20f87850125259e22096150b8200ac1d7495faa8e3bda4aec07f3035255628e93788fb301541ca43dd87fa25542f987d90e760f724aac3fd30cd1e163c2844c929f13e4a9449478c4657f249cc1ef0aa124d60f7854c926729dc53c4913922e244a498c325065633ba497c4f509f22b5248bc91703ce077c568491797fe077456d491394c629640f18a3a91bf0a0415148d59a4a362c1908dea9193364c69a83211bf122febe386290cd5134635f96fe86370c9467942a9859a4ed2133c4fd09fe38aa047c8e5011e0c6c45f82670dd213444d1966506d20aa446484772915134646c85d111be023c18d88bf04ce15dc05a80b30112021c042890b1226091445b892f06820c948ac90bb09a2134c42748c99346608c4cc48bf91be0c6c2bb890b04ce023c4ff88f107b2157c15480b50dd21a7405485d11076205c2fa860f054619aa45dc1e3251d22de2b1862b0d8264142e2478b88fe597a191c3b10b190c6e4768267011e237c15486e90d3a021c7d28fab10761e3447298ff06460c6c0c388ac8553133c4f442638d3a487a0d5c7b725e9023e804826731d606ac1fd808e8357) (q (ReplayFast.packedGroup 6 0x2d3c27c8e4cb2a7019c016823b0472123c97b583b887a5dec759848f146d592621e983a8c070a1c95c86c90c06494aab8c0872ae12bfe57f9649165159b6b368ee8b2a317b4a845201a3ee4804ae4594f95ca175456f58c180c60114c60594d80920e52ca5c487098d652634884e4ac1b583427e84fb16a1651e0e481f6822f0fb408b59458902123c093501da03a3e4208bc51109cd033601c80cd04ba03dc0cf8116affb1c0cbfe870480b701fc13687388063016c018594388c619c420c80e12a6d580e27d836d2c064012af7d5ef2b1d650634986970b8d54de20c9537082951ce23c818728e564fe22297fab27b11a49fb897b0a9564ee36285130e094fb6c58869527d964e61e1841cb26f077c3b05935830e1e72c99c18731b548fe34f92c282d705ac0fa48218d3e48fa18cc79f0fe60c643458820aed3140cbb487051c454f5e23b86eb27ad1e76190879d31b564c6311962cb25f0e0c9b0592d8bc655ba943d287251d414e1929052b2534a7c016857329a960262ef939093f30c9497849938a96154c281992892b31b0c28c870530122562469c99312da275c46989f932570c8426b592983b208b2c93c32127914bc61a492f125d548ce26292330645649634b8695028e043ac8cc0e92581643658984f31ac164162a6816b038e63fa31cc63927290c8e1db832289af13f40c3847709ae6212829c18709e6414ac81cf89051a557257fcaff2c93592459f8333160163fec4f81f30a995f6e0ec97daac1713e4b0558f786424a0ac7ac4f92585637e27b84ff171163760f194bab1b70c84c425649864a0c845884ead8d7a121c7ad850f1d5949760f1979ea03340647b39050a21b497487586532219497632b865121e5042e085925d031d377e6018c0b2c923012599cddf09fa13d459956c98d2e0afcb64589383c65ccaaa9c59314fa61629ffc4630ce14b5e36584870a424b5caa9870531260cdc19c84e3087a13741b294e90bfa063c9ff80270b6e15d4c7d8646b1b3143cb1858d7890e1484aa986c31d5963162e18302b1871c140e79290b16f53a427158a1af1607dac4dc3b12701625e192885eb127121c29095530d861c14af5899b839e042a4cbc99713354f960c193e4b03f189496b553faa7e4e2c2a84ee3b14e28243024d358d561a9469a4121acf23b8a08dc11b024200b280ac0ed2029272627789c8af53079cbd4414b81fa052ab1fc6af2c7d22de2ed88b6af27176cbc943e587ca63da859c4f121654dc60e59370aadf55bc94c5149884e452274cc46b1d31059e17b8166afff011c98b428581120a12a52c6ff294932862b58ca08f2705943c943ad8d8e0eb2aa7c6cf2a9d14a63618528af1f11fcc4d546b804a51aab6fc2b72dbd581e3729606ae531a9cbff571180c6607aae9c6a12ba51fee35087fa8ceb1ba433a567f857e5e3a299c4430a6557b637395eca76f1a749db440989f21022acac6e72e5155be8e99710aa9f1a94aa7542b870e50aa15ec2bd2cfd026604c9594a50b181430584412add027606f809c80a301449425889847a08ec16b826b0b655576348955cb0f31174c3bc3830829619e146823ea557155c2ea92aab0371a7c51757e18dd65682beec4f706da62dabd4d79f25e24f524a7c1e3129d1e3e27b878e8d0f155c67785d30d0e4012bccc3212cbd5e2628496ac9f8f04bc7e357518aee17bab90c78d31095c6611d94830ad2163ab81c5e931ad5ac609796b0a5db4bb48fe56ff8a4a4de2b7dc60f2a9556ae35d95ab29e64e44147956aa5574aac80856cb879e0d541e656b186660ac4c21529d8c1e4a72b56c1e3045958662b194f30b8a0a3cb0c569b846a0862b2fc2b12149591e35093d6a69f62249a784a6ac6b0ddc252561b89e6061cb655061a0c21b42b0cc4430c91585e30b8836ac2b13ecb234d278d42349ab09c3ab0d8e11fc2615609822a5232ac4c69d2b1152f63db973ca79f509420793cea02b10dc39747fda02a1292310c7fd0c414aae343857c9e1b1434a984f0789fa045438f943a8e8b17a433843a383ba47f4978979e845b6284abc413989f660a209bc36d08ea0454a5e40c98902595c99f406d8aa60efc0bc405b80b63c0c30e8f0880b7184c30b8f0080633c1c78786111e19002e064803100da1c943a287bf00f6016c0e0842b026e12c4955800b027208b41d1421f83fe098401d821ea7131b1c264520ba712139a134c09109fe482c13455fd8c6a4e52adac6c505fe6314181559b87065012abec3e93176123c093805300965332aa3c60b0c0a54a6145864a9f33185c414497bb1b219c2045c08b12f63e62a88c0b1015e28dc32550158a9640542a654c7899203f4ba854c5aaaa0ecca1249b386020c0c14689b2a96f04bc8425497851a09029dcc18703ba0c8494793b9310950863489420a91f566c404547387b21fdc2fa546f830e6212a30c5572009514e15b97a8a5ab3c8c96a5447863e3f32a22c6eb1925500e2909634906b1bac1588834a7cf140c74653dd8a42121c9ef52d18dca4b42226c42108992a5654a869530ed058602e805b02c114ee192985b27aa217c425853b0f6e5e7a9ccd61f0cd14e0e0ea8534a6a31a5c15f82bd2d911a362ab86b30d194d2e24083e9317612aa071c565152a29f4a668209009a038a99bc5b130dd4a36360851d0c7e1c0282dc979298e) (ReplayFast.packedGroup 6 0x5ec91b854b328d06eeaa5931680b75ffc1da813b040e0f0403191f9271208e4147826b018602fc95392a5050e165c01c808f008e16241c194bf0e96171436081bb036607a4328805b262a027413b916f06a741e402e919084ef01fc040916080bb06fc02e80db25fe3f841ff919a83d306cc8df909f22d247448ed918b037e017403f839f01b61c520d9c421084a107c8e4405b80b6444c884910521da441c827842501020e7c06d8061136d016e0f4842500b64244842908d01020e7c030990080b7109406c805d0366016c8bf91c522ba51f42f9862080b706cc02e80d904ee45d48da915b06a6016a13bc05d04ee1f248b042778366017406c807f137a2884c5287c30fba0e7c22791d70a7214d20f4c0d9237e427c8b491d123b606d402e807f08421c541cf41bb82760464082c3c1020a5f9209dc3c10072023c1da83bf040e011c0318077289a5ca409d8287254a08e4ab2828f0cda4c5c55a8589309a17143608bc7180e3014605977d0c2646fa09dc229027a52fa063c1050072023c1df8047266a4c8c54692c1265e0b5c063813b034242540dd81b9221621340ab8fb10e921dac0f491b7068a46120dec6c927124e046fd8f8883770efc962919e8343011c54686c900c60bd4394810925ee4c5a09dc3bf2069041608297ff02760efc0d08309233d06be63a8bc1053230220d0c07511be081c0318039011e5ffca5f810d0706010c02383790b120efc14392a72aca5e5436081a1262a467a0d0d0df1f7e43ac881825d132904160828039011e0ed41df8207008e018c0ec97ff0b120de41c18387297e043409d8075207e237c1438239254e5594ad5828f2f2a4e243368607236e1b048c28dc1068a47843298d8f1c4237544fd8de68277081c0318039011e52fc08683790b12011c54692c1015e5de4a3d41058072023c103804700c6041201cc3bf027600e40d09096820b04147fc41a1877e5ca48d04039808e4c5c0d0828f2ad6081cbbd85b90b2e16fc4ff874f076a0b4c09d86010842011c0318379070606bc04396c9297e547cca982a113e24004849906f20920e7c06d87c10e5600e40218fa0807300e40cf9454835f0e1c1bc820703425dec2cb89ff0e9e0ed4169813b0c0210840d78085010606ec800909320de418c8248fa1073e036c01c825d033e548c3e041bb808e02a49608021051e55ac103977b0b2e01dca26972902820bd451b8491099e455c0de90f1230645e406c8277037506f606d826d233a06ee0418079010a1084030839f0f821f0c39d873922920ffc7f581bb1f6906be1bc81a1051e55ac103977b0b7227fc3a783b50276180402380632d9252fc3bf94bf06f25dec2dc8597051e1084030909320de418ca8f9953054202041cf80db04da41243e18739035e06f40dd84430a6e1bfc84441a18276011c103806303421da411d80b5015e4b0411494bf027a42720d0c9ff0e9e0ed4169813b0c02081c0238063050e08e405a80af12ba5ffc0d0809b297e41f48b88fe32056455c8ce946900ee041432a90b104ba1e124aed5650b2e081c11c826b254e108403093152e52414484990890f930204c80839e8e9f081c02386030e9e0a1c11c80c3262e1d2e1ab874a8e9f0d5c10380470ed24ae411d80c304521d2e1c1984d07e5180e1ab804700c6081c7e98089051e55ac94f983b07064c5a300d08f2e524662208c4250caa113a09dc13b22224c548d243a1837e2572150c379010a52fc086977882770b4c1da804700c6428c15082d702764ae43b485b9207221343a787c9239e165c043860307420d5c30097791362478a09dc3b521460a8416b81d902520b4c1038047082251ec2cb876902764c8c0aa822902f60de41c192c52a9218b4be283f3207203640d980f50e9504ee208947b077e0ed485182a10ed216e4364859705ae076409482d3008e081c03197ff07060adc81f92c1015226ec079983b0c1628643a294a502761d3c3e48603239d04ee0d9884d206204ea50cc0d9036640e40ab874b909a1d2c50c503f861205ea50cc60322be46c48e3841f12b9180e210903e88230ed485182a105ae03640d981d902520b4c0238063015e0a34960903902aa180c07a91d9239e459c8de842712b90a8606c81b300ba081c14392a504724a9cab280af04d60a3c2cb9189239e459c8de91e7084201fc1a2865514320a843e1825d207e10447fa50a3877e477a301c2071fa60afc114817b0b120e0c176860330761a6cc26848f2d0940fe1cf91d89ff352fc98b4769affe552c1da94ac8343068496291a883435bcc8e08047207e46a498a9729222a428c0da81570ed20b5c184884d26464b049978749231a031c7fc876b068a06840f44769836a5ffc14392a52aca45ac8c695bd068a010c7fc81a1007209743b4572982da0bac54656f385a246a2b2dc5eb325d4b3ec8284c6a157154c0e5854a8c73159431c9546a09b128c91a504589e2157c30896f2a0834fdc2349748a02b1c142a690150a953d2e37484f131c13cc635f86de9e5f13ecb9447818d4e1844afc8d21259e418442387810e3a036c32c4d218d4e3482789c0c107e1371e27b965a88df11bc33742219e963cc478982211e5d092e37286eb1b8d08161028275049506e682081b9036606fc8555041a08206c40dd904ca083411482058dfa4264ac417f4e4db1be))))) (q (q (q (ReplayFast.packedGroup 6 0x19c16d9132826313f4a1d40038262000a14bc56b0b9d000e915892b11b623a437185e50bda02ec05c8343123602f432580ab05560cac034806700c645b48ca918f1eee44c414b829b00051c4e05e80bb00d2019c35d91e88cab0194033955d00d2500428c95048c431b14a7b460388d219ba300c06900ce519a2f9c5e323a5173630886588b7f13cc96144d180d2019c2b586352b8912d68ea869527bd113e033806506220adcc6a44498962427a02dc05b2109110e091940e885b01a403395192bce174494e44298aae174c2be441189020e0425543dd8d3e56ca1edc6a90d56256a1d0c6970d261a642e58cdb12dd0e76031806502f90d8e302860b0516623a1a9c569040e163a19ac33921410bb6a6882a1a83e5d1a117cb7516d214345c641b9810a56320dac58d0451066e26d843b2f5900161698004826b061c9494039a1e23f6c0cd90c0800b06d4ab28047040e08ec05792c12f4600e409480050d8a01da07ac6cb09924e0434c8060800b00140da9565008e081c11d80af2faa4b02002c207036a5594023823b015e4b0411497a3007204a400281b9040e06d4bbd92b92aca011c11d80af258208a4c26857702aa0b5cbd1822f007200142e883c3077617ac2f482a10a0603d409a930c81eb5decbd192b923c2462c8df903b22d2474421080db037e03d403f9888826b5e8c95c80312a9e1b4441f91ff05da0cd421681bf026a40d48c2916501ea01fcc44829b1bbd04d621692b90caa4544813917d00fe03d401f8351311204d422487470f760dd219ad1b705f719548ba42eda39619548bf42a185420bb498682fb0caa40d48e591b723ba03d40df84b107390bee15082ed0caa472c8db91dd0de612c475842eda2fe45d48c386f309623102150d1e1231646fc81d916923ca036c07a8423074109de1ec926c84d71a7c3508e8283db1aa469a41e985322b2a0dec4fb06da1032030d6cf2fd1016e8dd84b1235d00e6002804700b601840de8039040e011c0319565047604f411480b527a216320dec06100b606d4ab282072f460014023822903730c240dc41bb8c2231ca0dcd7df0b1906d6002804700710686364807682775e8c04ed77b19e9018604e956502760bb4030907882e7064c087413b80c2081c04e97a32aca016c03bc2b70ef901860308207013a08ec06180bf016a5decbd192b92aca08bc02d85d1000a011c031807702ca5ca417d82f5027a050411493d1005a17acc2685e9020a53ac1ff8709156a04ecaa786d1107e47fc3f581a102e611d40d9c4791bb906866fc8df51be237b430b98ac82e712d4b4b9774827714e438480312ed24792030c207013a08ec06180bf016a5decbd19565045e016c1e1804700c608a42c3806100ee5ca417d82f5028204141ff8551156a2ffa030c05b013a5594030813b03b240fa09dd079262a413a030c207013a08ec135956505ae5decbd192b9045e016c1dd83c302aa00140b7816502e604ec83a904b00c206cc0d0909920d6417c841842d01ae01fc0da8712836741cc1a29066834303642108061034241a4845907f20ba421c32a841106a201fc3eb83dd0e6a42042e681b8834303640da81ed0eda1d9c3b787a90e6a1f7419a807f1222113c30b90648277140c2a89095209e427c8468ab5210a41b406c81b500c2267432a89e8813b011c04e41058d3603ce247848d0059033e6aa8e210642370a063c3632fa502762ef931680b7011c96080af28f6001401cd4ad262d00160238063078200e4047805b151a4b04057947b0d920adc3948105013a016c5468047258202bca3d86c9078200e40478063040e0adc1da872901e60d6c9979335018e0684067931706021624aa582a132a6547c3018a792096410c83b8f9d20f60f6c0d88004819f0f0401c808f008e016c96080af28f60684063809d151a1b2403182b7076a1ca405880ad265e4cd41df92c5037a04ec06781bb146e123c2a9852e82770f043a740cfa58a03cc0dd8a37021a06e443790471f3e4244002909a813b016c02392c1015e51ec06783c1008e016c96080af28f60ed401c8063011e2a3415b86c90276031c094872901e60b5c99a85c50d36547c301810d091e5ffc04e8301008e4b0453c932f0b2e4c8c1da886f036645fc8c08429230d06ce1df855115b60efc32b93230e8a2dbc5be8505234502761e0803900b62a3402392c1015e018c04782b728f61b241da8729013a04ec2e2951f0d36043424783bf2646011c96080af28f64b1499a9175265e254c10381b304a644148648fe7205a456c0ab80cc836718d4b9785510a7a2b6a09dca8d008e4b04057947b0d92023c0318729020b0404067c563262d027602d8a8d008e4b0418f80af28f61b2415b812900bb0b34180405b878200e404783b5077e011c103806302aa04ec02d822f2aca4ae411d97a32ef619b416b84d1018609ac819874b06f20e0ca5f929f01e607a498a816f060204140d9809d00ba194432b8fdd22aa41c48bd80cf074101760d980f302aa09dc83c8353037e01742d980cf1fb10d4e0d9835322e907a61038063078200e4047805b2aca13441df977b045e19b481994bf027607a21ffc7030a6d07a608c903e80b704ec03a83c10072023c1da83bf040e011c031805b0d9206ecbff8379297e4a7c0f4439f96822d445a18fb32ba507a618481190602) (q (ReplayFast.packedGroup 6 0x549238ac06900c60f2c1b483cd13965d5c22e87148c431a9c310884124e9188631087e10e6a01a403183cb0bd2242239ac621001221ec48485e9070e1cd44794739a1ae441c2ce91108e6b0da438a871f80d2018cba24715801202e4055806500c6240c0fc97b12d5d1886afc8849100a188438f87148e530c84be891f08e3f1c7c034806312360f1c222846908be240c8a388ef09ee151a38fc369223d1c56004887a8c4357e4420880b0aae17542be83690c9e15dc367859700d2018c2f783ca873b01a403185e92e8908ae353822a8013000418480088457184483041998dd26062053c06900ce08aa00eca1b28ca2812008c8e912365b8c46b400b86d25092004c00b002223cc03280630011002e00588db000223a405e80bb017202ac0348067003e00740ec817103ee0664a07942f094e4fe425683f108e61a4434a80a70c42172c2e883bd0a960944281860b130a0e7446789f5141e263c34f961a814f00040b8819911b6002c0ec942f27f212b41b480a70d3a626435586d11082212c421880b0f6e1c5438f911f14151c7e4749525223e24f238ac8c51372281427f914e83330044479400b802223cc00588db017a02ec05c80ab00ca018c00f801d024606649f8940f1ab250bc0bc833b04a217442f183f103b207dc23484a70a961a4434a83ff0c16183c38a88cf13ea278c4df8a0f143a263c513855728e51c561ce88e88c431794a8487128be70cac00641fb8ba21764a7a89d88023029c46d91f710961edc0fd80112a0e23a40338065225a54b483641fb814e004446d800111d2019403188a909fa07ec48185f303b20d140bc811105a21884a49943a8c43188447c806900ca13149c08503085a542c32ad0b5313117ce46d85f3014d18860348065125623e428c84c48be723a4470959285b7019c03290d705b6413a0fdc8e900ce019429c81e303f6435c38a904e8af34b541a7442b8bc6243a0ccc0b9015601a403280630855004600888db0332029a215cf4f02f106660cc845f11dd0666474806900ca018c1e685d1033205e40ec839d91c24f220ccc2cf0001029e00589228023124c1fd801103f6240c35088db0002019403180a702f20444168830f033210ac1ce8a1c8857178caff9756833301a403188cf118a06642f19726873b23a48fb884b0f6e2124402884103c663e4bfc94bb2b26140c18f839d0be61e0c50b439d80d2019c5158a1f0457188cb00401188d20042053c0a711b5070618f8782814f000418786b507f6124c034806500c60044234890303f605e408880a707960da44918199a9265aba053c469120617442f489232fba2422008c06900c60f342f4801080371c7c27e901080170c3c0004009824605e2001c57929150006001806900c61ca400080091146223434e800b0036223c35480a7078e0f2ca12845d0ba2224444486d10dd213c497740a780061ca400488a30002223400d888f0d520da41c38895223e226405385f309a2228444e85d928c5029e3948009114e1cd4a82888280374dec115991f06d260dc44c400b8e520004004888d11d201a40328903001611fc436945727025e6c453850311065ab443a400b80061ca400488a31206223c8fe8849100a1aa4474887503c6029cbfc4009873a0024091800111d218844ab950f23220c844ba4009800200244eb87352a0a255a004c12307390006394800311d201a403280630002228c004800b073a05fc08881d9119e13f400d847708ea27d44f1850f0989006e00d83488263155c853401b80d2018c3d787b30fc21c7424f8369078e0f2c22284690ba228c48f989488017000c0008729114607ec39d400980ce019418f82fd12d20c844c740018e5223a403380650002002c004831f05fa53ec4414009920602e4033806500c6006c098888f23fa4f2c420884b0f3e1f843db887509fa22140c78347287606647b098db216e00248214131a8ae1464281885f114d002e000890311d2124c033806500c60e740bf811103b2070400591fd279641e4899884105b61f8409888b08017018c032817f11d201a4005842b098a1954c1f442b91d210ac4ad8655864225da215c503063e07649b7850f11a608b44a8400b83b21ca4474806900ce0194031950f20e6463c8988f770856174420983cd1fbe4c24005919288570d243d888430da24bc49e483db307e14644b641c180c60194000890302fe0764474806900ce0bf432a94f7304a0c7c9e589e713b657bc97889df0ba25d12000c729000207040ec873b00ca019c17e831f305e5574bcd94f7111e1b149d388a6838314e405c80ab038207e487d41c1800214e40e094f70d46029cb3540018a721d1400081c107b6029c39c429b86420d22053c72911d201a4033806500c607ec82590f721aa3d8c05392fc838313d40348065098a0e74281811124bd00063a2829b0a7223a439480b9015601a4033806500c621ac0fc8883209643dc86a8f630d5647dc16d966b109610ac0e087b700020d323a2c8e90e5207640f188750e770194031817e853713d439480bb0172019403191fd08ea21043f0849b02221cec0ec8177110641e419d829a8e7713d48fe88410fc240441b48849100a01a403198330a8d1ce61ed966a8e6b23a405d80b905ae0cac1a191908e53055405c80ab03e601940318d9a8e2b0b6cac9429ba322) (ReplayFast.packedGroup 6 0xdb495542ab8c4a144c11582ab0f061a443629849288261d23a3c2e930d9140615898db06423eec940834901f206740c487530a011d16a45867f2d491ce627d836d28162004413956d2dc2408239ac4fb06da5f7433e867f283a15f2398d6152b0d1c9610d871f82224fba38ac4f50da51c4ebe5866a8c430824c2446018d261a5c15c900d24aa61222fed5370aba026a2fbc4632c62154c1ef80df265254dc2aec0192479156e2b597f089ab061c4e487a131091346190960a8993061cb90449d8ab257b47c692170c1e52a2227c6ab0da510b615894aa840308041448217073a6232100d35f0402612218ad84b084e19a213bc55907b211dc1b684f104ee33bc3fd87e5062a573a176c3d905d910ae347900c884f00043628cf526ae1c02210c0272de10f6ec5a84cb2bf90e7634897ad03364d9a1ccd01523d90dce31e82508653012c2554327814252e40268a7c8257078c09542db87d24ef427342ab8a261a5434784e30bfa08aa14bc0011f79097e00085131f524054115424983e25fea115c5130e0108062b8985683f7090c68141f98c6a53620f2c82f204104b6289854c82571bb42a3882f23e5041e29084c6817b1ba490c40bb838a07ca049c03b04be08040498731049102e611a973e815703f40a640a7820e0532037c35106e501a633d86852919019e23a964680cb0ff426a40638a0a586a02cc4771a4d00dea8e86da803f1844b62401d8bae08aa008c4cf07e1002634c84aa8003007c01b85d100020aac48d890f00b2007422280090bca113c18f801080b31794491401d80020aac01b80590ba20024034806700ca1b3c00e806311f2515c9c086c700de173c49586ff089d01be034806528ae4e04281842c80c723a4034806313b60f1ca2b83690a0601bc50f950b064a2602037d4570012226405c80ab00d2019403186c310da146426489cf03f211ccbd8849c80b3177c487401d8176029c36780370ba20024000806900c60f1c1b4801d089e245418f84d1106e24aa00ec0370ba21aa436888470e3a2104405801f05560024034806700ca018c44c8911140a00742be95bb0cb215742ad80db00b23dfc7b68f5d084204b4a78405980d2019402c803500de5124392812b0f7e211484640bb814e1b3c3078037003e0024000806900ce0c442f789150d920a5a053c0370d5217440348063078e0da4a318908806f01a403183cd017601a40328067006e007c05386c10b964e042aa84d129ea17243078063088a02f416d81e5064e27744ec81fb079619641b4882710165342193c00900d2018c3548327113a22541e585d92cd10c9e222806900c647f442088470fc2206438e86590bb2281c38a83cb0bea0e049e789b507b227aa0f2c009017202ac4ef81e503e6611216dc0bd017601a40328067006e0aac00f80a70d82172c9c0855509a253d42e4860f0012018c16d832713be288c1e591fd081e210484d9141239a475c40c812f311617dc96987ca864f02f400f8037014e1b04034806500ce172c9c080bb23c607ec00f80370556029c36094f500d2019c2e580bb017a11142aa84d10b92183c03191e323fa176442088471f0245048e68a0710321c742fa86010cb90b6e45088950bb2478a0f2c00911d222840ee88ca817b111405d806900ca019c01b801f014e1b042e5938109a253d42e4860f2ac20024055806326e25294c6a82db017a0f2c1b481e4817b0f6c51180bd13b90b6e033806500d25584c6a85cb270253d40048327222244142ec82db12c10c9e03288a112c6277c097904e83cb00dc00f80a70d8202ec48d806900ca019c2e593812ac263541ed94f50b92183c05e89d903f6518a05ec8e90012019493a88470e3a196432e85d9068a2254a5b8960817701a40328067006e0aac00f80a70d82172c9c084d12a121724ab08009000223a40558063114621cc4f183cb079a103c05e80bb26e252947ab839931aa25a4168812f20ae4214848908d209e07fc1948327084e079442b40bbaa12002445180b901560194031909b01763e040fc9840817b542400488a311d202e405585030176611c48140bb801202e4c7f40a78012000438980bb00d2019c2e480bd26861b2418840378556243a00fc2ab001223a405c80ab00d20194031842b003e474ca848899143a0f3438f844508be240c0fc89b903ce13dcbd8854710064f4c42189cf23fa21b44ed401f855600dc495871f12060aac00480bd00d2019c031801f079a111422f839d014e17241f9866510f602e400480ab03f2240c15588e903ce01a403183991eca441c88490ed0c03109caaf439d91d2002444c8a1d1372079c9ea84f7249500de2f08037143d0aae15586212a1224ac1558621073a00de38f8036873b0e7448482ab0c42542405d8597017a192c30085d31235188631089228557188449185d1073a17b4484855711ae246c05d80ab0556002443d88e900d20194031950d0e6a3dd441887af088a202c1e383690af90e76310839d0bd6248a1cec62112460e7405e891b0b2e002405d80652a121b6c7c7864b0d7e24aca7c8617213d0e76310839d0e7200dca84892a8e7302e400480ab03f2240c474806900ce228c0f38738806f240cb7e80370a1223e239dd1c1227616748d94621801221ec31095070d4e246c2eb86d110961edc46b873591d2019403182991eea))) (q (ReplayFast.packedGroup 6 0x143458d495bb10614da4a4c341060d24ae9ff80e107bd19462e084c488b7116c9cf4533b1f206645ab44c3aeaa0d22259c08f0ba2118cb1888c527d1014602884aa85ef146c2918532852318b41d485c882671b3c099903282bf04545bc4133852219440af85170d96176404785d114d60eac17b8a1918ee312c3528ae30daa30b423f978f26f604cc1bb8147108a22820afc2910d9619442ec869d18ae301c57183ab03c612cc53581f502be30b423f8f2712c6130a0afc1e309f21a7408a93d32ff2140c5bc81150daa49d46258849090e1d440af84cc89670a441d586cb0ba205041d1c73d2b964e0424385c52aae3f32148c6cf206619442ec8c3d1292301c1488a6b17e247f442587b710821fcc3648ae303ba0e8c1a48c77063e097c382895b18950af698b89d6852319442ec8c07187a252434e808f15c60a4461682bd0246287c625982117e224ac2868c76852317645f884750bb22b8c27e8309056e023c2e886eb2c9a306c50f8c77064a0a4411b84b31896143482944b388ba5274855854b03e21444062429198ee11d436482ff060612cc094813f0522312a50fd28d12062572505c0ff032912ce23c86c91416143434b84b2800713f40014949929219442ec8c57143e30f2495d40f1256312a50fc6a90ca217645f886eb09f25a924a4c6510bb22b8a259c6a50d925f5c2e383970c1e12cc97492ae800711d400146518d9e40cc4a486510a2e1b2c04785d107560bdc63286a5143e4decbc7813306ee051c01688a313d5287e4a48651143231145328add0daa309a50ec14701e9286e28c88da85ef0eac9b785192b7e131417b97d69433143cb1c45178282023c2e8873d07561a54ae597d70a36145c11b80c50f5201d4b5a4a17823a00b2328cc610ca26262507c4751a4d194632886c912922b7461b86a904be311437484f32d4925764b687a912b914562a9854d0a2a1ea209ac4f30269194661b8add18ca19445328f07184e616c27984ff188a509c60a465198ca300456e8651188a14348298bea9417143423c82ff06060c7c094971a8ca325246008c65011e0af46138309141608dc11a865105ee57441a0976503ae05fc272807301e5194611b808f057a309c23a81a1027e1ea40948beb09ba0c94b8d91b70a06194474c84e71f2e46fa505c309056e11d463286c90ba20bfc181831f025204fc148d71b0a0613741a084e50522281e34a85c6857b1204a079425057a0ddc08d44b78d9211cc34a86992fae0c1c1cb8129096d281627e84ef16ed27feb978e9893eb15acc2c415f8252057a15fc2bf2fcd27ae11a97d693d318fc06246f589ea1424a1d87e10de92776284869d13b9279e27b84f51c51278e19296e493bf03cc44a49dd8fa21bd24edc6e5291125266288c6115ba2fac375894893b303f418149d7acfe5eaa4e7cca11397484cc6749c9b1e613f45c149bf8dce317a4a4c949180126f6ae496532e7926ee24488a086330cccbfa8507030e0c6443149b9a50626debed88548ffb11fc3fe93f0936b143cca547778ef61dda4d1c3ef0c0920b609782b10666268c8524637866647fc3c68637105926b6097984293471e5c931879f0c6f140c31b9884933b08b43ce85030c6f060caa042dd830e13cc31b41b786660ac4352920123ee5764420883f109650fc0db879f0f2a1edc217977105ba4bd406b89ac83570a640d5463790761e3441e44398c6e520421c9394931f42147be815b2209136612284d8930b14149304215842a095a4c0c1e312f7024478a49778d3e52524bac52f25212036122880c8fef061c23c87f689b30f6423c81872baa13624b7c4f90da525b628f893492d30f64a3f47f18fe213623fbc7f71ff5080680682010e011fd60c387f492c7140cc324961b1461c0a4aecaaf0189256e28184793021236e46d870092af1204a0798750a2657724a8c6c111461a6a4a4c4f903c61a749db958b0f6e195c1a7493d824624ea495c4792c350d2e14c834a924702bc914491b838e054248ac0b1018207ca487c51f0e092426282927892070cdcc0948f98d72236cb1548f38642079c93f965e91df4854958870891d3029c18348e181c2027a000c0012961237e0009570837300040dc40f5800203d2082c001020903ce00080f291b7000480a40618002018246bc00132510146000805091a70004bfe411b8002046a467c0013279232e0009284918b00044bd48b180024d42454c00121d1229e0008f8a91470004a9d48a180025c8a44ec00120b522660009794912b000488e4891800238aa314c0010c51223e00089ba911b0004bd2472f80021cba444c001134522160009778910700049e8487b8002603a43ac00125b921ce00093cc90db00047e9486b80025b7a42fc00128a5215e0009784909b0004904484580024a7a228c00108a120c6000953c905f0004b2c4803800252fa3f2c001299d1f7e000946a8faf0004a3847cb8002513a3e4c00127351f0600093a48f7f000491b47bb80024c4a3d9c0012439031600080c48f530004902402d800200b23d0c00123e91e160f195248733000435c851907311dfe2b896d48efb54948f981d9327d1dbe28993de8edb144cc3a975909cd1dae31283e9218e475410b868f0ed30a2480647678d8a097a3a9c7df05621c5a3a7c6250f061c04348868f0d8a1394a2098488e93) (q (ReplayFast.packedGroup 6 0x18bc64140f5856e03443648133011e174407a82f7024a047445183a30b66116c25b83ab08fe4e2423492228b67023c092811d11460adc2e8862b0fbe02e450b44b78ba20adc0478125023a228c36483a308b616ccb8a42f781ea0adc0688133011e0bdc25b9299099b0ce419b82f4896f1b242e884cd074612da266c08f0ba21a5425583b10712503c45197eb08b50bde07a82b701a21b2409985d105ee0e8c25b862b0cd112de9f8845b8a5a4fdc993862d08b50bde0688695094d03d615b80d10d9204cc04785d101ea133423684b7024a4b042db961307960bdc4b393110b770b3c18145b7811e049408e88a30ba20ddc1d889eb142d12de26680d1095a0adc364808f0ba20ec41c484b70d365f5c11a87a08b671b2415b808f024a0474451851789461a6a266c13329b603d42e897bb0ce104fe311866881eb1b2406882b7027e584c2668133011e174434d80f50f4208d418380a70e1e174433844cd81a2023c25bc56f14f10e8e240869a827f023c099813f0c5e0bd415b80d10d920e8c34d8483096e285c11a82cf317d12de0688133027e023c31782f50746536cb09860f099a08d425b44cd81a21b2415b8133027e023c31782f507461a6c3d0838909590e8e15b86c90d2a15bc2b685b9142e0c1c2548143071220ba1a0ca17095504fe04786c901a204fc11a85d1151a0bde04786c9027e08d41d383b1142e12b209fc08f0ba2171c2e486950ade15b450b83b1095103d61c483cf008a12b2068c133011e034407a813f05ee075c1a0862b066e0bd42db434185ee075c04783a30c5a0d021d1c2f703ae17441d18a2b05210e8ec01853485ef0c2415b86c9011e4a6403b82ff03aa08dc17b862d14550d0631782f78a6a14dc06281f10a2909f6184827d127504fe09980d101ea536c5a085d1027e0c7c17b980524ea21043f083a3068228ac30796e5188230c462d84f52aee4044088836912760eb600283c8874704cc06894db05ee16dc3178a3085ef04cc06880f5027e0c7ca6d8b4108d2117c23682f71456183cb7286230fd50bde18482b70d92023c2e88303057e074c98881f70b8e172445183b9023e060209fc309056e1b24047807705fe04fc11b82f506820bdc002816512750d064b38a2a85ef17441e642f588b211b406242f1b04e218a13ec00502ed06fe17f816d060d05261e683a70d920c1c2de813d092103d636485d10756050428b83a281a304cc2e88b430292140c07a86c902660b5c04785d105ee0d041d6869705ea0b8c1789079253214d405681cb03a2431403e80f901a2467cba782e321f60364178919105ea41e40df82d7074e259c42291a7084a09f42d98d9b02ae011481440d1a32241e40df92990ba203442e2860f0cca54c455a8c0a81a343ec83c83b907623de46cd80d1232d0eb607a834105ee08d40a486c90266023c2e883ad0b76251c31589670a5a57c408243ad81ea0d0417b82370292140c3648133011e174422f846d1a4e031494c905503a22d041d684cd0c1e188ca9887ea899b27d42e243ad872e170c23983ac86830adc17b8341099a0eac2e88235011e57c403044cd86820bdc09985d10b7219a21a0c2f7046e052407a86c90266023c2e8845f08da031419a85232012133217bc14901ea04cc04785d105ee0d0463e8d270c56256a1a0c2b70681349e63e81d7066e03121a0c6c925324e0c18342f78ba204cc04783ab0b925f5cab0862b0c5e0bdc062846d06825f64c6a43418756023c2e881472be2228a0a4c6c9026617440a484590c5a0ea414885bb0b8905260a481330d92023c2e88d27056e0d0411a85bb128e188c4b383cd078a57c4997810506b63ebcca64947826616de2e88668868304cca6d814901ea34d4317860f1a4e16dc25b831f2dca0d04387813329b6174436489471682174495987eb9cfa2dd225bc5d1056e2d04364869b24ea20fc3f584b718822fecb72832517c916de2e885b7079a57c496080e70ce134d62e881331a4e19a22ddc5bb0b720f34af892450cd9349e36481330ba2349c7d59213128d349e099845f0266536c6e08149168203d4681d60f2d49336e85d8490954f48d47ab8aa696eb3704b524149826617440a48b4388b218b433444cd9b821a74266884127aa49d46188a6f02be2b9a557d32f0791133671387d082932abc09986c9075613345a185b9046a08dc0a44b43875608dc04785d12bee1a54bb580c512b711b433444cd8d320bd426641498756023c2e884c5029201844ad80c4955f0eac2e895bf2fad256e23695f081eb04cc07a8aaf0c5618b45a18b7512ce256a5bacb43056e04cc557862f0c5a18ac07a86c92fb20c1c0ea814d021216f44ad4b43826603d455782b716852dbe246848f07e64e2c2734b6980321f7a5a1c62f0c5a11a404785d1313e15445a193190e5e259cc6a495b81ea11a42e884b3079a0f14af8994d26360d5c9608359015a256a5a1c469313e5d3a5a0c6a52eb92c669ea91fd18812abec018132875b0eb49ec8bfa875b4f64620989717c903d6234808f0ba20eac1e683c52be212ccca6931b00560eb424480f505ea2282546c5c514f31a542b68a17094d28c618482b70d920bfc18181d306811f0604785d10f820314985866c942f049450b4a2b8ba25882511c56f1445289e29a81d109d1288e34a856d1443046c25349639632) (ReplayFast.packedGroup 6 0x1ecc09e8309023201dcc5081769bab24542a7454781a237542e885472c3a4b1c2348741054619342b280e70e1e4ed4047885f0265375606885d10a8e4b1c23487410546039c933808f116252b436495ff0ac60e2c11281052d6a5cbc2a740518ba25f8c047858d0d2a1a3c0284d358dce1f4263ec5652a3d2906b52867f0d4e522c745454781a2023c2e8854712930e1cc1897e30d2a15a41a0454781a229046ea85d112924ed40478565044a4d8440188b103ea151c084869b05de2d0648990fa8a8f03442e88949276a29046ea808f0aca217c2a38d350a8e03442e88949276a089c5a080a1148237542b2808f10be07d42e893b52f3a0d74ba783cd015e4c8c923866d0c1e377cc3d8c7d2209377eb728c7d83ea244c98790e11f820974876454798fa03445208dd503ea17444a493b5011e159442f954f26c22d04b078445077e3d5c93a8849100a244c2a38a6298fb03442e88949276a29046ea81f50aca0894528808f10be0b4417e8c7d1a6904ce04785d12d960f3405881329a6b4ed4bce978b06ba5d3a63ec0d1148225242b285d1276a089452882fd1baa023c42f93611682583c2228459077e366cbce92550e96183c5378a632d32297a528d2b91edd25260688b4114822524aa7960f16e925262e880d114821b2c04788b118fa089c1128d03028e37545a0960f1b82244c6418445129203045284d03811e174469a4c7d9b8203445208c7d2a9e2d046814c7d81a22904693975b028e17442c7859531361a3c04788b11292030463e4dd5811e17441848d8f044e0894523858d100628ae09e81191455363e18485d10b1e3f3c5234d359006220c2c64c838d3a616ca288c82929334d4061823b129134d62e893049a4f023c2e885952eb6200a641d6632d4931f604785d10b2a163c9da838b11064c140a3989a969715a411d8786945705ec515892302f65d9417e4a51817e1c3cbbf4a47811e1744487813d1105290636485d101a22d0404788b10ac652b41c595ff044a041480483790f662d2c5a19823297228fe0fa85630d924bdc0808109021a3d5c4378a51147e29345208a47244229125a5c5d101a2158c31794ad06f257fc364808f06121ecc08c813d02f65d9403b462f8d9218bc11b85c696870ed400294f29683174455cc38326c2117c46695bd044e1074546c09b0f8e3ffa53cca4b03ba078c55c4a2b847600144918176921f1a5c487495b811e1744441888f0b19251ebbd9620921f1a3c3aa490d8f66159c42f475586061d5418048cb88ce1154062475586a65e8a39bc0b1018207da2fac6e713f516de92d810089871b1419c890e862b58bc18a9942808752e402183ce896f13ec5a543d5800a0f2a18ac60f29c5091e04785d10c4a0c520c5c0a101e103de93a884b0f6e212440288410ebe210c0f3869d09f24a542a392fd0692108c06d81c304e20a7c97f87370122599c3aa90ad033206b407b818a82670d7446540d181a204cc12383d517d6317437586a70966305456e84ff2d490f56099895b01a2183c12383d5098616cc31286cf0baa319c5338c030966305cca786e70d3a3f2cc7c831f10824dbc8fe84b6898711a42db86a5098516de35285d517da300cb9981d927ed0f56123895b0266023c1ea86310c6625721eac0d10266091c259895b0c1e16cc1ea86a508d2130e5f58c01064a1bdc43487b709850f5635286e50d9e1a742ea994f17da300c60b84ff2b45091e4ad860f01a204cc2fa8a2b0b661894362824714ca31442e88beb1802317437581e70d4e4bf414992b3182a13dcb524247945616cc327869d0baa5c3c488890d17da299c6018c670dd6079c54685b7182e52447f992831682527ca288247048a0f540e195828beb034453c85b3128e31444ad81330c4a183c068869d17d6317462f86eb0abe2d0c60a84f72eee20ec61b8817280617d41ec8c44968704cc5f58c010ba24acc149869d145e2b725a0c6eb293e5164ad0494792b604cc0688a790b66189430785d517da319c3758b410b6e305c4a38ff307b2500c6234b4181a204cc546c5d125660a4c4f34a7994f23144352895b0c1e2fac600989315b929e6352895b0c1e034436785d52e1e2fb46019893329d256e09985d12c3a256a515ca7914ca31445f597a91801256e09985d112b619a24f3c6cf0d3a1754b87994f17da28bc601495b81a204cc047844508be256c26685b3151a023c099895b099a256c18f80d10266117c22285b30dca1a945a08c51274e30dc3658141168628ac4f34b438a06141cca58c4496831b3c34e85d52e1e653cb058c02956b1b3c34e85d52e1e653cac58c0292b70344099845f088a33d42d9895b151b29e45328c51182a4f5427b8849100a151c0f38c0094f31754b878bed14ce5ea460149e793ce29e4734970e94f339a462849e78b6e279c628495b99ea3f34068813308be256c2d94a31805600641144a2bb15e0ec49bd49f58d9e1754ca781e31805256e372895a93d713fc71445b38b6631924adc947186e392cb9249478baa5c3c25b9777182d20be34e949e8fd759b475f47dfaa8210ec22d462d9c9616de2ea8dc7182d16ce2ea8c6c896f175461c445b890262ea17bc4f116ad0a4605696e881eb18b42e240d18d9204cc04785d101a20adc07a8123061224ec85d956f1446129c256888f1b7a02e414882ff2aba)))) (q (q (ReplayFast.packedGroup 6 0x243a4a2c0d1011e17446fc838b128a051c441858e928b023c0998a2112f203444a28d8f147e0c8c4ee831f12262c6690393b693bb023c0998a2112f2174406893b51bf20e2c1bc8845136b1b144b089b50e0525e6510813301a2023c2e883350dea0bd4338971912f2277409986f50ba2023c19a82f50ce214a406280e7079d290637586e71ad125e62e8808f0dea0cd417a866911621b14b088d270d2a051c18386ff12f1288609986c501a2023c2e885630756547ca7982351006217cb5949dd8b12217a4dac28f060d25169b78337128922761c1841c8fb719c43e3841c8deb0cdc3198cf48d9713e44ee465587920d74b7684170162026a2a3d38f2bea28621d6c6e50dce3c2a099c0d10ba250a409941398f422882099c3ad0266553c2a380d10ba22d2c365865526c20da41c186f50bae31b461c8139182d1bd663b8c3d0272306a32ad54f0caa1bd43ed85d718da311c7868c388fb731dc61e8f0d18951bd66ef86e70caa023c45492751082206437a85d730d62b7a37acc7718d254c4b118503310d1b2e06885d1276a377c3739275108262740a1cae30bae2b7a099c547075a04cc36587db056e034404785d10286290411282271a061bd4014848b18fa051c95c977b000a22746ef8655136a1d547c2923d05a2408a520c547075a2d2c09980d1011e17449da88cd0b1e16546ef86950ad20da41c586e7113a143c7d98a408fb70eb40688d8f044e08942a3813306120adc29c808f0ba2340c5238119027a05ec3aa817d054a07c40f797e5077e0ed400281930a960bf43df84df284619548f0918b228a1f6c8e843ad81a2158c36482b70266151c04785d12722089411381051a060eb458c8c311842308c286847927b254c41cb96fa9633151c06881330ba24e4411382251a060eb4ade86c9056e023c2b181050b1a0da471487e710922c62714d533186660ac60843ad98fa0eb26fdc38308ba61e49b08c838f8a0f121d6c6c90ba20eac1d6954b29e6115cb4746559bbe4c343098654969730a42eb8c2c9457303427f8ad48beb13ec56943a9980a2fdc5fc85f517f504ce06883a9070e37d4113808f044a04cc0a4c2d1000104ce2a3814901a20ea41c38df5044e023c11287a130ba050c09992c101d24cd499185d126c2190c48b9101221a4c321d4cdfb059a0ea237ac0d1044a0adc0478e2b0aca01821d4c0d11bf6089409980470a8e05241d492c1015e02c432586f504a2613237ac547029237ec0688133008e00141128f0507524b0407486f5070628fc64146f58162174471483c4875303446fd82250266011c0a48a2b1a0504ce0688133070e37d41138225011e00040688133070e0b4c6fa43239cd2301a17cd3fb023a24320e9c68f0d2e1a544d980fd029a02fc0e98b4a826737ec16681328287299c2eb8a6a826703446fd82270a8e052411283a91a06023c2b2885f064659fc5158133063e0be437a81112fca4954c7295d08267159411382251a0659fc2e893610706023c42f82fd039a050c099942328f265242984a2b844a28aa715c54701a238ac7a743a98a8e05246fd8323147e0ea237ad54f1cfa175c6368c5318521bd461c4e7d9cfa30b2641c1490a8e320a1d4c5470292377c37380d107520c7c7a7954f2d493d3e15b808f0d963ac41834f05856e023c36583031d63051c4864e7d98ae31dca1a8c3c948f17445234e698bae300a715c31f0751377e6ef8c6e948f291c2c643a987525b9498686131bbf175c63346558bae31b2191c14901a2023c2e883231bf6081c11d80c30caa1624401951f2d95195632a814901a24ae46fd82072ef6613411d80af0646151c51f8309044e2684641cdc11226377c6414655829237ec10397a30646034432a83230ba20f3a714c3af0052340a6fdc1490a8e28fc0688df906d217449da8dc11483616c5204df981a237d62e885949bbf616cb5286a72cc23c142238eec8cab023c1c58379108a174411d880301865b2c0a393fc86470c8c16681490a8e03442e888cd034208ec2b490b501a10c8e2a3814901a20c8c1c181a1047615a4103854702921952191c1490a8e03442e883230b1a159c4878ddf028e4b826efc0d10ace023c3d94a3f8b22175c324cc5309ea30a22c8cc5709ea30b21d4cc6d0bae31da191c8cd0b2215a411d81a1815e030c238414981a2608c364854701a217446f6838b0292068496083b5168602bc058954b276a19220d0c0d10a8e0c8c1d68149011e37b41c58379108a158c36485d1079a0ea40d085c713ae0aa436497f3312a029cc6a41a18d9203442b18ded0716023c1bc8845046a04142a38323075a05242e883cd12ce56f426593e1005a56f40218a3e829303446f685630d9217440a48b430b1d052604780d11bda0e2c1bc88450a8e0c8c36481a102922a9e18482bf0f6505262e886c929e6158c2e385bd07520eb404793b529ba6254a7781050291068636480d10ac637b41c58379011e08d4016813d02022a9c6ef81a1039209f21d6c5630d92023c2e883ab29e608d41d6880318fa5864ad243ad875a16426f6c0d10ac617442c64aa781a227c62b190b4864703442a395bd0ac61b2404785d127221634c11832316860e2c1bc954b29e6211421b8235046e19242388d03020a31f405680ed052254444f88ddf02022a9c08690cd221e40dc0198f809bbf) (q (ReplayFast.packedGroup 6 0x17446fc8c8330b527d602e85d513ea2f54aeb8c02913b03d42e88ab51b1e2dd444e8a8d1199363e07a845f16eb583c5ba4ab59b82017407a96a90b662ad46c796a4956b370407a805d088a117c55a960f1b912a360268a8c96eb0174b548b749cd3121ca1984e309ba57d42624e45ae1e3142720c38906ee215a715c6c7075611fca6393f09c2734646f6cdd9064235ea503c5c92bea281a6e4d85b2d4a1aac6a64d118d32631a503c4e30d22281a584cb0909f213fc6884d1d8b7a2d9427d8b528b7b13f427f8e328967372427e84fb1655109e2138d1d09f22c1207acded0ba212cc2de8dc708d24fdc07a862b25324d6c33640f5a7ee174407a8e128b7b023c2e8845f07024c8420e871907920e9c3e284812812049442b809b0b7a58da259cded0bea12cc6f64d8f8ba22ccc6fc805d084e363a6e3cdc7182613e45694b4989fa13ec5a44e2986564e9a6f9cdf3193137e68fb884b0f6e4804b12973c9be735746788de49bdb023c2e8956f1bda616c5734ded8ba237cc963985b1bd937ce1498dc10d3a37e47148df3243e302a6fcc05d1bf25e42714cded0d4a2dd2709c5d1258d03d607a926702464c726fcc05d178937ce80398049bdb01746058c5b03c62fd4aec8bdc9bbf078cbf04d1380ba2f22584cb0309ee2c22686c503045903d6a07846927ee152c85584a727e24c9c90186910d2a03d2515ca2b1a1a13fc5824a2b89fa13ec58145f5945613f42fa4cc78d8e331a4e4d8f3139239d2641c05d161613f427984ff1b1e34dca138d12896717442598c830eab1d544978c249b7b01745d44c8388be0e0499094271905010eaac80429b1f01745e54d6980ba2f5a406c2b1101924aeb17863327fe118c93382a32c665fec4954d4995be13fc60b4d358dd61b9c6db4d2d8d521aac6964051823a01424d7c091135d343e69a884084fb1a3c13e4cd78656516a660c4850f652df62798ece969f32745a784f116f9327627f84f31c89266e289899a99233be46a48cd71b6204cc70942f385e65d324cdc99b0e092c6627f84f31a1d2a5e64e8e11048a3592510cb7709e22d224f8cc9d1c2233c46b249dd89e639024d7c1151f2125e6195973d2a0250c2487c4fd09f62d3a43dc4fd15cd1d5627e84f515b51bde5e286f68cab13f427a8b8c89b30ac426c442789fa58f2099c24512e1034645185c680bb0344099805d12f20e1c362808f056e089411387a10d36159c1a043238dea1b14261889085f31bac3738c9084fb1a5428998b70455073650493750e0106fe1be858c83170ce44d7405d82661b14068808f0ba20adc02e8d6904fa017409984c3056e0be436280d10ba2062c21381bf0b12029c54b41bf80ba04cc068827d0316109c17c8227056e1b142e8858d0caa1a540e6813305f20174068827d037e062c4b98323044a1a74166887b0eaa5a9418f82f30d521a9ca2d8cc08eab1b14381977b0f0d195622e8ebb265e19520e6c2b70d8a61d40e68a96884f089415b86c5011e174418484270b12223cbc68754884f089c510418b81a21744466813305f209f434e8df906d21d9c4b9887b1066210c21391fd1841017613e81330d8a03442e8928d00ba57f431a936104560e0c759405d8ba2034409986c505f227c46f68b4304fa130c04789030f5206fc152928d018a56f411380a101e2076415b92f7115221ec2b1818b014e017418f890e80bb0adc362805c921f2c644b9869d1066210c4ee418b80ea07c40c5427d856e04cc36280d1011e174413e890f1ad315949da93610d3608941bc8383111e22a45288109060e326e92a8a9db09a4d14523c63b07e1243e06881330d8a0adc17c827d121e291c34d8227044a17446818109152f0b343aa4a47844e17442b3858914424b8496080e90162648a510c309148d243e13e81bf0d9e243c34a9158921f034409986c5056e1a6c2b48257037e0a9417c80d104fa363c2e888cd147e1a742ca83692972244c0fa8fc51e4e20cc5d887e320222eca13ec2b702661b14068808f0ba24bdc13e95fd276a4d8421c80c711520e0c1f8427d81a20adc97b808f121e09f471388a913e1251e080812684fb034415b813325ee023c17c89f11152251c4b9831f044e08942e8890f08e61b1434e94ad1a060da41bc8b43209a0424510885329161fe458c81d904fa3d5c52f8a6315422a5c96c8a9c84fb023c13e8aa69443023c17c80d1056e4bdc4a389f1115225cc5108841063e2772510c69d0fa1277634e927523fa1a046f98d5f1f1a326a4a3c0d1056e04cc97b89f1044e08943628d0302120172487d5bd01a121ee7d98a2a8c63257428e88da884f3ecc3a241bf85f204cc36280d1011e174443d86f5084e18c415b8a21044a089c4a3895b00522a9c6b4808f10f61b1421386312dda1bd42e8870513ba06fc0ea94e105ea243cb814a218266023c06884270c621bd443d82f90ba228846b4c339099a22c43384c7d95a22f7c0c38bfc9443023c06885d10266109c2c7887b0ad2251c6c782b70c621bd417c86c50e0a0c1c0ea94e105ea5c0c458c9c32d9506fe36285890ba2023c458869b084e18c437a887b0e0a277408481d5029a36f417a81bf2d952776a3d8306921f270c1e44427811e174433484270cd50be6068890f011e0be44bcc5d1128b0e1c2ca490f811e03444a28a21121a051c2e8885f059a) (ReplayFast.packedGroup 6 0x58245424b4d99d62dec2788b4c99d713cc27f8e4292af0e241bb8a170f42129a340cdc112ae25ca24ec0510d3a1b4c33f86810d521aac0f68c7f1a5e34ac24e8cea9a1f1bac37382f91e362c8c0488d7496971a7441986d3100e19f435486ab0afa34aa510c0510dae210440588430d3a5e848a789be93a312942568483142d1c36c8c83c487532efc2eb8bba872f36e42ea8db082c31d44ba14051872e05842eb805100ba0ea45ea439793a201440b085d900ba2f4a0afc69d02be61aa028c1610bb2014468789be80a301446b481611a1e0e5a2b0c6132c7d11ee58f84f91b450e5e2ec8c5109f22b72028cb4b1a1e05842ec808f0d3a014422181233222317c61b8c45285e129c23c8c150d22486c281850d11b63192028cb4b1a1e058402885d90ba20e5a028c1610d3a01445a58d0f0fa221042ec805d313238ac8fe8c36872f28845ba42e1872e60d213cc795025e429417081ff04f208c43bc870d0ac211ec38b4df3972a37ae30992009ad3343c35581610bb263a462f4d3b8d82041269cccc72d6e5aea698ce911b1637aca898cbc9a1f27445a54c9d89061eca5a5c1610bae01441d4814318ce2d2c373989d1a1d05860288b490d5632740b080510d3a35a40918443285e5bd45a793c29a1f21048fb4c9d993a01445a44c9d82c2343c028808f0d9e1a746038ae320660ea40918443285e129c64e84730d2234c428188db0a9a0764b038c769a63014460d8d310d3a486c6254d0f80ba014417980510d3a27441d48143169634c493a84fd1a1d0eb675084f71c7105860b089d10759252628c89eb129237520b0c051169229ac3558ae3075a34e40b08c569a73014469886cf206601742e8869d1c5630f48fe884131f2306c510c45d144131262798d3a8ea3053cc388485094d058693a88490ea221043af805109f2077c0b08c4931d23872624d3ad01ed267ea12942709025814c5e837707e525e601483f2875b017402883ad05e62b8c61684fd1a710eb6028805d0d9e07d41888c57180e2b8c0f190fa8753017434e899f075a56f44bc8c490bea1bbc3d383a91be62f2c6158bb12a262f8a6f9c69d1066210cae98e2492f317446f943ad80ba267c1d685d91892317c6138add17a6300427e95d3186e2ee4355869d0532516c4bc831f26de31921d6c051075a2b8c27e8c2c875b01444cf83ad16921a74a2e4e2d908647da65ac4fd16162e3c57a8b3502662c7a57ccb0d173a2be459d95131649267e02e85d1196a37cc4cf49e7adae2ec24cfc99f13ce1a7471687b110661b9c62a8ae1180a1e145de4e2d80ba210c8fe8e25a3ee2f324cfccb50ba201744cf8df3ad76331c6dec28f06a608e24cfc05d00a2267c4f38d38996b279c02e8d690bb2317c65a8bd29ad3279c0288b490d5634e6c748d3180a231ba510c381285e0f3c0b7855293bb288427f89dc9a4f397427f8ba49a272ec4a928bf898931ba43738dc11a2631221d6c3ad1a265bd268fcdf31bd5344e360825e947f1b9c03342f79f660bdc27f84f31c49279e028960f147e1644ade85d91391252622b89e713d512de25b894915a533fe2768b46929313c456c44b789fe13cc60842679292099c25b490f921e2d7c27d8b4c921f13f427f8e2c85ef1bb47d982f7073d234e48788d2996b1aacc744b7595ba13fc60a4b4980ba2f623f5c36d0035190604785d10d82236c28f87a90c82604c14687eb0b921a549dd49f583c61e3a4f5d36f278a47b24f3c46b07564dbc28c91ed262213124cfc6a90d5634c244ec89d13d61764469ce2f09fe2d8244ec90f0bb22d2240ec38108391fae2e485c707625d2a08dc4a72c6a046a316c1dd2c0d0c6e2ea80ea81eb3a5c3f540eb8636267a028c0f5113a03ac40e85d100a218b240ec08f0ba211a4731854b27ee5ae4b65851f01ca05bc43980c5094e19b4348828311a518b602e86cf125603d42e880eb16ea18b402e869d196a5a944fa88390d561a9c221881d1a2635a46de8d391ff6351a075c89d01d6347c2e896b908d203d44f396ca81d703ac02e8b418d9e24ae18887db83ea2d02075c5d1113a24ac3ed960f01ea017467f80af015a11b403a970301d60cec6938d2d1ce9349e2e886c30e0a0f3425f8d2702f139d672296a499ff24ac02e889d19fe03d46969275108217443ed960f0d3a39143e84d27823e046469382251a0533fe04785d119fe1eac338866b26224ce49194cffa14221cc67f4e458dd61b9c5f747db88be23341c187da9b9321c4b524d81969227aa497c92f1b0134d669696a49a3f11a404785190a5247b49b7989f0e5e1542438c67f0d561a9c4388dc91a2932d637586e725ce34d2497cd1f1cfe32d4a898de0925703d444e892f125617d473a49e7811e174433887410e1e270a495c5d1125524be07a8e45125e279c73ac9f50dd60174b52867f0d561a9c4388d131b9359346a349e78ba24acc14980f51c8a24bc54689f50dd6391402e869d2d4a279c51786ab161534b63538d2c9b1f1a5c15c82bb1907200ca0249f597d617545f6489d8ba203d444e84690ce24d74b0e49eb93d62d6a4a4c26716b9227644e894913ea03d42d94b7588be4d4c1c09321156b10741ae968a951b30042ea8c029293023c2e8894893eb22742e889f500a360c41c386950b2a014425549f581ea39144fa8c01151a117c6e3985a951b))) (q (ReplayFast.packedGroup 6 0x13cc6644a7396fa2e4224bc6ab092e29cc0288a82965f13bc5984a73803a01442218123095a0e3434e86d11082210c5398b2f0b7e63e46e64d118d82266c34d4b2f9656066459845cd88d217a496387410e1e5f2cbdc89c30546499cb658e990a2a5e4cb974497892e34446f080510d561b4442086e70b99125e68886e70d560144368946310822fe45978ddb092e1b4a6edc7e1287613f45684b41b15211a475d87191681372e1ae83c683675cec0d94d11803a048c25684430d560da4373805128c6376c3694cc1871a4fb47b18cc109552ef6c8a801c96830f1c2f1835c96771b9cc734a9780a227c635586e70da520563d993ec8c3f0e0430f455d8bd2233200ec01d17ae0074534801d0aba0074602455d80a22fbc8058ae085b32ef40b0c72917dd007600e8a55003a01442ae82d90aba00740b080510dae210434e8acd31f263ec5e4416180a21b5c42587b71082206440586e70d3a2ea4566816117a60774c7c85592a2e53441a78bc906d2096c231970b0829157600e8bc685b31b5c42587b7108e1c745ec8ba905325b1400f96cd068e183c5ea8f0d17b909e65e5989d159905865e88d21159900762ae89f1003a014435586d110961edc54b81dd201609e200ec9f1003a014435586d110821b9c02086cf06221aac3688847102a0e1cc8f91a50ea212940b085df20f211cc16c8df09517158c3c549a183ba2cea18bc12f1765007600e831700a2299460089a10d561b4442587b715ba0774a928bb893432e448058db0803b00742aec55d14b1007600e8051062e2a2c4d086ab0da2212c3db88410dce2a5c0ee989d1a252a5e567813315952a2e00e80510d562a0e36888410dce0106568989d17f1007602886ab168214e43738493003a2964c7486ab0da2212c3db88410f3e28ec52b95b709e6140200ec0510d561b44420880b29a20da49bd89f1003a1aac368884b0f6e20fc3ca8041159e077413cd52517550106bcc900b15ad007635586d11082202ca68836926f61aac368884110165344807804110324ec42ac883f0dce1a744738bfb17be007413c4a73962663e46ad49f180a20c5c60389a195c6402c5f848578bde469218bc6cf06220c5c02885e923491c5e1bf88568abb295c0998a52862f1aac028855d0da221043cf8717062e29cc4d08b1f02662bd24d0d00b17d50c5e59a8d65152e27c41588317063a385c18f8183030e37f4c3a85130f031a4438247178aba014435586d110821a7478587172bb22faa38bcb351c0e63d46b2455d8d561b9c028878123ee518c420884b06d220643db844f13422a0c2fa8f6d08c662a41e897470c1e19bc149870f01c21eac38b9385013615743834a8395162c724d0c0510d9e0c44355946306d226849bd84ad27ee12948d29041122a120c2f183ae93431b9c3c080510d56113c8fb88411032518c1b48a8b31de2a0ca04845b024a0f44ba3860f08be10744d080e10cdd2a2e48995d8950763b45f047818d561b9c02886d11082202c40c94d106d22b446908bff15063444c5483d1274662743c0455daff61572541c6ab0da2210440594d106d21b9c5688d2117fe4dec40c879f0d3a5e84c7c84f317fa502422d8111024a0f44ba3860f15063db4231967b0cdd2a0e5458a831ab5348627c97a09a232fe43988bf699ff0c94af94c99848a1874b7b4c97a4b657aa5c4ca410da516de2db8126929332646f38de3241a35723c0cd5d048a32622e6d89d16691696158849487370e6c4a443a594360e6e05b89ea86631a4c68883a510ad0b66355855f0c2253fc16c85a4803b1b4442388150abe18442d2805f0e3a173400e80db1a420e6c41f87952e1a1e0495683312cbd153e0a89881038e153a30fc45d094a10544d8854a8b472c645818199160d0e6e2af861f0736168a5a2ccff16892a0e1588c971b96091473e8fc694e729cca898a8296772cec0f38b889e173c2caf493e31c0d0e3e34c838e94371b0c50d4f758cf63f42506c43b141929de34a8a7693371a4c4cd4f6f8bbe5aea4a2c5e91289331e2ef8cc6817315bc05c4f6d88c6107228dc51b12710d661ac904c9ecb03b49b841bf8ace06fa135c69d04d53d8e241971e9ec31a7c8a74f5d8dd6445a5bcc6e525051f5627f87d48ce719cc5bc486b8d2a21aa346c69f0d1929de1b28a769e9f0adc9374f0d863e5b6a785cb351492079c5c147df88b60fcc06093eb0fbd389e02889731c4e5e82542ca852f41266e34c899b30e93c161ad8ef980a60e52764c9570949228623f93f12f1e04744504e979a3213fc5884717869e1c5c1a34dd9967e13fc6ec4e8188d24fdc4cf854b122a4c9a71cc8d519fa0cac49897a919d11c5e71c8094892b1a742ac9463092a1c5a73ec19d063939e6740989d172139762b696d49c872e542798ed296bf39e427c8b5e9b432ca42798da09c73077457f4b8d9d9213b42798b8c9c5f13cc3694b7789da13e45bb4d1b9a3613f42778b069a37346c2798b049c4b1a64b8f838e88fb2c2c2798d3684f30ac441a847d04f138762408513318661d26edcb3509e637f26dccae909e632326b4c84b0f6e211c38e829931725b121c7c2b9142e0e3c42b4033a19e40e488880331f0534be14c92f499d70c94acb4b2f9bb6627459741b38366376a65ac51328965fea497ccb5125d2a1602886eb0cf61a143738b231b0a) (q (ReplayFast.packedGroup 6 0x53449e097468b4b281473584f316b50926261928d1206213412480c48b4722cc46184f313d90f7e23183df2c61146e27984f1168d11ee56d84f318850c5635386a91be10bce362870484f319cc369401d8d521b4a007c00f17ae09e42d28315001e11ec00e82f30b460e0c22e8ebb0a36346c2878f5b1d32026c00a818e8b4b0c5400785a314550bce13c847b0b46003c1798b9114550bce23d86e7001e014434e85a50da61a8c35481ed2d3e0bcc63f945b294e20aa2d2c01d08f6173413c45a3977a09e223ecb19160613c4583427980a20074007847b062a11f42d189590b4a1b9c13c92ea8b4b349427e8b108b470074007847b062a11f437380510b4607b4368827984f221022d1cd1b14561546289959c88fb014434e8443024612b41b4847d29a2201ca1785a288cb4b7c04d84650aa514ce147870288f70c54007801d08f60acc213449780a25e8223dc00f16120c5602886e72f41058643886d28013002416a400f803a003c0b0831508f609b461584fd15c111ee18a800f003a243c2218b4c85b32d7c27a84fd170d09b6c908123198107ae22391f282c3003c355801d00a21a74368884102c22e3c0f592c31b5d07ae27e84f31cfe110c7664161801e0b64355826d00a21b4442587b710821e7c405801d062a11ec0b0890f185613bc27e81eb16f62c8c289832106920d1c0ec82992c662be20b0c123095a0da40b08582862b003c0288315089d11ee57b84fd09e632e42218ccc85b309b40078c5f0d560144368884b0f6e20fc3ca88410f3e0b64b4184cf08f60ac419098db23e260b41a482df2502067407c8af703121ca43ab92e30eed11ee59184f91b490dae0f1992685b31aac02886d110961edc420879f05b243e218ac6eb17dd09b60078e1104da1aac00e80510566379459c84fd171109b60078dd30d56014413687311bc90ad6368829b9082210c4058f6084db003c6e986ab003a01442218dff06e21b4a0f5c6ab001e0144368884b0f6e20fc3ca91ff10821e7c00e815516462e8457f82b131b647c4bcf833f2af24bd416f826d01ae10bc0f54107890e1b0c0834133870e546a007c6ab00a21b9c007836b0a661b444208847107e212c38e91ff0f6e0a6c0998d93056a0c5424b96c7313a11ec22791f32a4a13bc22281d926fa15442878b80892f003c299829b02660dac6c982b5062a1aac02886d110821b9cc4e8ae2862b1aac02886d1107e47fc420879f185a5b1c18a8d3088f72bf44578a1a856b003c1b581331b261aac6ed853282670a6c355853300a21b4441f91ff1082003c373847b0266627424b96c7089e256415a85a51651125e35580510da22104373829b026662743cf8af8826711ec007801d0a660a6cc8886ab00a21b446168315026511ee00e800f0a66644423d43158d86286c6b4893682671aac368884b0f6e20fc8ff88410f3e27c4099831531b6067430a42b589261b9cc4e8e792d8e2e5214dc6ab0a660144368884b0f6e21041b5800f0dce00742fe8d93092e0ad414d877d313a2bca3bec6ab0dce1c5214dcaef1966322c0f1829a856b1aac36888410f3e1b9c15a4615869252ec46a45fd8a660dac00786e70d560074028849732221b4c35586d110821e7c41f86e71a762722299c00f0dce00740289911093a1b9c35580510da61b44420879f0a6613f457588b91626286c6788b3e8a67266450d8d1e893b1aac24e450189fa2cba24ecb330da5125e9f4846331b258c40f885fd07bd12562ef8d3886d70dac007801d3222125435580510da2210442186e70d3a113c7d98533181912562878e688897146422584691271112e361851925210dc627f84f116610dae00786e70d560074c888a72862b2d84b638b64856b544c58e844e8567048ca1741339b0e5b1c6c5400f9bce003c5c88df2801f379c29c849d0d56125c02886d110961edc423871d108220643cf883f0dce0c544f88df307f604cc27e850128c64ec424a836b06e20ac415a82b315f222d4574800f2a4a5b148f987dd0c2a0364225450189fa1aac368884b0f6e211c38e88410dce39e45028af50efa37aa099cdf307f6014424b849d13e2379c29c86ab0da2212c3db88410f3e04cc279850117c504ce58b813315dd0c566f3849d0d560144368884110321e7c54b8df3125e1564a31831506d22d026f9c49d0bea2a5a6f5c6e71be639e26f3c49d0d56125c6edc0510da221043cf89f1163a04ccc6d95d91bb6067427a8af29bb7322c57795db196511ee35580510da221043cf883f0dce11ec2278d3b963a0ac409998db2bb212540ce8aee9923158c69d4a7380a2583c3694835a8821c1a24ec4970dce1aac00e8051024620d422184ad06d2518c6ed838d0bee3244539849c9bb7014409184ad0886379c35586d1108621043738ddb0da5379e35586d1107e1e5415883212bb20b7c0ec812900d9376e34e8ddb31f213cc6b84ddb8d3a376c0cc8b1a9bc3089411380009bb72c540998aec906b0074c8a883499a722ccc8d4835803a048c24b8051106a11ee373844f08f61b9c34e81330642334cb058af4906b1aac36888410dce1a742ac9463106a113a5c1cebf09e62e0a41ac369281212acc77847310692e46ade838330f2117475d835d16fb1c641e34a83877a152a0d3d7f927ca069a539c6ab0da2503c2538a730d2237ac7218d6915ea) (ReplayFast.packedGroup 6 0xe5e6d6839695db1b4c22786a719e525c66d18b1f2ff235923acc18906e103e6aec98db033a03e20c4c777169e1db40c4847c84031894361981f04010816312820083130c84b8940f98d56576415889710642636cc168fbb2e2606c407c81890eb2081244ec4b311a6227451586d70d5621043cf8aed15e22c5c27f8d6e95e313f43988b1495db1aacaec832131b65c4c0ce8aef0e622bb23b7caef09de2bc216dc5130ede0b6c3c04d779aee369c6c383972fb936ae35386ab1a8e19ec35386ab2b72353a579c1dd15e527b60f381dd171525fe57f800f2b12379c88f89ed1a7a0da49a5482d905a2dc2498cdab126225fa7afcc9314ea23cc6624ac19582352c6d988f31d513d76311856b2c8937ce1218183152919366f98eff03ce2e2a237c64d08dd3d662348e789e9b1b94b054f238d3e6382787c29707453bfe5498df316793ade22f881c99e32e7c27f8e58903f003c70f8d0919e2184c358881e965f159410c8b2e99fb0a64b6292f52e7a185c6794cd78dca0a643e892f531e106ae70f9595194505660d58efd1e1e1a7c0ac41ab9306092c0d58eff1d6e338a0d5c1590d3e33f46d98cd91c2a06ac43441599306092c0ac8cd70fa220cc37786ad0f2e1ebc43188070f4e5224ac78ce11c4235546e1982d0e52166ca1e4f19aa1620dc281860f096a099c30b88d29e1b140c779c60f0969335e3728e191e06354466b8cdc9c0b0db49f9900482b305647028cd89da73c8c3e843c980a60f22678c00f1c3e34246518cf11ad53b367478cbb1b12348ca898de89d93077457d4ebf8ad6181c90985c69d7b13bc5c04eb7ae12388a75acaff11aa1c8c00d89829bbb34746ee84b282b338546a5832b1dfd022e04581591e993a862b59213146e181a702cefd28b6385269ecaff09e63a847028da1064234f2750cea106560cccc864ea1a60e340274ccdc3174635545648e9309aa3b7a748cac11d063b446d98b93302e38526f3d3ab19cd2dee6f38a4e96bf2dec5af8f589d0f05748164e858d2e0b5271fc88f05a904c641c81311c7d071e0e3934e9cff11ac2a94e7d877a154a73cd0ab03e6154a739c1251bd537c66f880949cd715546d24717af06556a1c9c3930e2d33ee31b883e99cf339c199832b1ab5339e673832519f501c66d9824519b100d601a80709c87390c6bc4e6986c2490cb764e439bae345c65795131cb138fe4108f0093e33a3c4f88d889c1b38fc7438e848adb166c2cc913486cf15b41b385c499533fac8dc8403235919162b88645195136ae6d58e0d064235126afc0af0162192a464c5711b2d1c8e464872306665db46af4e3f9d2a567c7484d4d8dca5b023aec1870eb927b657f84fd11a917f64f68e7109e62d8a280c5010bf933f66d98efd1c2a3bfcbb08ef699d3113c6a648d591aa33f4192832b19d138e63478d96992b1b943758f19165235ec0488c949c23182c145860490db29f44368362833f04842968f47219640bc7f4819f16e22e9caf18b7e9bff3d04b524df383be07747054df195fe260c18d8e3909fa045403482789bd71e84764431b932e0c6c4c14de79576078c5494ddd865628aa6edcdcd16a1374e27c8e3e9b9b35e468b8e472772375a6d2c69f29cd365ebc38604996700a46594ab394f22a42556cac7149e2ab45598a8715822a643fb8a749b27593cb234d3b8c761c1a1f7c3ef08b534e6b7683c689af135c7414d318dd21bac6cf4d218dd21bac6cb4d1f8dd21bac6ce4ca7994e1b4a666d2f91da5330666f8b9f1df63ad474781371cb132ce1f798828ec33a4c5648ba31dbe1d846e14a45aa9a13f42778a4499530f9c30543d5874e0d6c1ea85ca958b49cc26583c480b32e6c5628e8900b23b62461ce5b1dfa3c0c4618e92994f2724b8682d882b73dec87f815b20f92fbe3758db4977b2e8c7498edf1b862b24c9b8ef0824359e486c81210a0a3af25d0c69f1eb92e3ebf187b29713237c9f04b5b9eae2d6a5c3ca0518e12dee80c815d02b640024ddc56b224226ec016478b8ad61e2a205c09107b2102a5b0cacb176e34845e041d38ac6074a087c747021d2d7e7b38f5e96b721bc5274b4d8c46156a57cca6d15f22f6a5a3c5690b250c5e7fa91892256427413083169683550c7d54b39850e4cdcc264b31816a51ea1b3c69106cd2cbe53e886d26892cb62b982289657550c58c4b238d4209a2145c28b04a12c66303860901120a5a18bcba9062e294a4a3c053128d2c463668898961334b43694b0780520064093472780a24692038c72700e12c0e35089f295fb030c1ff42a18542403a4ccc0911f350526112822702911d364cc874c95f304bc61f4a979cca04bc6914a73b0da62043824a05983a0f6462649f1848a32ea4f6c4fd09de2dfa26bcb931b66352c26b8ed08e9b3a84779850d0e992666b7c8eb70e9924e60768470925f3e3c23f93f10d7a4dec1d994c6921f174c461c5572c0522e614c8bae916b11a49fb90ab270922be27b970690e32d942798e7290b32bbc27f8ca687bf4fa423183df215621623bec4ad094a11a4c0290412156480a2a3d4270a8d1dde3bb84ff09e22bc23bbcaed09e632a23b6c76d09fe13c458d476d9ae213cc58a437186e237342798b2a8457130c36285130456482c21e83f30eda00a40c7475795b213bc56a46158d8a08aa2fecb2d09e637722e6c80b1032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7745d04a479632291c3054f7b895a0ef46f580a91cf1325e2458c969ef34a0c6f180ce935f26bc54944eb830a13aa4b5c6a12c1513ae7b488d1132213ac4b54f779a62348c7388e651d123a0c6c48f672e561a3615887a70d193d9e6918e8f1976544c6c44f019bee50ec6f445818b02517c2ab8f008a6748c4a2542418482525c2994f5383ea328c59e8d091ea6375a7b1c9ed16e22e2caf28b7e9ec3331466895e519a93d7e4c08a929ea737dc77f80911f29376e6428f5f19a937366ed965d03ea38ec4f6897a998307740488fc0964f1bacb05497992f24e2a3f8c9af2c1a07746e68cc11ce232ec7188d892e560f640c380910fe109de6988dcd161e2e6c5a88b9316e22c9c5bf86b504ed373608a8f911b5a02446e64e3b961e2dc459388f31715345e7278d791a2e23cc71d4f2999462cf46848dd71bee35ac1b88e0309b2387a779c1dd1de53c4e57d8b9f173656545c94abb9736174c5c949af99462cf46eb89af1bd12606b2e8a751532293c4c08aba9c7338e45644db183ea59746d84f0f8d3e378cc0e81dd0f2e3bce5878b712f322c9a670cf091cb6355475c8ce117462d3c76f84d91b853b260fa869f1e163ca275ec69130e925a67298ed11d523bec4b48ee69d4f1bac3738dbe835706ac71049ef99be3e944f78cd4835738540d58e189b334dac6cc4e99a42a4ac43814a87972607747688b931b6664d46a54a7f9576293c6c1960a94f72a1c5648a7514f62a4c7c38ac6946702d405b88d1114a26ac4a58a291466191c53f4ac19582385274ac9eb26de146406093329ac7358c6514e399c72370a742cb3d152635ac7018de9326e382a6d8cdb11945379e6f38d7e921f32bc66e8cbb121e336273bc4771c0935fea2d8d7f2505253e223894e9cdb52644158fa49cc3370c5648e211c73355475c88f31de137ce1289255017e030c31e8df29bcf379c6f14e0d84a2495492c80bf018637ce1ff87089bcf27b46c14de5819e3a626f1c6ef25061edca928c93064232126d8cb3d1bae3bfc4bd4dad9946324c53a8c8515f64ee46684ac195823b9a6d5c69b29d2620a512c0190d1e33fc6d18a250c0e361c3834da38032005c31e863b04a20fc430544bb891612ec6ccd2db0e0907460c981cf03a21c1241ac83509c9361e92a8289067600ac7894d83950e0c8453d4d7f9d9229d26bbcba3019e254a6b1cdd7167a34246b58e030122358a1f5c3eb0c7618126b9d3590e0135be34a97ed110535a63bb97a093533fdc7ec8f531fe23fbc4d48fc89ac7061c7c94d5d87265a8a6add01d203534ee1ad952a86c71a64349836306ae266c1f8903d01824a4267fc6fd30ae1812675c3f1207a34ea66bc7670bed32f6234937c9963583c653867d0d521a9c6d28ea68e3f1a7442986d30ec61f9c33f86a70e3d323e2ba95a68f0f63f43c34c8b8c52181a464ca0906ba232237dd8212a9e1b3c368883f23fe322cc77967506e20c9437d4c8baa9e1b4a4d1cb19010e0a5c4d1802c972f18945cb82050cde1a3cbe1984888ab18942318455173a6124347900d31961c025ced24724aa02fc5ccc52f0f052e5e10292731c71250e1e084a4928347cc32c89430c2225021f7c3ef142d2db62a9854b078e10fc9934515818a07bc28a4b29856e046459482d496bb130c28c98fe965304f415f800502f92c8614b83730d3600ac91a4373852e00b4656860506e6182a579c1e715e50dee1bd8cad0f992c7e5a783710eee35a436b4ae991663c3a4f1d85f1a425e8245dc67d1b491c9641f91ff13c620fc8ff88470e3a322c27e88bb0e4925c665886d6917733acbb083252386099c5cb8f0d106d1c965748d9916522c8430b96c48e3f2d6424d8b5d1cda378c6c188bb1ced19ce02e869d10161f4434186eb0dce26fc2bf8d8504361c7c034429b80ba1a7414d94d70da219f433d86a910663a9c5b68e61100e15fc39286728537017434e8841108e21243e8871d100a1bac33d8b17053625c46b28db1191e140c77996c4962f1a7442087d10dd6017458f8b171ac6356c6b287351ab92c7e33d86eb1aee36c258bc69d10821f443758849100a017415b8b1700d2044416a821b21f235cc6d189f5163d2c5e6bf8b1713ea35ba592c5010ede330c66b887190e213f475e49e393c613f45d28b9d164a33fc5cc49e39d2a38344f18d86929325246f24c8b9c1a5b1465e8c8a9b33357427e8b12997b32dcbb08cbc95d32ba427e8c8a99633664280876f1ad2330a3b7c76f09fa13cc6584da78dae1b3c34e82f71b33210c41986e90dd6347c6b08d6919193126c9d84c30a26185419b93a124152c766e58414961b266c096825f05aa2276348938d30e916966248b0c85b73d0c007889d05b62c742d298f11a36140419091f72bb22104425879f0f6e636c1a3819d0ede0a6439492e3173122766e4889d1b010c16b0787d085371b441f494870536086c1b49251299a0c1400b804b1d0a384258ac00f162a4f746cacb5916362c766d596a496371ba43758d2115e2638c6cc4b159a5a3d0c07cc69d24ea210441f879501f22d643e840f98f3e1a7426780f90fa11646c6d8df323e103e600785f1163a2ccc21389c901f21642578c6eb0dd2347c6468d6116361e146ca431da87a111c18e825b28350e5e72581891b9d04ae37486eb1a3e32346b88b1b1ac236541cb84470255) (ReplayFast.packedGroup 6 0x3132512cb7f173e42cc5b849af94fa4ed41de8abd17220de42a590ab153a615c5c447dba1762caa0c2d38b1d7905ce188818502e63bdc3ed483587d2508a3fbc83530991fd623683c4830b02140098083015202cc0c281f325820c447aa877110ed1fc62e8936100a11f1e66a8ea31b523b1c7778b8b0fee393a3cacb7717051e3e6268c3f17b62b943fa8bf28edb34c47518ec708f2350c7758da91dce1ad415894a283cb07943c7417382e624aa298c62508aa42ec518853108be1d8633787c728da107402a8b1888ab18941128565309a11541f58b9c8cef4cbcc9c4621953a615caba86770e0d153e1c380008a6308145cb868f0c4113aebb98a3089ab13e400e417386220b540b9802b005228c42b3977309aa320c51244d582e60c4416a8a312ee600a40a78567003200ac32283eb06e6508c759835d26c25014b1384d509d60f0c5de44d5854a0c4469884d50bfa26bc3b082991e661e52275c5d10d460c44bfb8a4515021b4a13bcd13185905ce18882d50a621db4512817307be003c2758aad2c4e1fc413b8b9e82e7003c18882d50f6663ec2f484692c4e4b1c2a7874102e64c8c933810d1eaa1dc45274a25801e2d8c3508a928edb14c4007831105aa1db49fc90bb029e187c9fb8aad266a5fda0b9c6710a9e1c3c0b9476d801e4fe430f876c8a630c4416a85310aca15cc114804700aa013437e8f6d172d1bf62f792e08a632e4c18882d50a621bf411490bb00aa0134248869b1d76289237ec31105aa2e4c29886fc88ab2e5c22a98491ffa491a37ed42306ba1bf45578bbd878e2e8ec278e78955f117493946fd8706326c6754531802e009c10482250922291cc24860b0c0e1a6c2f7835d0dfa14c475d845d155d14c6298854a97270c4416a8b930d2a1a3c2b28573095642ec71f4b9386220b545c993f904522e6e02a84ac97270c4416a8017004e08246c18a4693470b5434d821b1cd50d2e31a89a280e32e4c77e8cd900e23b9c70a8db31a96078c1a542499f521854124863504550d7e2b58635269257141af8490958f3a9c64982992d1a2a8e0ec949c952717f475388530fce2a4c75385fd0f2a1d8254ccdbf17ae2b1c5cf93b91db92a1e6eb8d1715311fee35b84750ab21fea208c481082222ccb3e8a168edb3a9c53d8f2919c22a1c34f879508fa1ddc3b68f8719e12a0637486eb150124ce42684188fdf24cc4298d930fde348c5518e651cf6495c7384a978d423c7c54b8aa28e533624691872919752d8e6c48d231bd232ec74989f11ee11e8e70a8e550f46394a0c5c6c503152b265839331191d090615c82411c492aee1358ea7131a36246918de913e223ea275cf771bd1090612084ea93cb34c44c688331576214a26bced11d52135c2828ee692bf34c441c86ef101e1e9c4af49cd93ca019c4ea47e39a76164a001c26b1072203c0018e151c3255ec710400384d620e44078ac90dde1e9c3f189cd16c62e8c7818eb91aaa50f435982b100052d8eabd8b9b1aa2337477583210532377a4e6cd4b0b222732564cdbb1b6655ec6e147e396c63622346c26b107220cc377871d0fc61edc3d38e5b15921a346fb8e0b2aee37a2346c68d16c62ef475c95771de12ef66c88eeb0ba62ef26c8c1e32aee3314699832130012ef67758cd51a86007c2c88eee96c7348c2c88f6695771f8c3fc868d15762b265b18b712aee2e2a55dcabb27ae3a74abb8ec69577399473898391cf51a366c48d912aee36a2067cd311e063ae46e18e931dfa355406784750d19257e067895f2e5a38524afce591576257a067cba31b86033c6aa946f1dbd2aeeabd8ac91575257e72c8bbd287a2e4a26bce1512be135a5dece59287a2b266d98d4b32663b423b0ce2117462b240ee876080b309ac69885fd177a3a4402c970510652a4e5498f0087f30fe491e8dd49b0750bc1c084651d7535fe6ed8ca28ed3387c5cf8dbf1dba3a3cc0b8ac68c673a643b48d72839347b49b785190c660cec0e496328ea709ac69885fd1bca3a443ca8d091c3235ac6f4973b15263c0435a85570ea51e567bc8d7f1076360c3ca8ef294ff404c2b98372934329fc7bc8de713413bde12f8513025a1a44c7f81c509c92a4e59e8a93022a37a226acc8519262bec65d8ca314ea334419084d49db35d4cb654515957a1452736d8bb07e65af406093eb09c904c634f813094231a0c5084d738c4a35cc8064e5b9d523a0cabb8ee69cb336ec5cd8ed932663542264cd311c2a36cc5c98d4b1da2257c264883a92bf36cc1908d4a8b0309ac753883b1072205c4078e530b02257cabd8f091cb655447494e539df63bf477b80712d4d19d67298efb1b662e4c7688071030e0f6433a49cd9c2a3bec6d98d4b139a3362038c0711df539566a58efb1b66544c66c45338e6e14ca6b0c6e90dd6358271cce6d2d8a51123aece531b662e4c6a58ee71da23364048875c9583182c302863d248d1f7e3ef8cad08b526060fa8f5e835759740fa8ea7022262cc0d58ac113010356362830101aa1c124b4caad2d0207d44b981ab13da25a434f883b1ec63d8440b8f150122396c72a8d79241a3962702ca2911a226444a589c11ed627da5d0c11131663ca46d68dcd15592b065608f0f1c7125d605680b112e923ee47d883a94231ba437586851a4235c47028d7c9357234445289911356270450889f709fe)) (q (ReplayFast.packedGroup 6 0x5fea215c42b0bed0aae0b9803905aa050c1f58a312176135c28982ab2c524efcc4144d782e600e416a814311620fae1f5855107d642ec22e949d157a25b42a5932b2a6e054c28e88a71f4e4e5c31e87da87d717bc51883eb0a26503c3ec84d712da152cafd920a89af09f456083ed1f5228c428a92e10c7a011c3ed43ebac4e40cc2f782a507d6003cbdb94b317810fae2f78a31145e1f6451892e1158a011c5968ac08287050c5c884d707d6003c702876e89af3ea43b743eba0261dba0a1c03905aa086c0a1800f036706cc63a414382e600e416a98eb2846050c28988a907da1fdc31e851482872e440a1427783d22b420a1c03905aa508c1e898eb0aca05cc9fc8227044a589c3108abd00520fac656896d018a06540a98d030d4618f40bd984d03b21f94383850302861ca460441438bea1b44420884b0fe61edc13b9485256e2b6201cc1730072135c0a18a01173a1dac0078ea7088609ac5cc800f131a3a9c3ae8c08904331c462c8c6315ca13e44104b9d9402050c0b9803909ae110c0e04b99990a324c57d8ca309a23352470c8e12ab219ba0e0d60f0382003c7228c090eba2f020e0d60f03821cc66318c3f17e6307461784750dd659320e0d60f1a5a1cc493a88411092212c40287b7173207045468bf718025f745fc41c1aff2078c28181c106912e6656e923f159d1cc66288c13184a5c3c3984b938c4a4d7c302868f0c6528060b980391402050a5c5c88319052e263b58abb801e39146048bc1131a1d72500c4d7140231646048ae517b62fcc37583212c161a84a078c2e9403003c4c2c6250aca61344bc85e9117d25e6923975b04a1050e0b9803909ae050c07cc8b9206634b42f782a5088603e43758f3d17e22f7c14c8baa917331646318c0915ca2fcc0d7981a828705cc01c84d702860aa6007844302f1050e01c814301c70e0c071414382e600e426b8443028605e65008c08828705cc01c84d71a5a05e40a186d1108e1c740f5cad315c62b6c56581eb15a105e60b9803909ae34b434e84432c1e0c9c93a88491086201445c850302f108865fb8c0717fe10245d64179855208840bc48b991722fdc603956d17fd22e6bfc8be90dd620ca110c3bd044105e60bc8221859a29f20bccb3906d2162c1bc83c107160884348848f28961c14597886f267605e2110c577054a138c3fb83d12c923f145df8baf176e0884a6144d789ae11a4289854a89af144c26b959d0bde503c289825f025a25b43488175241661d41ae938b26360f2a26bc51302d62e44289825f025a25b42a586912416115c4bc987482d70b349da8a8314f900e601c816b11722d8c5bb800f285e09ac26b8abb2c9e2e0c7018b3d1a1238646fb8d6b1c161ad42ab89849707003c22a4b778c4a117c33797b90e1e14bc3c1828326fd2dc6312984b0cd25ee438780ef0f562e625b1c80f11f71894102868f309218146c387830876615c297802b017e094245cc03902e610ac2fb8173007222c6215880f801e13665e08c4d15ca13cc26c442ba026189440784630cde5ee4a4e895d26b610acbe3480f8c4a081434784691ffa19bc55e82a282d700e4c7d816a88ab313462c8c3f0a0a1ca20b5c16b007211540079677178213666268c7115ca30fc5ed8bf309b2307222ac455257505ae5c8816a8e5331346178ae517b664ac5f9416b80721ca40b58e0508d217a433887412d721c3c458476f8bd2233a3aecc71185e2f6c5f982450d4223ea394c00f0c4a15940b584631ffa19bc93393e882d718949f0984d0aca361c3c1903d2a6900e60b5876f007259dc3b6839f181250bc500439f981259dc698875d0d3e3de40f18ae480731dbc0b585ef02e62cac0678039181217f41358d311546378a01cc76f181205cc3b7816b0bde2cac13582f70992033c6989033054a378c4af88390dde076440787b70f4e1ca472c80430aae25b48028193073e22e401c4b2b894e1a44256896d25224d3c28e806d02ea4c24b65476f82d640cc696876f16360e5ca1780f895270c84c6d93c9068e06740f44397872e1b4a3b7cd2d02d640cc549942f0ede330c68f8d348edf1a7436888410ede358428087d08edf1b4442587b7108e1c74595876f0da61ba43758c8c965754948f981d9088a154a549c173001e05ac8198a2f148b34b417b86838da21b4c42086e90d061bac690880b1afa40146b84a2f894e1a541ce860b0c0a021c31e863b12b928160318a0198b230bc5728bf3035e1a84517475b801e1d6c4bac5d1325d1d6e6968b5912e906ce6388c6b17822fcc0d7875a80c734c47018de9167a37dc6b58e0b03661a8403149afac1e25d6368884b0f6e2bc4369416b859a05cc4d7816b140a0e0c2c9868f0ace25d429995df01361c6400a817902a6280405f8960940b26bc0b5800f2cee25cc7948ce102662d8c35086ef10763de43d388171cb2291450294c0948b56a4777416b854a63ac53e93b50ba20ef41e08b3927f20e0c1bc960f064e2a745228d3102d603c40bc84dd18b22abc9f0860f0c7a18ec9b98d77150220e438e8a92955f361c6754a939c7240846eb416b9a62583c0ec926902d6248c1288027032a358c7bc8a818d4230ba522d60f0d3a34b4368884110961edc57887d0935f2e444d7800f27f22d8cb2786a10bfa25cc7948ce11bc61bbc0ec87a71c8615342818c712436) (q (ReplayFast.packedGroup 6 0x40cc04483e9071e37cc303826b0c1e03e45ac8d951a623024067882b178103e600182b90d26036434b8e1107d237cc32286070c7a02241c780690c020b0431882da81b3000c34980d901f205bc0d196ff1576003c15d8699310655cc162812307d5068e0b780d916c505be06c80f9001e59747538069206601c4407869f026220ec1b4878d1c860db47669409088606aa07cc0d900d2000c34c82bb0c0205bcc41808901f2068c13640f981f240cc2f78d2d0346583c0f541a385720fbc720940881f303e4188416f81b2000c3008069206604acb2e839f0ed90366001899b101e000c4cd806905721a4c34c86011be60a942f7903301b205bc6048bc10346129c31080ce83470b2cc59877482df01a40018601206617bc15282b913361a4c6f9869902de129c16598b3024a1dd446c8dea82df01a4001860113360f7a06cc0690006180481985ef054a0ae44cd86931be617c415d81950d32614416282c306222cac1358a4505ee302469880cf09922f0414c921f1bc620ac891941b225e454c86080d9084a087402f824c80d3000c03482c70d2e5662034c003058e01a4001816f03450aa60078b831e51068e0d18aba8383203c15483108347003c34b8593072622cc702416f85760ae434b86930d3229f41c5886c80d301a4163800280d3000c034899b101d01a634b836314f9018e02886eb0dce01a46c2400380c605bc0d182ab1712068c3ab80030222018c0b782ab0382316460e8bf318c6601c61741c1801e1dac0e042ab8eae068c0b7806300060444155898d04da1a343758bf285571d5c0d180630556000c0888b150d0d1d5e0d1816f00c60aac0018179130a63ec007898d02220fac08f81191d4e273444196110e5308945c5417982221ca40bc4753847a2ce41a94729801e038c343cd2d2c1e1a1693a96a510821bac34287e109362f8a0d1c0630556000c09198710346149e0fa891315f2412a1f5cd7f03ea61c408898b3150e26047a98e3b13da02447dc41a380060aac031816f0346048c4598125023a003c696876b0c4a1d3c1f782973092149c12782f50cd219bc2e8829307d6373c36986eb17bd0fae69686d110961edc489834e872f049408e88833061068e1cb85ef206622e40918ec9054a07d422d800f07d262cc0d181f51226301c5ff8bf71e5627ca0d1cf452f4245c47f190ff1c9a068c0f44397854a22cc08e8123072e003c7538e611afe0fac1f2881487d70444c598db12cba268414c8f32872f22cc1f78225062f0e1c53e416f80c605bc18b818516c50c5e0b780630006048c18b838108be3adc990932f1b950c5e08898b311f6003c7948dad1b9a26020b7c0630556000c088816f062e40cc1358397162a27921cbc26b16b2284458489e4862f05bc031800302220c5c08c83970d0e003c1f54687b1d619143d9842a872f05bc031800302220e5c1f5ca8113c90e5e00183170232047c0b780630556003c69698eb16420e5c5ac94170ba23d0c5844397844a340c4d7431782de018c001811130e20c5c6988a970fdd0c5e001816f26622c1c18b80630eb50c5e4078a9d04a2030c31e83f127c105be155816f0bde40cc8d2416f800605bc16993ec82df000c1c383eb101d018e0018063025a227412f406380060c5c08c811f072e11a49fb854b02de147403190c30bee257414b8ffc80c7018c40743978556000c18b8123072e17bc343949d08ba05bc76c854a8d0f40cc2f782a507be3024067862117810f7e8198a44862f000c169839705560c5c16d868707be11a431288b50cdd1a1e1558397062e000c99882db160e2e5c40742db85b61d4a18bc003024a360c18b4621853245c218bc003062e203c10290130c4a2e4c348868f1ce6181c252802b155d0c5e0019871072e17bc81998b3054a0c5a2a8c77511b10e5e5c8800305560e5c40785319f5204b4586938d115261d21cbc2ab00060e5c1698b0c89af30bc60e81af17822c8c572445580961072215c38314f90fae1698a7c872f000c169856514fa4ed41ac869b06f20ef467f854a85570b3c001422194da59dc3c78c58830b2ddc55d417795f22f045f9824520c505ce3ab84f309fa308a0a1c16f1cfe4b02031d0130c4a2e4c14b860706ba361c3c18469207a0f1a01cca7d276a0e0c2e883691a5a583c155400382e600e416a814300c606140018abb21761894298874f0fb6149c023815302ee248c98492670cdd000e135821b0bde40cc1108b15131a257c7a28002844340cc2f7822104db30bc63a8c1d18d6318c3438c3e8443583c69681eb9e8a1b4a0c2c185285e110c5b14185a85e110c10d818518c6597434f895e830b40cc095cd2d02560e5a031c14300c606144c28aba830b3564031c14300720b540b9806304da061410d81b3181220d422a4185801e20d43ad40638072050c16a817300c6110c0c28c7518b230745728bf3185e30240f186eb16050616b07869d001e34b4a1183d1030a0da49b085d10da2210442388490f721c7440281eb04424b0c5f48be113ea2fc20c2cd2d2c1e061415585d7182e30a4629924d18710aae36886d310821bac34287e109322f8a0c2cc2d187a006c571406382864fe4031800f1409018e0a1803905aa089c9fc8225284618840148cad1a061a8c4d7845500c5050e01c82d502e6050c85d83eb0556118c2158cb5030a) (ReplayFast.packedGroup 6 0x1d0a3b6c0030d8a1db431a83b30ab51db600186c50bde50bc102475d800618f434a86c50b1e1d7412f8481130a07d42e880e32c1e18844898f272f411d7634a80030d8a0adc6f9802727f21f8a3add03311721d5e6e384088c7b1b14c46988f0c7a33d225cc4b9078d1d265728c1d01222f02388ca6b088e296a126cc710dce09322fec98d18e21b9c2fe469398e230746318c2f187e4ecc677468d8cc203c443946878c4a0bd4337463398e230bc5728c0918b21b9c4b544d798e21b9c26b4621983a31d45728c0918b206bc4a7460199be331451f8cba8b5315ac31a8ca10b5257120e7cbc1185e31d40e78c088a6730746178c75189a316429986a10dd252822fecc2f00ce30fa2e7c119023e00b22acd48b185d0936638824d1b4a318a299cc4d187e141462c44d586ba1352295c07501891356504860889a330bc5e08ae5183a2e1c631809106da3fb224ec2a517822b9460e81af01223f6a23bc20b270d0c7600791191d4e0c745f9444b854a31c45e08bf3035e13521d4c63d0c76031218ecbdb183a318c61f8c2f18e20ac41b687fa858709ac6988bdb17e630746178c4d18c60b0c63543139ce23a4c7448e31208a3a3a16dc6c10c6a07e438182db3195044e089871082ef31840bb8c1a826f5f3c09b42c38aae11dc35a82b106390aaeb408c6b17e6318c5e08b8718e21a7cad640cf84d6033c63141cf8d42516a0e4cc03223e3002067cc6b183a0614617400380061b0c06785210e0a4a440e79432819f0aac00180cf08960c4c55d80033222033e00198d700060aac0e49739019e4a64a6d852b06760a247d58aba8393033c155800306260b0c0e48aba85870c4c067800f05850c4e15580030d8635cc86e862507520a0c22f866e819f000cc6b800326a6000c73186c305560ea40078c5912e60c440e88633093a2b940fa80cf2152436c79281870626582c701449d801e2fca1d4c6c304090dae2e898b500a22fcc5728c2f18b229b4c9b8c4c863b0db495a42c39d4e31ac5ed8bf318e230bc6268b8717821ad42af86a108ee2032155c2ab0586000c007856b0c6a272cc6942c380060b0c74a800f06390b0e16182ab85560c761528c5917b62fcc57281af18120c8427c81e32fc23c849348f3685870aac161869d180e2fc462b8bd915c61bac26842c38006635c15582c302e60c746e342c385560dac375869d1066210c16183a9089e25d481943a9ab822f5218ed35300050b0e15582c306d61bac34e88331086000c18e82cb0752175c8fb8bd487530ea424e8bc6863b40cc34e836b0dd61bbc3d38833100e0ea45e38c0317fe31f45fb8c0105620c721d4c69d0fa2209c8f9844f17a2111c5e442cb88fe1594c758d5d2bd629f416593f086d763bc5f68be70bae1ba457642c387522eb45658ba917560dac5db42ab92b2000a13ec48104fa34420ebc1d716fe13c45a841d789fe13cc72341a383462d5423c8b5680070b0c00186c1055618cc7d58abb2532536c0eb833b0506149e31583a78bc6590a155c2c305560e9c55d44d5848a45421d3c2ab0586000c26a898d0d8215ac31a89cb139e173c2ef83a70a4e475439845278ad61b04c668df3049e623c013849089ab003c31a89cf0ba2003c2b5842d23aa583cbd084d50dd62fc226ad7a1276e1bac3db8bab17be2fa43c28ace885b2d64204d7a1276e1edc57842ab80061b0412f82aa858f1a54454859285571b041558e99001e1022161c2c3058e000c94c94db03ae0cec061842d0a5e110c18898810a4d10b600182c729b64a649928f690c561b042168a230877178c2e3442d858e000ca6d929903ae0cec0578f58884b2fcc5728c4d15f2061c82142c7884a0b1c161842d088610ea264c8b30ac60e4c1d1443b94f631645ed8bf3187e23cc604442d884a0b1c1618221024650bc26c442580061b041638e9905863874204c1d107bf0a945e08c7117e62b940d78c4d048a061c85c42c780061b04163800305561b0431a98230ad60b0c1cfcbc118ea318c62c8bf3187e2b9434f84f90dd620e441d87d324d660e4626848123aa0e8c60e82bb08120f44c4142c38586003a1b1cc5115ba135461b42db887657f2163c6331f550b0e00186350d8215ac4e585cf139e0b0c1d984ad024624aa161c00f055707e428f86352db60cec14498d0849b15642af8c5c848336146d78d751b6e1d246c64137826e2faa10ec00f2c1a30bcb2586a1001e31c46358bdb085a2fca0f5cc7118d62fcc61f8ae518c631d460e85590c2251cc4cf8c4c83571ea42a941a388ee11d45b3418586da63820bbcc2d187a1d24634416f8dd6309c62e8c611e5e305209bcbe317da2f943a48be081f33904c2e40d983c61e72067c1e31dfd01c60388d330d663542038c6b50d6e3aba034cc59183a2f0461f8c2f15ca318c0ef81368007000c34c80d901f2033c0b780030d2601a406c80f9019e01c400781850a660b2412040718d3201c40b7c3e52fda0e3c55d4071801e01c434f8ea72cee31343b688530ff22fcc61f983915c9033e07c80d90006266c2fb80030576266c0ca80f900d2003c06c82a50bde40cc3d18c09189a1a7c5e0816f019e17f47898299158e061c860416f8006266c03480f9001e302481985ef0572095c0b78111024661c40bb8a9882df1a6425340f981b201a400182b90d2e1a4c30086451c22)))) (q (q (ReplayFast.packedGroup 6 0x27c34a80030d8a0adc11186f52c221886a3d82a7859a275a111c209013e22249fc80cf1c4e1882067c09f0d2a000c36282b70ece033c4aa96ed054e1f04111846917791f0606780030d8a027c34a84c3014e584411287fb019e027c34a82cd2c210e762f492c6854f000c3b3809f0d8a033c4aa82b72dda1bd410486950986029c153848504ea63fc256850306d20e74458821b28f65eac18393f7116a11a43b6831f0dfe07643e089a9114e318c60e8583101249ac512809119be33448598cc4914f229c3d283150da2210440585831ba2024459a48b1873a12b41b48003098663fc13a80cf0dea082404f82a70ece1e34301860f258e17447e288a719b2337c65782ed19a1229e3bb8a20873b027c34a9831019d07ae5188cda819f07ac44e80030ece1b1406742a78ece1a541ce860a83d7000c362809f0d2a130c0538209056e1214c7f819b0c1626d41538003098663fc04f86950412066c30584ad06d209d444e90330bde0a943b3877503d62ebc5dc8bb517761a747a5489d80061b1404f876703a208249fc817711130e749a2449792e6125a439c63530990a9e95082a690db25cc0478e05163e5e8241ac225059a1fee34a82b713ae640c11d47f58fea017431047f58eae18823f2d60b1ec51a4e4b983059b8e5e82111d31b1a75043e3ba87e48217181c6d18a46813f000c111810b056e59f404f822900aa0b34182409f8216027c2538209021e0fe42d3c62b2c590fe6152825a821f000c15b810b0d8a1a6c2b5809f094e08243b385f703a2043c15283df00a21a4a1c2c003056e102c155410f80061d9c15b86c50d36042c2b5809f251a240c26193ef2886169c087845d07f239e41c280a91061042e04f822300060adc362869b0216082c51882290aea011c02680551d761dac37e410b813e088c1048003094e1d0c37a810b03464ddc959874283474cbc1e099388217000c15b86c50d36088c04f84a70fde08243a1876b24b61bd40fa825b0e1e0a8c085814d01c2068a12dc1f512261f9486890e104b643b23b5c76b16ed1fbe00182090ece130cc7f87430dea17dc861878d0d0d1d0e2f79033054a1a4e89591672312096c3f2452780061b14108977b0555068e7ab886f1475027e1118003056e1b1434d81a30ad6027c25394430436155485d869330b2620c0c780c107e50c1615b967d0452011c85d95b5060a059c06a4305856e1b1434d82cd060663142d583ca813f000c15b81a30d8a1a6c1118209094e149c04f86f529b64a6419c82f92fda64b217cc7db0a5e0a8c05b8888813f583c135856b054a1fbcc2c809f1f8a0be418288410e861fd402886d68feb328c4f689ee813f028404f801527b51d0e17c8a752e4a29c2293c003094e0adc362869b034615ac10484c3120663fc3c685270e1b1d9c3f741a38446000c36281a30416129c00186c5056e28c485d82290fb2011c37e86f528f60a9e16697aa8347088c00182b70d8a1a6c3fd925b034661646d5988309be1c020d1c003056e1b1434d8223094e1fec41a874303ea07444b987f50aea00641b080a110de068c153870d07951fd63fd897300061b140e882b70d36088c25388350e8620340fa80170056028443781a3054e5ae497096ed0fea4b02153c2230e86000c25382b70d8a1a6c3fd88350142203437a960f0412174415392c101ce3f14aa28aef15ea594457b42a78ba2000c36282b710920a9cbdc8d3890933f145b0483586b60e5400b85748ff7000c111874327de129c40686f503ea0adc362869b041215cc2b887fb2fda4034123862526be5bfc3a7831f06721d1c47084df0d0e21bc14989c31eae293c40ad52f147920360fa87848ff7000c36287fa8e87088c00182b70d8a1a6c3b384a70e86082c403ca3104521f642ba8047172e1bf23a1c4a70006130c3b38223056e1b1434d93ef31fe033c37a82050f1a496c0a6860331221d0a1fcc45d082a3aec1fc87c92ff51a4e4b9880700ba1a4a403c2f704d65e84a738e908ff72e5c06747ef8d8a07443f787f780ba0f7a3f7c1d11b4e0f7a067c2f72066369c69880ce8fcb2ec45658bb314a63c1c5e047db815a5a82155c00327de0b9c67a426392e6371c155805104c5102e51b977a84c7098c6008bad15a22fdc5fe840b1809088e00182b70d8a1a6c97b85690276000c15b86c50d36159c97b82230b0e1624113878fa5c24b0405880e90f1d088e11180030aee082416b803d83ea244c80b90d121ae00f487047d383ea112c48980512221088e00182b70d8a1a6c25382228f735dec3d1d7a30e051e3eb7683c48447000c26198ff04461bd42f492c70f1b5f2c9c287bb0aa51e0e1e1855284eb4c0caac85528447000c362876703a215941048176807b09d401e82228edb0124916987c82ef25cc0bb83de892f0bdcbd0417782e6125a0b7cae115ca483c56e4137826e05dc37595b902dd043e38181d1021d0826104875d80061b1474c4209a426000c36282b70c7a1a543ae8209248e495405f88e88ebb000c31e86c50eba1db412f81f50f0607e43c2d0330bde244c88841f983f2136cafe47838dea1dac3a786250336085a3b6c0030c7a1b146f9802700561244256876d0f062dc4312962f04091e0e9098003056e18f434a86c51be600ac0138491095a1db4650824f010e50bc1ce82170eb61b1426188db014e) (q (ReplayFast.packedGroup 6 0x27c50b416fa42a095495888ef017e2bf20adc08500d2000c0148125023a0adc04f8950810b033c0018069054a00a4092811d0d8a0adc2f7903302b64cfc3cd808482b717bc09280030d8a0adc24184a30f1d033e001806903ea00a408e86c5056e056c0678b6925ee158c24084a3032205bc16887b313ae02cc002814d1b36222c440889f10ee224c7b5888682df00a408e8003056e056c06792f709464afa0add8b127da648464e40cf8052049408e80030d8a0adc0678ae90fbd033e014811d00061b1415b80cf0d36120c0ad82d10f662cc44eb415b8052000c15b86c5019e1a6c1ac8592819f000c0348029024a047436282b70ad2159c4418e69248602a49608471070e0f1a034c029024a360c0678003056e00a40348b69120604940a1811d098605343b382a50d8a62cc0b7869503460f6c74c82cf05a65a6c50b80a9011e07cc0ad41a380061d9c01482b70d8a130c08e814d00d2240c5b480cf02de0d6434a8125028663fc15281a31d320b3c16989d72d3616d450b8bbd0a92366c445888110ee224c7d188868347000c3b382b700522da426198ff0a3a0fc4afe416fb16604940a182a5023a129499f8831311e02a404781f31cf20ef4167815b8eea056c44040cf80060adc014806916d21d9c092811d25ee0d640c880cf08ca577a067c029023a000c15b806916d21d9c97b8359032211cc0928143098663fc281814d019e5acc16887b30152023c70281f30d3a056c445889f2436224a067c5df00d300a409281430006130cc7f851d023a05343b386c5056e5bb406785ef00d20d641e5406980d2000a067c16f019e62c20b7c0293166000c36284c331fe147415b96ed023a05343b3812502de1a541ac848303223a644da833703460b4495089d683471a041528df51f8a1ddcbd08bbd1c0a1ea20c8d8eb0f6629f20b7c0030d8a0adc34d856510da220a04fc8b30fe9009601180250ae90216c5981110d8a021410a8d0f0fbe1dd46b48968810b1b1434d829715d2334cc8e97a1135501a636282b7059e26ca014c0690052169c034802900061bd404f816f010a0644b5c92b30e1e5f2c4e141918006027c014806902de021436282b72d72117cb7683cc82df1bd434a86c5056e1882042c0690052117c2e8809f0d2a0824c24800319ae02140fa847327de05bc0d18f57163a0da4086ca3b021a2634753855882df1b1405381d505d20bca086c69d0dae21043f0810d09fa1262086ca9f16762a82014c09f0d2a08240868029319a1f4c04f83f9091e043400186c5005207d415b816f054e21bc26e8191031e0ce438485b1060d0a9e1ea810d00061b14104809f00d200a434a98cd054e50bc0fa82b70e32013404d9317015a029c7ab830714c60c7c27c82410c6505be1ea8029054e086c2e88209013e1a54c66816e87f3027c03482a7285e07ac1eac10d041201a4a1783f8854f00a4ade8068805304340fa878500d2027c34a95990052642c4544029813e1a540349599044e043404280030d8a0a9c1ea8029082e026c05780b10fb6643a20bc3832bbd0f561d386952b32089c11280030d8a0adc2488d3b1cd232b41ea80a7136a0cdc2288b7d082d0f5636280bf06722582153c09f0d2a01a4acc822500061b1415b8a51054d0436034809f0d2a08240018767098663fc28e810d319a240c4d8808504460e9e01080250921088e42689330f92154a086c0030ece01a404f8085019e07ac3f78068819f000c36286950986029c41a9598810b50bc034c209013e01a4c67869500061b1404280cf29b64a6431581910672029c111810d03ea583c1d382ab000a086cb138f5710de293c5248a4d00a25baa1d3c62b0875088e0018069019e4a6419c94db0dea027c362848105f201a4067810d80064a6419c862b29b61bd43c683a6819f0214104809f00d2633c00186c5056e043406781f50446589c51890bb0fb20f5443784dd0322063c05680c1067211c438483070b6200141e743d5ac1e2b94120c0511509088e08680cf04120fe2067c20900d2633c00180cf021b000c04f84810fea027c042869500061b1415b84ad021a0b3402a82bc821b12b413a80030d8a027c34a84c3014e0a941048069056e4fbcb4d876d0712255c7bd80a9011e07cc3ba8b5f1101021603488b70446000c0fa8069013e1a5436298092c4e089c08688a9010a0902086c0690446125c00182a53012589c104809f03ea1a5436282b70bbe0f54248810d10de033402e8ae4892f027c7ea80a1090212140ca84830006088c0fa86950d8a04cc3d98241815202cc96080a710de3d5c43b422380d25e4c44e40cf8ece1b140e883df041201a4c6780030ece014424b4069819e088c3ad960f013e1a54104880d309209040348a6c84830144bd086eb0dce0902349c0510d251d6e00184ad29720da4111809f0d2a08243ad9849090225cc2428195019e07d443787c100ba59745568675167a1a7c7b147c18d26208212ec2190f4103368c4903922ce433c8888ff510de033412e8af315d51d6e111809f0902033c3ad4223819e000c04f86950d8a0adc11183a3091e583c3e087fb044a089c454895b296a5e84c8b47fb8f82027c34a96108f83033c04f869500060adc36282230746583c3e088a9011e645cc758a848f83000c152809f0d2a0adc36282230746033c104825a8447) (ReplayFast.packedGroup 6 0x47b4043810f0d0e0a4c13580d516b254bc6b097a0810f0adca6a8573142d00f601982d3007a00a41cd98d7101a00f4019808700520e6c0d188cd0195068e01e80290736021c0198a0b2662095c2e88106810f647c014403d800600a496b8003005200cc15b877f007a074c81985ef054a047409288d7010e05be0418550820f10b41ef40cb94164cc412b81a28127024c651403d8052000c36282cb021d00ce034800300521b1415b803d00664b5c0838a31027605bc23b8201063e18cc02880ca84031b1485e84bb060d05be001802921760cd437a82012026189446587608277000c5ae8028820f00a4001803d066a4b5c0c9803300d2081405494b52f9607cc1ce8107114a26444ea88d113ee64dc5014107810621bc070c08f117a231c46086a70e2903567428d3116b2487a049c10719a100ce014803d0a52000c37a833500d21b1415b98d700662d740218093199e03542e8808f2566232c06280e11f5d03564b98b5901963a4422f841506d204c2065cb5912e65e82049c03d00064fbc01498d716ba07d419a81930a521bd43629013201a091c34380c5063e0ba414989c301c22d6c0fa8092808700a4100875d07ea389c0218a6c806700f42ae803281273d5c43788148067000c014803d31ae0adcbad80330ba2023c2ca858f01aa200a021c76903ea193480b90e1221227c409d8115048a2bea019c0290006635c01e8b5d03ea0cd40c993ef00860ba4b0885e9270216541da8032808700f400186f512f200a45ae81f5066a635c0c985e9008644ac7fa90cf22ce44448de886f0196024a083cc93197605bc53a403d800601a4014803d0436041c81992d716ba0162083c03d000600a4115810721ea3ac2115c003005200f410280b731d627ac115405980b22d644f1422b800607d43ae803d054a01a40148b59040a022404784091465081615b890d01aa217a01ec00300d200a4c6b803d03a740cc5ae819196b2102445c403d8052000c16b8577032200f4acc41918aee000c01482d7032200f62b2839b0eba00f20d1ce2707bd0646014800331ae4fbc15286c5056e5e6c2c9858f097652e42e883bd07661314183937d0dfe066c19b8217309a25cc42440d58d8a64940a3819306720c1a042d3990cd501a69f8802980520b4c00180690dea00a406a9331010a08ec0bbc5e30c561c4cab740858052000c03486c5056e021494c833902ed02160c8802901aa000c03486c5010a117c2ae876b0b6e014c22a408580060adc362802901aa4cc4042819100d2068c0e9900d30920ce434a82cf015626ca0e9c029160e3be400186f50d8a0adc2db8ac9008a5bfc12d96ed054603bc1e341a38052000c36282b70346074c4eb41a3859e00a20b7d81715f504ee6bc83d91b3d035600180690dea00a436282b7023a049409d82cf06f656d406a92130672059c0b781a329b6104417c41a380060adc362812506f60b3c37a89b304761dac24084a30046577c4658719163905be00182b70d8a0dec861802d04260e8cc2485f6827700a4092811d000601a436282b702761f7c0b794db25322da419c81a3046a285c92180a91eb214ba0b7c02900060adc362806902761f7c08e86f5034608ec10884a3168e0814115831f02dd094e331868c84570adc16780d4840b1b1415b89552dda41020d1c003056e1b14014811d059e5eaa0b7c9730d26597455686750f8e1a7c3f28c0882b7097434d413b824a0474574820480d300a41698068813f11441e6406980061b140148069013e04ec0ad82b702de494c0d187550482112a0d1c15b0276027c01480690006130c9f581a3098608dc9988b070d8a18547d49875328a16e42d885c1318221341e441a38052000c26193eb02760adc3628069013e05bc0d1815b24a608220b7cb070ad655f4ad3415b80060adc362802900d24cc404f813b02b605bc152825b0323000c0c88028841309ac1ef805112e1056e583957d246a16a209dc13b013e01a40148111054a62cc90998cf02b6000c15b86c5013e04ec90998cf005201a4583822b246a1a6c97b85c30b563be41e58143808a050a0d1c563128e164a09dc003013e00a4034933102221b1415b82a531660214c67815b0d8a4cc4386808584a24954042409f80520b4c001802900d24cc409d8003054a00a40349331013e095c0c8825a813f027c001802900d24cc458386c5056e55f46f992350d3615943a141918d8a0adc2618177815616ea0b7d7af04a602160428306821f15944a38a7c813f000c0148069266204ec01498b300060a9403481110d8a0adc04f810301fe03f4183988d021e05dc12f815bac1e3f141208600821f000c3628029013e040c15b80fd060e623408098b3054a01a42b285ef2066043a04fc029316601a404f85ef206612742fa8136819f37cc12b409f800600a4034812700a60a949988b070322095c12d84c30ece063c0bb4085817e02aa034c029024a000c36282b7019e027c3cd869500d20b4415e406980061b1415b8029010a2da404f841100d205bc3cd84a30d2a5a6cbf78a1680d3000c0148069019e021404f879b0d2a633490982b70d8a04742518b690c6a3afc2ad83b7083a4aa40a68307063e17442088a0b03ea244c1cf90af0f4a31f204fc003056e00a40428b6900d21b140ad869509020b6c0b7809f046a5a6c16889d6813f))) (q (ReplayFast.packedGroup 6 0x2d411985ce80d7583c23982a5257208ec011806b12c2059c0bf81d90e6e2dbc2818e450ab23f144178bb680d70a9458c860f075203c40ec8fc5177e2edc0f28bae8087084c44180b5047500ce014803300860b4c81985ef00061b1415b8309060605940aa82d7054a44ac8c491431f06034c035404380061b1415b802906120c0c0198165023e0afc070853101c6086c1128e690216010c39381b28217089400186c5056e161c2c58105078e02a405b990b08e1038e07080290066047c00183090d8a0afc0718d6f0b1d038e0018029061200cc36282b70606038429882a502c6059408f81230222062c15f818f05fe0cdc071810b2aa6642c2288b1c8217000c36282b700520c2417f833704aa0da42c283830d360864b0780f31312505447b40e3b1d629f459780e3077a62cc07880c507520fb410b40e1800600a418486c5056e0c0c0198165023e048c15f80e1044a01a473483cb005200cc08f800306121b1415f82b701c20894734812300d20bfc19b830302ca062c2c3869b078e010c1d387a908a2042a070c00300520c2415286c5056e0c0c0198165023e048c08882ff066e0afc3f186950aca220c2b38569311e25cc041808f00b239a42c283c72bbe111470289c711361a7442988390fce1c744a080cb93c250ec4e9403380060adc014830903161b1415f818f05fe0cdc49d8033019617bc51880e1021a04ec0b783e12dda06d402380550df906d61148023018a064603a809e82df40cc2f7821b2c4e343cb078cb10b0104ee001802906121b1415b82ff03160afc0c7893b0066032c070810d066e491c54a960f053609b2086c3371892045c7d4851481c300a4001893b019628c42f7803306120adc36282ff066e491c15f8491267e11dc023805509aa0f2a065c00300520c2415b82a512761b1417f8337248e062c15f818f044a089c02180cb18920384066810791060412066c083011e484406640e18006032c15b86c500520c2415f893b044a089c0218c490066062c0c78587020a2624908892701061dc407040cb80060adc362802906120afc49d8225044e010c734803305fe0cdc0c5830300d2041c2c380cb0d3612441d38cad02161144c3b410b9c4e14ca083c9731276089c11281b51106023cbf78e051136271c34e88390e3a0f2c1e29239088a25044d240cb80061b1415b85870d360e9c31840698b1234ea021d8eb06e500ce014800312761b1415b8033074603242c494088067000c014893b17364fe481985ef000600a418482b712760a9436282ff066e491c0c582bf031e00f401987010fb6026c0fb80cc8067000c0148309056e062c36282ff066e24ec9fc8033007a40cc2f782a5248e0afc0c7864701621cdc04d80cc807b08a401186c50c6100ce014800312764fe4114820d0d8a0c2415b84eb05fe0cdc92382bf285e291a014c03302ee00a400192d7019604ec019803d00d2484cc678a0b0085032e00182a5007a484c0348033046a00a415b8e5d29aa285c08685ab00b101a6014800325ae01a4065813b005200cc01e9213319e042c85d8195020d042e01e9213000601a4019823500520e141558487091618d40ca8b5d0085032e0348003007a00cc01482b725ee121c909887312e6032c43580a90166023c0f989a502162d647b795bd0c1e381444d869d10562362085d1ed26de14642e081670989032e15585b1272100f60148033021600f2021cb5904820f7a01ec0290066010c086800331ae00f406586c521760654bdb8208821b000c36282b7151611fcbc7933e821718aca7e410787560dac0834043806605dc0218003005200cc01e98d70d8a0744065875d0411032e2b5863531a5010e00180291cc600cc15b94d50ade11fc3c58e5d0d8a08540348a1721ea5f2c02c85e30085024e7e288d880874d4c0214059811e05ba021c08f0eae381201ec033198e00a2019c02900061b14019803d0086086c103947b25425dec05a80bf0dea4dbc9ce85210326024c819805881270adc486885f028e4b34c924043800600f401992b900521b1415b8093066a1bd429494df047602a410993310422534cc2482ab27de11ccae682eb05ce4dbc17984bd0086232c7d784150e320da420985d103ea3d5c0864093819600f401992b900520a942f7903302160444998823b2f465dec057936f273a4b24290877516b2024c58d871e8217032c8198003007a00cc014852727de121c173936f0321032e001803301961bd406ad75b0475032e001803d006600a436280cb26621ee2065d2b900061b1429382ab27de1a54243848909160a3c17395990216258201ec0330052000c36282b729aa11fc109840b0f4500ce01982d3006603549988b070196000c01e80290d8a0adc0e985b70aea004c022805300965e6c100820503ea08ac26683ce84570cd43628253099a12e43804205805232f401e41d381aa00cc01e800300521b1415b82cf0606051c0938053034717a42ca40d581aa000c36280cb007a00a423f98d70a520adca6a95c71cc61bd401982cf05fe0c7c0d1829305464bccb5584a506d2098a0d1c02926a6000c36282b7059e0bfc0148e6303ea11fca6a8529066a62cc25281a306b6008c2ba41a38dea03142668671078203c206ac9450079032e0018029007a1bd419a80330d8a0adc3bf9013201a091c312981f063e) (q (ReplayFast.packedGroup 6 0x16633083c6804b000c36282b7006600a4184818b0dea013449d80770606058c0b293f705f24de4b7687010c4a0464091811106b634ec77c8025013e17444b98b590e3e17f2026c05900060adc019804d0d8a00a418486f528f60afc0c582d3031e491c11385e90e525f2c066405980060adc01986c500520c2437a818b11225f2c1ce404d8066000c01486f501aa000c49d811902463f3c18486c5056e01644c298df009a01a644182190209016600186c5056e1f8c44185691c1a013604197cb012500ce0148033009a000c7618141046a0c2403480591f4e08a202cc003056e00cc014804d1d86484c034991104d60a940a08059046a397449d81110b9e635cc8e8b5910a61f9c39e847301063f1424d893680d3000c15b803300520134761814100b20c2497b9809000a21ac908986880b347b428c8650809b0164001802906121b1404c809d000a013498b811f00aa05f41e5816712ce1c0a026c059013a00149098003006608d43628029009a01a412482b725ee089c648887308e6023c4c49211016a0444068990b2c1d02d61848180813b016404e8003056e00a418486c50066026465082ff24920134034824904361d54722844b00a2329c45d8362813b000c15b80290612062c36282bf031e00cc04c82ff00b2013497b85631152171c04486ff09cd026607080590066000c0148309013200142d880f28133000c0148309056e02740c5805901c642ec0c786c500660134034824905fe0cdc05a98cf01321a540768073077601d411495c5004627a2076c3090ba2086c0c081d926561cdc0fb80ed083a583c5b78503089619cc40088410a821b4433e867b0d52369474f40998d364cfc27297ed30b2149404c80c4813b000c15b80290612062c02c80e32176063c2e886c500660134034824904360da402a83b3262e03c411495432cde0bfc0fc860f0dfe139c1e8809d05b20a844e4409d8896391404e4069824603242649408809b01641698059009a0014019800300520adc0858a37027607ac026803300060adc01480590d8a0c24086813b165201a209dd3f917364c5a086c059009a00140018033005216c4169810b861203ce67a816702f903c615b92f7267d013602680e185a60162026c00300520c2436282bf00b200cc15b80e101e601a45188491009a004c99f404d80060adc019802906121b1415f80f300b203840348a31092259f4650897304362544447804d2bbe05cc26b805101e2268c1b140f18066000c0148309056e1b1417f833701e101a62b180690b1903ce02c80f30046004c9fc822881e7000c0148309056e016401980e1194225cc36282ff066e491c15f818b0326086c5c780f1285e12b41b487f7018d03c6946895c81c301640198003056e0384078802300260e9c97b822881e300cc00182b700520c24b1d86c505fe0afc070835f12e6174402c80e31462124450f967d12a22d64447804d1346577c1b1867481c7177c01940e180b200cc07080230026177c11440e1800600a402c84eb0ba21b1410d8033154e287ca1782db095a25cc1b480c79b8e208404ed24106c501660198003005224ec7e78119054a027406382352426038402c89de81c3000c01482b700663f3c49d81230232027415280c7046a0d2c909824902221b142e885ab0b62041434d8701141a020c4c4847301a2583c20d83bd083103464e696470da61aa44e240c7800600a4184893b02323f3c36282b705fe02d406380cb8106024a063c2b71146225410c80f2816b4ac40fc863c813b000c15b8029061200cc7e7893b024604640c586c5013a08d411b80b50196034445185cf1a76031c1b083670c7e0382068c0b7074e14bc2058700819700a4001893b02460c2404e9213056e00ccc04818b27d61b142d598cd041102d60018029013a484c019893b02460a9405a8059005200cc001809d251a08dc4ae40b580061b1415b85ab0d360e9c50f409d80060adc014830900663f3c49d81230232602408886c505fe58ec19b816306be09544b9809d16b2112c73a867f0d52591c610409d866e095415286c50a9a154c37f8445013a0164068409d92e609ac2e88a1f293a226c4e3885310721f9c38e80cb23e62362035c71925be61a2019c00300520c2401999112faa3b0c36282b7028226cc7a7821322b224ec0888fcd063e215c243847304264ae41a995990b2622241b483c1076625cc1d298692b962d640ec850300d60c4c35095b080d71a7441d8853102e1f9c24f9283129100ce001803300d64a84103809c80d701ac2f7803300060adc014830903161b1449d93eb00ee02d41f283e101a65bb4a6f80a9032102d60018029006601dc3b3830900d624ec09182b703164fac95c86c501c6616434d84730169038e0358029000624ec36282b702463c14019830902323f3c2f792b903162c64147977b12ce18ec01180e18a560f2a05ac2a5022240cc2f798b32c1e1dd405a829b162e343ca6b9647196d02d648788c280ef24ec09186c500ee059c381977b0842084203bc309056e01dc4d984212f4501ae0198003056e00a4184818b0d8a01ac950822528f6089c03b977b016a030c09e87090f66220c1ff848d0d3501ae0018029061200cc15b818b0d8a24ec7e781230232010c34d95990fc6164c24698b306d2034c2c7915907820ef4298806a81a7) (ReplayFast.packedGroup 6 0x15ac33588bf2c3e04fa01ec5d918ed008e16a83110032110c011402b81222cf2011c013067a608401581d71306129c348803d0046136201ec2a5035e3cdc90f8e031c4637dcbaf8dd68057004c0f6800f301200ac4ee87592a3a008a015c1ed094e1a44241800f004615ac34e98210da61f442e8886308720fc49ca860b0c1e090c37b802998ee302c5ee8bf51ee22f0a011cb4d0996629a00cc02900261b34011802b00320114019c01303da04442fa868480632be4839401980261b340118029067a00cc007898300625d6c083801900a60b1c736403380261b3401180290056043c3a98a7d276a047c1de810700d24aec12781792a7e045c28a402b824a0e8c14b87de8053008c00982d5005200ac13580331b820c7400780712c1a260c01e8c088067008c16a8029005600cc022d60d0e6100f64dc8c788067004c01182d5005200ac0198045007a028438c955911c2005c46483c6809b1bac5fa403d80460b540148013067a00ac01981ed007a00e64cb80eb11aa0c6c01c897f06da384a022c1ed067a0da4a5c8039007b325401e960f1b9100f664a8469119e152c2e885032a1634743694039932e03ac39188d51bba4aaa019c0332c1a0562019d0330bde09ac19e81ed0da221040198f490fa23c6468e40339bba04da015c02305aa00a40158abb00260cf41938a7d06d23ad464a92bb2c1e00e40e7402b8046004c19e802b001e260c3b78031854a190c0d7803122f500ae00982d50d9a159434d876f0aca004c0b5851109b6551a014c4430621008e02680290056008c08880130d9a0cf4019803d008a047c6f897c0809b008c0918029005601340078ba0809b004c091804d024a1b3414b869b09060d643c785d100ae4b041e180e70cde183c18886fb07d5015e93d86051dc6016201ec52d067a003c4c181211e8e2792015c0290046004c366802b006600f408f880f008b0a5c03b403d8026049c234804500a62db2019c013304240cc0b98161058500ae009802900461b340918125005600cc34d82971d0100ce00983590ef900ae091812500261b342f7880f052e1a6c24183590f1d00a601180130d9a00a409288830a2e164a011c19500261b3416a8311005600f40118063095a0c7403582970ae201cc26a80572ab20f1a011c02b00261b340198023055100ce0158d59006500f601582d50622065400986cd007a013403184ad063a01dc14b8073052e17fc470805680c70cf4a5c80632cee260c0cf4063b042371cbc0404da06604ac6e38158807b00ac00986cd006604cc026403385aa004c36681c10266008a015c2d5006600ac031803d101e004c18886cd00d615c44ff93f708d207bc2a5862930ae1822035c69b2f66182a01ec0330056018c16a8311094e12b434a803d02a601b40f88c8b101d00ce00986cd0056018c035803300ea01de34d8491084232b46cb407580d615cc2ff97c30c0500ce16a8311094e12b434a803280d74854be48602806700f40a9806d03e200cc314827f0c05018e009903300c60bdc0ac81ed0d05018e81985ef00266084256827506d212740e481ed169606244ee404d80465d6c12b403d83de24d40ea806c8067054c036926703e2189c062402b80261b349fc802980460872012c0ad2db1008e2b287e2802700cc0bb80290006004c019852902823b0c18486f5056e062c3628f4f2faa4ae4a6f89b3042624ec24398490046119c0358fae8047000c01483090066004cc888ec30a523d3cbea82b702821b144d9893b00464ae41099849090e333c50d975b0222005c0508f0509a22d644b980510e3d004e0198177000600cc37a82b700520c240c586c500265bfc012947b05fe00ac2e8808f018a133403a96ca8057009400186c5009a018c00987670192086c01e802b30be1bb432486a7194d018e00180290066004c026802521761b1415b83090dea062c80980630d0e0b4c0239267030100f64c6824c805726fc4e497a0804b000c36282b70066004cb7f96ed0dea00a4184818b0106537c012807508da0f1a012c02900060adc184818b00661bd436280132dfe020ca6f893b02460134b76823b004600ac77c81910ba20da410884731f9e0464031825f022200f40148003056e0c240c580330dea1b1400996ff0106537c49d8123009a5bb411d802300563be40c885d108da3f3c08c806304be009414986632ad201da012c1110cde183c0124083800600a418486c5056e00cc0098fcf1276046403198df2dfe5bb417f830302ca020c1e583c7099a199c06540838052000c49d86c5056e0c24181816505fe0c7c01980131f9e046403198df03164fac12f804d02460444b7f835b1df2117c4fe96cb0b9e1744a7784e50dfe19bc14985fd00ef54bc5208b33062a1b4a031c62514fe1d3c30284db0d350096012864905b22724a6b85cd108100f64c68ea70262591c741402580c65e82009c04d0066000c01486c5056e009485d8a31002600f4248869b041611dc5bb8806807b00a4019804d004a004c00186c5056e0c2437a92470316048c253869530920be4256870126f20154ae682290046031403a84ad00aa08a4011836912e6086c0c09267265621d4b5586710ba2031a009c0030dea0c8c009803c804b000c01986f5056e00a4184818b0d8a24ec03b830302c605949fb82f90e024de4b7680250796))))) (q (q (q (ReplayFast.packedGroup 6 0x46415b94d50ae2168c043411f805600c46c08019023301743678013023100663678013067a00c40158997003224fcbe59908823356246324117ab1233a2087c8692b91042e3728bee820f265c5938db481a3616c5ca40779f9a03441468ec280571b3c009807715a6307c083802b127a01dc02e8bf717c227e40ee8a5a810f021c9f84107820e583c367801300ee00ac02e9589183d041e03b802b020e1b3c009805d006638cc68e8d7b0dd61b4cae9815f2cc238f47db8a9a820f01dc56940f78c1e180a03bc07701ee13fc367801315ce00ac02e92eb1082202c27884ff056e2b64005911f0afa15541d186c91a9103de03b802b0d9e004c02e80d506d24decac4942530425d7436940ed8cbe1004a3240778d9e004c015805d01da583cac4807681db00ac07680f709fe13c427d8b5681ef1b3c009802b00ba03ceac480d506da30c2076c6cf002617d402e958901aa0db46c586eb0da61aa43538e671d160eac50c40cb8ad62212015c00f00562fdc5e488f101da17442ec85d51836305c065956f0072303c60f8e29182503b60158bc90d562fdc368884b0f6e21043cf8ad30d9e000c60f95892976067441e8be0805700ac2ec85d501d903c604785d1151a301c065803917f655bc5ff97770dca302a076c00f00da00c402980ec80db17d46e384ff09e23524079827d15b1014e2e885f10d9e000c07886ab01e6042c083810d125224b42d98c5b019601b407b8053088629ba086c69d2c0e078c480890501c1042e63b891d12320382083c0f9007216ca07cc6ab0d3a581c19589b681e72b8c56f8ae70072032c3728adb2eee2b5a078cb4917ba2f5401c86e501962f44bbb8bcc81db003c3678a8d180e000c065803918162fec5ff80e38dca5dda015c6cf005617d427f84f1159a2b6400186ab15ce2b3c67d86d080571b3cac480030055038634e86e52c0e0cac90f81db03c2015c4278273085e0f5a06ac69d056a19f433d949481a7216427d986081a302d47d640cd915e2d12065c5e31eb9031e276851a818b10f453b40b5b016004a050c6af0d95027e37582dc813b1a7c7a540998d4206f2049c3c11685020e061863880ef30c439a8c5a807b00f463240759dc22e942df8dc480e3077c0d64069a84a1df2031c8b30902221202bc69d0d4a5222026c4f728350116ac4804d2f41010e24586c32ec657aa01ac3e923aa551c6af84372a6d00c6c0486cf002600d46e0804500ae00c434e80631276010c2c795990b2617d41bc83c10fa201d4420954f0da1018e01a8057006201a40d1806300e101ce5348a5314ce29ac9068a5680d300d402b8031070601a40384035808a1b3c0098057006215dc34e98eb0aca29f49da92bb2b320de41e085f5297201cc0aa893b0b9e07f4ac4803480eb0c247618fcd30d2034cbb24035854a302c5e18ae717ea31dc60f86eb0532024413480351ea101ce02b85652b3217d4018958900e31b3c0098c3115ce2fd453786eb02bd010e2b48567061224ec7e781190b9e010c3c340698d4a1b3c0098dc10bea1b4a031c6cf0026370434e92eb10821f440b987250081015e1c392bf070e4dec022893d070e546c092811d0d9e004c2c982b70d1e220c02180b331fa5392022c6cf00460064215800e804763ac00740198032008c009804530b617d45ba991126f60da488f8e2b1a910116007869d1786302c5738c1f17ba2fd427f86ab06421bac369945b0ba216cc7ae8c76806317449da8050804700c4011800f0bea4ed42e895888063004c0118d1d001e4ed42e8802b97ea1bac2278bdc80470c5c0074019804600ac022802300320aec34c8013301a260c19e814f062200c2015c0130046018cb0680570032363c4c1833d04960a940d7802b1e6e487c193881f1c41018e00c86970726164a02bc0230053004c63c40238032008c00480290026014c03185d10bea1b94007801303da1a7434b80572912183cca082870c0d018e0098023001200cc029cc3118ca2b9c60f87eb188100e631185e32c3900a6014801300661744c4c8039119e583a01cc6e52f0100ce2fa95888053004c01c85b31a3a0cf40f686d305823d02004c00900321a6407c40098026008c029801905920c4472080088047006415d82b9001e200c53e4019804600a4022801300320054050802900465834125833d130600acb0885650ede2aea015c2a5035e3cdc90f8fd7194600ac6eb40298046004c03140238032009c08e848505aa046c1884019803200a401198090089008e01480330045014e18880530bea616a029c33d03da347402b8dfe8053008cc5980130246053c034802918f22fcc125833d0622260c7ef90731e7e61fc029809109fe321431b883a80a7293c4168b0e805300a400c8053001d00a600c802300d20494451802908b6120409198b30b2e004c19e8311054a003c1f78cb303fa3a8410c9649178a465489891251fbe45b413d821f046100a600c802300d2120409288a30026003c1f78ea10432090c01440698032008c091814f032a01a2036c6231f56629c14384cb0b9101ae57384f3189d01a609180130622109400798b300a607b4188833d30420a9403497bf0eee5a92034c1ed304234f4b5240238032004c0119809008a018e2fa81ed2d4a0166372804c80af265c39188d51d6a574c1b686e50dd635ea029c5e30c46) (q (ReplayFast.packedGroup 6 0xcea0b7c0f5199905ae1b081cc82cf0f1c2a5843f2dd905965e29790827304e4613416397662fec14c8c3c82c31ae4948415f947613f452e41598d3e1a84613415389fa4b420a0d86730de49c206cca5514b2295c51d80d914c504fe21b864a827b0d641e3413bb20e28a209ccc0114ca2b745f598171889045e5dc829918c1041e5358a530532296207cc2b70d7e041c07c82b7022d00662838018803b1b9400e41378dd22422099c1390f420dfc25240ed88ba152c30f90ab01da14da098d5bd08ba61e41c18ab48257142429f94371d19049e1be83911089047e314866882371a7cc1e4119985a312c5718c07302e2fc2083c2b7020e045e16a90bb021f5eac950947b0602043605f814c81f303e408e942104225eaa083d33101f303e4bd189d92f5503e618082ff1e2e02aa079cf91203a098480f40ed81620f8c229953681c718746a640e189f60612066c6171a99031ea47842880eb2094b62406b8dca2182034c2f12c7d014e3728617293100f635986170a123532019c8af006500d651d84f314c100ce06680c71ba500ae3d0811a80170ef4252400380161b3c2bb800f0be2000c029802b0bb2175401e8b49180e246448e8ae30066312c27980e080671b3c2bb90330ad600f42ec8b4902162fc2015c6cf000600ac01a80ed006500d6367800300561a7cc1080350d561b44420806b0fa100d601586cf00062f72019c6cf0006014c36888470e3a21043cf800b001e00d42b591d50c1e00ac01980f3181500ce6ab8d0b2d8a321a015c03325d6212c3db88410d4a003c01a856b00164d54367800300a61a7c3228069005656245928d3d1b720e3ca8588a112c65d9c27997131b3901a601992eb10821a94029958900d2038c2d29713175100ce975883f23fe003c01a856b0d9e000c00591d50066183c2408487106e3ad439183692c7e494422e8930806b1b3c001803500a65aa4368884b0f6e21043cf800f00161a7c6058bdd01f2608403a86d31526368207cc6d110821e7c079c59117e9038e367800315fe0c9408340698d3e340467285bf160100d603486e50d9e000c02996a90da22104005810d0dca5aa400780350d2a4f7c281950b126225bc57f40698016117407186cf00065aa4368883f23fe01a41959579278e4f22034c0e300d21b3c00180532d521b4442587b7107e47fc423871d2b12169469e8cfd2b1e3202071c0690dca1b3c00180532d5215dc2f78bc7054a1b4441f91ff001e0cf43698d3d01f203cc8bc84f32da23802034c00b0d9e000c029800f281a00d434a93df0a06542c22e942724a20da475a405380a6002c0349931001d01a62ea85d10d9e000c0058577151a16cc5ea845f1bf1014e005800f326201a436780032d521b44420805301c62e3408740e380d21b3c00196a90da2212c3db883f23fe002c22f8053022e26f403480e2822f1b9436780032d521b444209671303901a636780032d521b444208053001601a4c10811710e2607208bc00b0d9e000c03496a90da2212c3db883f23fe117c0298117137a346cac441178d9e000cc1096a90da22104280981c821f6084c0e410d81a2607206ad1b10b4244e2029c00f00160fa4c53845f00a6002c007925106d21b3c00194272d521b4441f91ff021a043c0788c310caa0352087c00b284e2ccc06a410d884e0352071c6cf00062f745e880e31599042e2c891d50f4e183c08740f38d561b4441f91ff167e2c4c0798b36820f608467c8ced0d4a38ba07ccca51912327c079c56b005503c6ae48f0d2af101b60368c4a81db1aac5ee40e389f25622034c38100d1036e06d922481a311ec27c967280db0c645f8405388c60fa420c9251328654dc06f8e7c80731204019d1d527be183ca3a402ba5d621043cf833f22365dc2005c6cf0aee000c015800b006617642ea8051183e2f245698dc70be204345fb40338d9e15dc001802b0016307c6e39588805700ac00580090436371cc2f40198a122d9a005c019001601442ec85d5183600e460b400b80321b3c0098c1f0012086c019985f0d9e004c35292eb1082202c029800b06e21ddc5a7847d06565c4a005c21b0016160a029c4b301a6234c6ee971280670064004821b1eea003c3678013006634645a9844f0b7a13cc9718e491cae595c5a040338012086c97595891082202c2c182d306d22b4c01984f32812304200cc019005717642ea800f01e201b402940198012589c36780130032086c068802b30be13fc6938e971bb21aac0f480ec80571b3c009821b0d4a4bac420880b0b060da425682d10055034636780130bea03ca00cc0092c4e1b3c009821b00320b3416993f103da00ae19e985f0da213fc4208aff10163f7c20285828033003c36780130012086c971803904ce03ca004c03100563054018802b0012392c08c802b0062002472586cf0026006434e80e301a2616c0838ee881c737bc70380e31c2d0026018802b16ea002402e803100561b3c00980192b123aac354810b0da500263678019005600c407c8d810b46002207cc0310d9e00ac009810b006200ac00c811f0d9e004c07c95d3022e023c0048c26822f1b3c009810b022d03e607c8eaa823f00c40158c0081f303e4695408787a2090c30540198032021c018802b001e04644ee85471c95021e01580311b02006408c800e803300ac0188019023e) (ReplayFast.packedGroup 6 0x17460381dd13f22fc20fbc6e515c6045427e93d510821f84250836903ee607463041f795c613f43f88278834f069c0ee8ae2834f07dc62b81a7185a2fc4116899d0a0e312a0fbcd0d03ee312c0fc8c3d0d622b8c0fe8c2d0daa038463a41fd85ae1ff20fdc9ad0d165c720fbc1f7187a07e619594bb0f621e64b2f8bf083ef3d6c0c1879d17e1069e19586b10926315c3aa81e7001a50e461e85071896121c571811529761ebc3da875f100a069a0f9c7e90f6e52ea0e0d6fd18365b7463086bd05ae038463b950924565c042e88c690aae0c3c53581f1189613c44978ae3038230b20f8ca6b025a1484a62994b2aaa315c0fa8ae3185a052c1db81152afd038699696dd2dfa318434f86bd0dca0b5c18781f118ae1b6c49792970ba230b463481f32af2140cace80e1183507ceb7e929718d21af436d85d12dba3184431880b28c2306c22e899283e30b5c0f896ad15c507c628185071896121cca597b509c905ee3e89283104e05ea026c4470099036e97588470e3a185c41b959102c25a444b780da8387017497540db8386108c13880da83df0ab485940758d6a185c195807483db06f404341eb8da2210442387890e3a47ac0fd96c4810f359c04387d483cb0e343d0834083af0ccc94940eda6a603b2078c29917b206bc00781e501e206bc27d958903ad079614c81af03ca306c0eb84fb30b507962e8800f000664bc02a40f1983603c40ebc01318ed03c635586d1107e47fcac480f109de312a0e2c299181506ee98681a3037506e6a5e884a82c3185c2eb9692825b04b43b3816081172ec40458a5c82c3144c0b084e709c60714348929082c3144c0b0962b00250586289843d03ae06e40568161002506e67d4851303721cbc3c0987483af144cc0a801283ab1594c1841d3870e1fc20e8c6ef28361edc2229755069d073e2a4944a839307249fb410f8d221a64242810e839b5ef42c741c98bd260142a488c52f9619c20e0c1151ced03b6a1380ec837b0da43f841b582e63d6c3aa41a383464c32053c55f0c3a029a0d9c5d72b11029e12282b1014d06b6bc58306804f00840138a1c8347185c3098c66833f289c296419da456004a0cdc12f1601065634f883a83271ae4b1593590e05064635a832b0c2e540a041c3e90105063e3d98030831b0c2c2f286dc83130624559418b8f96237c1ff417b863e1c1438185030c1e49e41a2865c82af1b94b2a41478b620a3ca3d411f8a125784b1f40f39f1e567422e8ed88117022c0798d5a822f133c29640e782220764094817a80bf048c02f84a681b30b3401840a78666452a044c0512d9901be258909c80bf1a44a094055822e300201fc08900be570c01f83f707e202c4060811e807f017c33895c3014e00fc04480e72a7213840a3806f2cca158c02a8885254a5f141f9843d140d01be0a380e700de1c3cae1815709ba060c9f580d882af4d84bdc83f281b31624a3680a72b865ee41f9874b2f8e0a1493382cd02f63d5406c406f89ba520c037414780be163ca74866881cf051c2c7808901ce22a42724147ab861a542b296bd09c9039e26f819b19ee029c02f803f011219a43a094e90b1a0d5c02a889905a61ecc15197e509820a42053c089119d017e044843101ce15949da93611d660d5c02a805f1152226202fc0e70aca4d849da805f044a1a442188eb301122234272818d014d039eafd840f2d11017e02f85650112029e45f82f480bf10c49b08eb3276a15940cd803f017e0754291805f0cd6188c05380e702270b3437140e780aa0d5c0448b10814f02fca3d806f859a0bf2030cc0917e60c9463c405fa76a159433292470c0d00fe01f900d0d72004a01fc03f06ae0d942c685e7002500fe1f996bd087a1c1a017c28f312228dc2d882e3074100160aa932f2322062c0178113000a0b5c0ab912705d6064489b4005822605540c783c301ce062c8c8932f008e001496083bb02ae46ac8db9137015202b417282ef00be051c34a80a700c207f4816803f00dd051e0aa818f008e4b040c591910226055c17782e50152064c0a3869b2e22161c51841938226063c0aa80472582062c8c8815705de0b94056814d004e4d02089d19102260b44893419184de54543bc877b0e561e447f380d704c24c7c0ee829c8227063c1dd81550786039c0178113265e46bc7f391ab236e100c01d80d7012e46ac39987dd0e5a1ef43e18351151211341ba85970c9e5d420c7c0e70316044c0aa819101d24b0402391ab237a063c8934191a36e00bc0c58113237a1114149865700ba19c463a40e7877e062c08980e700ba076460481e70aa63162073c3c1237900be0aa802f00924b040739174805f062c8c8811302aa45d49b280e726464b0489391ab005e46dc1e1818f237900be8d591910316055c1759137224e07fc02f802f022605549978191237a0eec816806f9fce01ec201806f0e5a54820c8c5d1031f01742bd859518c5062e8c897170227245c0aa81130db63e3c35f814f0286055a089c91703b21e0a037c7bd235646bc0378351022506260aa8a4b14f2077c704414f82a2053c056936282af42140ab902c82df1aec2ee86da81eb05bc07a8eaa830b116408f40578dca015a0c0c0510d4a1b4a041d3450106491a0bfc50909ea11d4b1f973510c6219c3f088052da650ea0bcc3ab0d8e531a0bbc0af015a))) (q (ReplayFast.packedGroup 6 0xd60238a650d9e17640324027808e2994039803514da0c2c52c8a55010601b494b8a67004e296c073c79b284250ba041ca3b008e299434f96fd0bda178452f950914ce29bc372832b01c2582c5314035806a011c53286cf0006004c02e805280e700d40238a65010629b4001805d00e5020e9158a6f2512295435886e5008e299437185ed0bca01b453381950c2e47fc37b407380e600d651d84ff006a509c52d40738d9e0196009805394de4bac42086e5008e6074532404790fe019453680e700ca29b4018805314be019453686a9008e072493a88411032295c375801314de616c4fd84ef14b62984ade808300e5039e52e93f9070e12940818483031d0196078804700ca296c066c5eb293a233499a80f280cb011c0e4806d0dca50ac52e86a109f61f4494b85eb10c6299c36d86170d7e0192029d91f008e014c52e80cd14b613ec5368031039201b443f8013044e089453781f90dca06040d989bb14cd0336066805314da014402380e714de057cac440e790fe286a066c04714ba014c536887f281a298427780cd143629ba066c047039201b40d995bd14cd014e52e86a102be011c7c785dd14ce0724036887f00a611141cc854b14de140c35680cc80a7011c7c785dd14ce17440e4806d00a629bc09691ed14c2183c374949881af5424537406594aa572452c404781ae1d5452e806514c6011c0368a390bce297c36d950908ea1a3c53794cb0b1a1f84a16404780ca011c0b7864f14c61c4406b80e714be1d540328a67025603c6b738a6e808f298c0738a5f0c9e0194ade96e70bd6596c1c18a6f119a06fc0d186430a124b848f2804705224b02073d6dd00c9035ea15806580ca29b49ea88410dca298c536869d31ce28ea05ec06530b629b2032c01314dd009e43f864f00ca02f452f8a691f1e4decbc783b306ee24bc01388d6817b019452f806d0ba60fec2ab8611017a298c38888292b5e0da41ec80f0817b3e3c9bd8a8306d2143c1768a6080cb01b42e98557017a039c537861700ca2984a1283690afa20a4404844523fe4f9c2a5406589e211e4286924f1d1a218c40587f300ca10a205ec3fb0aae1acc257806d0ba61a7c43c8a6309ee1c4407c8a610dd211e428283dd026e01340eb94991b4a528c05e836f01ae09cc3fc820325f603ec0d883d281f3174c2ab887d09025094a0783690afa20a47cc88110c1e186430d8a6f100a49c4b15922b2a121d1c28182d112860ef42a183dd1e5a3c444288f1c81e3509453040e780da04b4530847910fe1ae446d8503208a29a435984af0d72236c28f850309e21ba42e9869f0b2e3c8c41c94a3017a0da438e82af07a20ff425284ad0cb205ac34a81430c1e18341e3927105121ea2070c6f1147621fc2cb84af01ce13fc0708a5a81cf1b9434f883b23fe5cdc234854b2e822952070d3f72b3a4c7448a8463039614dc3eb8e7904460fa423740c5a65a0b3c9f84077861603e2036c06d14d601dc0788c75018a2f6460381c126a6069c63b86b91f1e4cb40f8811880ef301c0628bd900da29ac03b8c57187a23cc5f8406d980e03145ec80f118ea01dc62b830f245631dc0708c3d01ce30b4221806d15c5039e19585f3286a039cc5540c5980e031461e80f118ea0c2c99640c580ee315c57181e309f203c463a86bf06160adc48f810b189604cc1a487af0f5a1ed43f091ff100a1be4bfc8c770a061514ac2962b06722fc4375818727de051c181920b303a13740628cad18c259fc3d9418780ee315c08893eb2aee5504616413381e231d41858bf1064a48ac63b410b80ee315c0f1941110021fccc1c8bf081e301dc62b86cf002631dc0788c3d0a12042c0e1883f23fe301c8e18bf082171b3c0098c7701e230f45ec807718ae38a460340f1980e03c45ec805d0d9e004c63b807718ae2b8c0fb81e314d6511c97840f18d9e004c63b807718ae4f5442587b731ba2b8a03bc91f00ee301c5718bd9030e07dc63a8a6b0d3a1aac001810b18c2312c3748013006231dc10d8225044e2efc1958133185a03c41a382690f62306c42186d10ba237ea0c3c18718ee081cb73869f18c1081e0c38c77025a312c48f807717b20e6461e84790d6e2b8c94b96e718d231842ab88f90a0649845f8418780ee2f6460381a714d6061c5f84027802a009a079d29701e5081699b8dbc811317c4044420189e25bba0fcc2b7066102762e9809c83af13dc42941878216312c571818709e601dc5ec80b5061e31dc99681d71879042e03b8bd9180e2b8c0968c770dca0cac3588443185a1a8427e8bf1067a0ac41008c751d5a0c3c61e86df03f211d4348868f0d762efcb028c691f1a31bc085954718364c0c1ae80912912485c2cf8fe484031a84603812d18ee1b9403b8bd915c61b3c001800f18c2159408580311836086c5df80f104d101de03b812d18ee080453591fb18ea070c421869d0dca2b8c2218c2d09fa20ca100d28903ed01de03b8c772512004a03bcae3189613cc6038bf1030e0c949498c3d00ee4a1c0888205040101de5718c0703ba01da102cae3022a01de03b8a6a84034fc461641fda65a07e637191fb0aa615341e1871683ef31d40098c7703f207dc61641f9802631dc63a81f918ea004c63b81fd03a64baa0fec031044a089c63b86e50d3a2b8c48f88431d8a306c1c682d3000107e65718c610006) (q (ReplayFast.packedGroup 6 0xfc42080d711c64bac2e8800700fa01fc47580d70d4a5dbc307803f0f5e4bd414986530cd62592003c07d00fe23ac06b86a52ede00fc4208797004e17c400380a5014660b4972804525d500fe00988e30f3e23ac03e807f280e24b2013c02701ae0144031803f2761018e03e807f002628b447580d700c6003a013c0d711d6003c013807d00fe004c5168063838621043cf8062804f035c0288027007f206c42186d6804f004c06b88eb001e020403d807f007e037c2fd867d004e21043c48265129900fe06b88eb001e004c079891100fa01fc03c80b9007e284c0e188410f3e501c4be403f81ae003c2b195ff0bb618bc06b8051010201fc12c91631c36574401f40b981ae003c00980b880f3035c007801300f202e651a81c310821e7c064407981ae003c00980f31222020403f80b90cfa1a2401388410f3e03c403c860f0bf103c6475807f14262ac44be40b9810201fc2fd407981ae003c36480790ac657fc2ed96650c5e07342e380b92a96049c1d8810501e25a7433640f3810201fc2af85fa81e3035c028808100fe1f1450a916281bf035c040807f275e070a06bc8eb1156035c0ec81e303ba241443e80df1249035e455807d00f6035c0d481a509e613f408888fd281e23d206bc7630f6a035c46e94bb01c3004c49640df861e07f206bd2891249032603e807f1316501c4d34063a80e261a022d3470b3616b201cc045002600e4573404580722b4401c8adb0a762b3a01cc0030072017410d806300260112031c05d0eaa13e4009893d18b6244c5ff89f917d100e62bb806300060174c2f84f90026002406488411016403c2bf85550eaa01740688c5b00723152064c01325d6316a031c00300ba617c27c84f30eaa4b8c51880630da21a8c064865a80c713e4420880b0afe15543aa80d118a6595c03140cf9c96004c05ad85b18c902be0f18c508153302457281e318b102866048ae518f23d3462c409d8c9a2dea026c4af045e14240264083923662042a64073887e4dd42f2923a80cb0da4029c4a50ea901362828b80804317646354013833a0b3400986b9004202d436d812d0106398c2f2806500a639e4050804d11b222b447f88e51f4623c2026c083033a004c0108e630d7202d436d80531cf20ef42528695095a04941628457009a04b446d815b0a3e062a029c0130042020c731819d0d7202d436d85e500ca5b9c18587510ba204b403980a9015e02b4235989f00a606ac28182b9244e037c072816706d201b400680cf013a035c5e98bb915ba3054097899881af004c0398021025a067418586b9016a1b6c2e880831cc65b9c2f280650152014cc4f850308d602b405781ab01ca0ae40b3836900da033c04e84b70d3e035c0e888132299035e06b8ad0813b01b402a809d15a2027406bc69f18062ff45e386b30aae11e49308bde813b12dc14c8bbb1e4602743748c10813b02745da40cf981e30cc61c809d186d020e00986b9033a1b6c16080828143004c35c86db27264c0493840838106004c0ce830b12b20082041c021016a020c045c3c31745020e0ce8013004202d418582cf0d7217940b580a100e60a9453980830a96154c1e38e790a06037c1ad80cf08321c2c04540cf833a004c01080b506160b3c04183c700e60a9435c812d2dce29cc1ca8017019e022e006808b1f8a2ea45d990031595020e009819d0d72008405a830b14e6073c04140a18026067435c8021016a0c2c5399271032605dc98e8e790786020a026c013033a0c2c94b81408043004cc0580208087077c0f3819b148500ce37598f6804301cc15281f500da008401996c30141008603982a500da00840fa8913017a43b2019c07300260a94021804d00da12b40888021284a00ccc5981f52dce1ae4223891321da015434f80d7175a2ed4374817a81af0a644bd8ad0809b035c0098073054a008402196e722fa01346288c2506da304a026c0132a1201cc152800d00da035c79d875500425b9c2e880e1009a30545fb81e72a4a60743d7404d802601cca8482a500da035c79d8f390ba20132070c01317722ec439c8bae81af004c03980212a125b9c2e8805500da5b0c05e873913cd02f65d7829917ed028648990ec8043010c00995090cee004c94486b9014229cc9158d99028a052cb73804321764a4425f85032a12179415d8c9700e60a940fa8021285e05041e384610752244c05e90d321ce4394868885b21e5028600995090142010c33b40bd80da1d5402a96c31e4e53b2050c013245607d400682cf1ead010e009922b059e004c94486b9008629cca8483c103ea020e7ab800c8087004ca8483b307820da494496e72456174435c955503ea4fc43aa800d12263d5c6cc80430aaa04e4793897680e76544009401d89f21b94050801c80cb0e04256845d02862c72029c95713a100d61b4982a804f0174368400d801a4a5c013815f01790036013815f008e2994533800d14da004c2ea8052801b299c01a802714ba011cb7e85ed14be01dc52a80d714b2011c53280e10656298c489800c806b011c5328035122607d452c802702be1a7c08382a50af100d652c806d004e057c01a8a6d00ca29bc94b802702be01b401a8a6d008e299434f8a6725124b4452a4065804e057c036803514da1ae403285d10db50196036802702be011c532869f025a2984374810703a1) (ReplayFast.packedGroup 6 0x26e03682a50026024c0518bdd18623cd4355986b15cd024e00993d510961edc0498ba902ca332a049d3d510961edc19581b719962eaa01ac07700fe00c41128227004637ac0e4806d00262f1c6058bf927aa21043f08093180656f424a94ad17ee00d45fd4093b0aa2f7a03fc077039201b40188225044e004c34e80d7108220fc40c91ff00b2007c4768c0b1bd62fe43e8807f09f600f45fb80ed30f256f460283d12982300a00fc0d710961edc0e4806d0062086c009801f0126004c5dd8c6d1a5e2fb200fc0d7107e47fc423871d00ba007cbb086172d8a2eaa00fc6a701ae211c38e805d1786038c00f8c7280ef000c56e801300063194600800d03ba03dc5e9805d13f22faa015c02b0ea900e6271803c8013550401e40038072000c03b80010012086c04d80d71082202c02e869d0b060da4a12809c81371a74001805d01ae210c420880b00ee0004004821b0b06026c569407781562b4405580130006035c4208acf15ce48fc03b845d0be902ae009800301ae210405580ad00b26072056c01309fa17d45f1845d186201de02e832500ed02ae5fc84fd0026035c420805d2b1248fc6b6409d81e600f204dc3690332509401e407f8026133c27780da80ef4bc49e3950a80c70b5c6738dec80971a74372832b28b62eec663804b30522ec2025c69d0dca0caca2d8bb2807f4da48524019a52e30e2000c0e70032040c0258003284e4d4c009803f00264d4c00c8381324256f49f686cd044a089c0f287a100021f341b2922e80970acc081942700324d4c110403f81ee1e5407a8b0b1a7e34ac68281e325d90066a13806305664d4c00c807f00ed006601f845d08be004c9a9852d056607d401e8063013a012c34e80d70136210487e80f30031026e167942e809714b4025406387026484031814927d9018eade82b307024d4c252810f27d900fea138063007e0e0404d87c5078d026e1c0841480c70acc997881c807f1e6c01f8381082a0f9c159881d265e4d4c34a8607018250ba025c12100c500fe02583810956121420a97ef103a0f9c05582b326a600fc128810d01f100fe3488017041e026c056803e80971e6c40e804b07021054bf783e701560acc9a986910f42083c025809b255200fe01f80130359030609e80c1079d02ae34c8329108900fe055803f029903ee5e381eb175103b601888a927e9038e03681eb17850346102810680eb17ac2c640578d3e2de2023c69f25a100f60239297007a311434f807501a22b640238013189e1b945fe8173179e015c19585ed2c16487c6218293258d01d60688ad9008e00f40098c4f00be01d4348879b188a1a7c5fe8bcf001a12dc3164075808e034401e8013189e499436d85d100ea01b45fe8bcf188e03ec5da4075999237f47678ecb00ea34da068d289008d01fe35f818c80af1a7c0098c4f00da2ff45e792d1188d011e02b8c4c807b015c62680d10bd650acb6e80472cb656f4098875500fe00f43508c22807b30cc0098c4f0dca1f44431803d1d82158476a403d8026313c01e8c4280ff1d540098c4f1cde3a6c76d8ed70e9a1a8435780e2808f03440368c1100fe2b640098c4f2dba50ac3728c230d422ed46198269141e086c023830f0dc1034602b80df189901f62f48ab880af04ac02b98fb00fa035c420812b0026313c3728c45007203b4c0e407d800601f407b8d3680fb044c02bc0d10026313c56c806d01b65624001807d00ae046462240d18256004c06880ed81da05ca095c4b70012086c0098c4f0d3a1b9406d81812b12000c6228ad9176a30442b281ec824f0da404341138226003a08ccbb50062086c0098c4f0d3a1b941348161182256f462341138062086c2b28013189e1a7437294052b360da456c8bb5010e3042028c5f100a2562207bc2d70006300416b8003015e004c63240af81ee049c14985d1015e19ac16b800300aa049a057c2d7001e000c05780f702260464c6e8127052601542e88623258e3b92093d73d023338b43d8411380062b7207bc32b05ae000c00786ab0d3a1b4441b950b1082210c56e85030c1e1b9476280f3182a12d462240af86560b5c05781190526049c08980f7106d049e08c82d70006015208cc5970d561b3c08c903303721b4208cc2d7015e0cac355871b02271744b0e860f0ba20cac2cb86ab0d9e540c14992c7206502be0018add015e575a085c5d72c2d041e14398d0818311042d740578ca6015a010c5d3004102c606080b10309041619292828207004c076410183ba07cca5740fb8ba601d207cd2552426549a079c6e930a503c6009816481c3016c61c804d81aa1cea00cc04d045e00645b940df8bce044ca0c40d9861e5902059c0b3016e14d206ac56d01a9024e06c809281b7035c420805d0d3a1f44ac497a681af017436b4007800e036a064c0070e7d02e6003829e8127158c2ef858d0d9260240498379014a023c1c5884525ee158c3d9810902025fdc0be800c814b177c8d240a398ee07145e1409d813a00e4785408180260cf203fd6d1176901f60098bcf17ce0ccc627407b8656319203cc6b12b01011602288b33242252c46898eb13ee270409d8896808b0e1c03c8125023a4a6c4418483008901e61c38de12a35018e04e81f5035e0a9487740458f66164a01fc4850955009e350934c800f035c01f8841000e070c070400781c2)))) (q (q (ReplayFast.packedGroup 6 0xd6028803501220172026c00308d2004c03f864f003e021c24980b5088a0132027d4c9011100de03080a0805f608c010c02f005200bc01b8087004200bc00f4021805e00dc222836909260e1c0018021016a013627b80770d3e1bc43728089014202a4a64832f065a103408d9279011a1ebc28580b9069d00be01b83b106d200bc026804f01ae036c073805f00d601ea02fc5d101ce14247c7805f03ea03b40068ad1122603a4b4340ed83ea0b5c5488189025e413cc40910e81d31ffc88340e797fe1a7c22f805f1b8e244cb0340db802600dc62d80131816035c009802f00be29bc4798bf481af013c2e88f8f002600bc01b8c410ba23e3c61a85d11f1e2fec19586e50d3e582c56b404f80be00dc017804d0ba23e3c06f8013009e2aac5618a8f156e5e24524404f8ba2013401b802f1f1e117c06f80d717f638dc0278cbf03ea33045b540d78026035c70b8ee911e636d206bcc512d623594035c509065607ea026c04d00d900be026806d2e6e1744b4a806b006e0ec402f8bd1178e1b8c00681f503ce441c2cc859d222600bc86b406b809a00dc22285d1254635046a7801301be354c7c78d471872117c68a84f70d3e01aa026c5d1009a035c2e9986317a9035e2e8804d0c9e0e1c06d986301ad036ec318d46809b00dc1d885d1070e542402685d301b631b2071c007094d036e2e985d12a12193c16b8001004a06841a1808f01b6194c60182d70656038c8ba87bb2375038e281956318724d3c02d40db8ba61744a84864f05ae00940d08343027e300c19591be80f7017c006404d8ba2542432782d7000200940d083431802193c09f82d7047e31742e8807b009900de23483872066174437182cf006d03662e890330db61afc5ea80d780da174c5e9401188620042049c4ed09e2024a069c007007103462678536807b13a401e40cf8a1e00f205bc487007902c605b80b080eb159403a4045a8560112059c597037501a627a8068814f0f6428681ee80df01bc27f808880df00c4000808909fa006a029c3c301d21784b9b83bf01be029c30780530db61b8c34886a3267a12a40098c0318da2f540ac8c290656276c3aa84fb08c6305a029c0a700de03a4b7e86e3267a0efc36d869109521a8c307973701be004c234805302b2310439189da80df5cdc07496fd0dc603442f080a730de004c06780d708d201bc05987bf237a167489b406f81a6167403791e281af0ee48e780e92e6e0ee4b7e80a70dc603440678013011e035c19e805a81af1efc8d740d3a28212c482c40cfae6e03c2053d6fd0bc20ee4b9b80cf0db61b8c347846901a2029a060c0d30182166403740d388924742053c013067a0594026823f017e22fcbe6805b014d03460b6814e819f5bf423480d907725cdc07480132582053c00b823d067a03ac33580e10e1e5f32053cbb317ca31045e680a71875030689e859b239d02f68b990bf09a645da05ac01b000200c2001c00318c500a60018028808b000c02240a9800602a2050c003014102be0018c6a80c3000c03040ad80061d22055c0030495029600181ae813b000cb5f409b800635aa049c0031c9d02260018ae4810f000c62c407f800631e203ec003124d01de001892080bb000c67140518006397a025c0031de901060018bf2806b000c5d3403180063072015c003187d008e0018bc0803f000c604401d80062f6a00dc003185d003e0018c70800f120401e40038006003c00385390026016400081d30609000e00780070a72000c00080ce801f000c0078add001e004c02c80070a721d5400d8ad4801f001c29c87550026003cc2d8bf4801f004c0038003001e31949ea884b0f6e4974600400f800e004c02c800f00da007c00385390eaa004c001869d184e30c401885e904362ec403e8051181a30ac2b2812726c1003e00980070006003c0118c27186200c4352801d044a308424a805d12dd008e00385390eaa004c00180b5000e007e29c875500375e840de8744801f001c29c87550026003c63686a52159003e00386a70bae25ba003c0030026001c0078c0118ca02bc5e9400f800e003c00980230062089410d801f322a0724036802b18162f7461886ab01c6175c3f88c6d06d21254573801b188100ae0e4806d322a003c0158bad17520cac0858bbb2b7a0344a5680d306d2012a015c6a50dca072403699150062086c007802b0fe24bac0f58041108100ae37280310436003c2b2869d06d20e0c2fa87d10f5e00ac0438ad1159a07a4b9e402b8d3a2f245fb80bd02ad007e018821b000e003c2b28225044e000c2f8890b0026008c34e8bff18b62edc0158bd10dca0caca2d806d0bd2566c2c68c1306d2021c56d400781ae210c011830900ba004c001869d003e30044738c0b17fe2b4405286e50d4a0724601806d1d8a001a00fc01f00062b740098c650dca035c42188410d3a3b1460a8001313a309a00fc01f0062086c00980d71086017434e8c5b15b61b9403b8ec500da01f460940238026000c0118c5118b6241c0188227044a086c01a805d00ee01b4c2d8755072e153a03bcbb70d4a000c6288bff2d8607ac0448c54806b008c5ff801318b62f44007832b006a01b40858092806b000c62881d50eaa616a011c0130d9e01dc0188227044a072410d806d00fe0c44011800f1bd600d404d86a70bae03ec071832b0215) (q (ReplayFast.packedGroup 6 0x16c0268479005a3514158802a805b04d456d402b801e351402280370002526c7748eed014e528a00ec60f00ee183c058802b010e01ec01c86f100ea00c43359567010a1c3cbdc801d02a200b43aa8053014100b6058869f0dca00345f68c03005a314a03dc039157e383c03b8ee500d600c461c407780ea5872015c0770162183c04386f119e603ac03a8d070cd619a414992f50f5a47fc378807f00f61a8c234802b24ed01de03680b10c1e184c5eb8bd500ee01c475f40b18c2e02e401380bd0c1e00c430e808d016219a4335961d01de02fa058c59717ae00c41ae80b10c0a15c41d740bf8c1e19ac37880850f560a0400e80d50de644fa046c61700da023430e8c0505ae00c4bbe8075017d023619582d70c3a1b943078039017a0264006803100ea023405f8c5f18321a7c7e58ae0817f165c3079567010a19ac13f82830c120d7406a40bd8c2e01b205cc07500d902ce01b89152a51012602480b2807b00e40fa8035094e1a44071800f002601fc01e8a82804b61cc01240b5a67a0092059d22d004902be95e8024815b4c5401240ab82ea0092040c081004901f603e8024815305c401240a789da13c472840659776300c14c806c808f031c0328046814b003c0e340a1867a0282051cfc325062eb2050c0e101d61c8c060913e80c7018c6738d18813b00e40fa409b887e014e00783af06aa120c252400380a6000a04cc0df0005024e066800281235b74001408fad2a000a046d27d000502267c78002810f17840014081861a000a03fc6db000501f636c800280f71af400140778d76000a03ac5ed000501ce2ee800280e31794001406f8bd6000a030c0031f1e3b6202fc2d10049012e009804a8033000c7c780188097012c019405d805e2b5202cc02f1609015e01c800c80a3009c19e404b804e1bc419e804a809f040456d404d8006001c2528377001e4a5c039835d01a5010601a80e28067000c605804118b600e400681e70066319406f806d178654943d782a501462b9c0fa84f91e423b4a025c165236d00ce020804b183e00043aa869f1816316c01c800d03ce009c0198bdc80971a7c605804118b600e400681e7004e2f7427b803380662fd2020c0590082319434f8c0b004e00e4006804d15ce07740b292828083000c06f816f18da016402086430166012a020c003285630c4b6e8c4108ea010460f84fb00ea0da4a45404d8082307c27f8ae68097028c152918a8083302c01380011862527435081d900b2059443d9282807b24540e580d0806f4a5c0014035859e0092017cbf9005e009c01a8c25006e5e245e54037802600dc01cc003061e009201bc0271a4a2fe401a8c25005e2a944798d8a806b004c61880271796000c01a869f17f20cac3728025061e00340ee822d2506140cace85f4806b000c5fc8037252e279c0c88c28805f00d43aa84f3005e308201acc21000600d4b6e8c26806f000c61380df00d900d60018bf90d3e004c012830b061e0034618862d179500c6b7e8002805f000c99686bd016e033c967402b987235042848d5280530204013d2890005009600180131e620cf407891908047004c5658bbb17862eb45d881531751007e152805b02c602f200dc505221d000e00180450035000e0098061003e00a4044806f0006015c00d800f03ba0034015806f00061a7c00d95e3000e603200ec0bf2515006e00d801f00261a8400e806100de004c0558024803b008c0e4826b003a007c00980ab00c201bc55192828047006c00986a1006d0076009807f0dca006c350801f004600c427d80270f6e01dc32780ad0112010403081053192497405081e103b60a540e4800306da02643ea841f26da0322007c045003a4fc4007847f00690076062806f000602bc2ab869f005e003c014801d0dca1bbc3db8765322625dcca7803927e24fdcc0280cf0222076494794bb013500e600080c508fe129c0888123001a01bc04480ad00e2021a017d3f1001e11fc0178035824605e2017d3f1018a000423f80af008a17bc819801300de62cc01786e5006a3c6a017c003005e3c8a007d91f2512000c23f93f1024a4a2408e80130072003c04e807d112a00f201cc47f27e20494944811d00725e6a01ec0af0d3e01bc41d8817002601fc0118c99008100e603e8296805f0da4252402d83ce0412012c0a5243d00860129297004100961c380030d3e0094010844506d20004320803100fe008c372804e804b00bc010838906ee0ec4016802500d900b604785d108fe1b1c9c493f101fa228c01682112751009601783b10ba20134000847101ba24e40128039000e1214251819710de022201cc02b005e0134000947707620ddc1c48021011e17441b4804b094e021c028840f007200f40cf80ff0d82228c01682110b9501462e88001316a51e401c83d1006201fc41185090f9e461c8ff86532c7d012e222808f0096003c06580870a0a1744c5a807f003a007c054822c809700040188407014e1414009804a809b008422285d106d210c421a8433086e013436485c529021a5400780012c2600e4018820107b21f3c935808723de00aa026c431086a013425180390dd210cc01085d1086e1724061838700061a7c22283690002024c0188239050e15bc306800f10ba0802026c0210866174421b85c9018608e42b7951d0b8900be01783690099) (ReplayFast.packedGroup 5 0x3c0038011022a2b42007c013000e004408a806d001e009c15281e90031003e036802702aa004c00d801f05320084012932f015a012419e81650056012c32b8feb227244a465481ff001d00ae0098027067a05541dc8f65098a016c0b1402580da007c14c80130066009c0148c7b00422aa400340238002009c0114021804e0554044891a803f00dc0ec8013006601b40038011022a009c0b2834d0f5a47fcac78ade803700dc013931d047d006619e8aff21c605740028f728023000402e400f80761dcc04b400b80022fe46128bcb00d63082003c06d000e009c1528089006e002c8c480d9001e04bc813802520d9003e04480190ba630da005c037000e015403285d3006a40e2003c0130066001c000809117f61b945fc815500ce00045fc875509f6024c5fb4007804e01b4004800b0532001c00781910031003e0488bcc800f0004036800b00121b9415280270026001c007806700b1003e00081550eaa024c0008a2a800f000414c86e501220554195803f0cf2516c3aa80930106001a005c00100120244013806d0016279c0b18ba9020207a2005c00901220a94013806d0026003c63f86b10015003e009806d004e0a9400486af00170004372833d132a0d1c8128f372a061ebc02f86130fa24ed44668cb909f632aa004c0130065001e000833d025e41a403188d509f611d479d96468003004c01380010a72027400780010a7200b4000833d001e0024008853d003e002c00385070a0a3102008c0090002003c39185050081002619e91bb00120004007801101c600940aa802b221d0046000833d001e00840aa8751003614f4008898e8037003c01081550ea20004391801b0057010c84d4021867a00248dd401f804214f2008c3c3077e5d2c03f400980720252000c165001e00ac5fd8045006e000461c8011003e154c5f48e9f1a523a9471a869f2936023403c89db030613c40038009008e0a4402683ac803f003c01e84ad015201ec61a4011801e00ac000833d00a60ef41db80750786002c2568c35000e120c012846b0022015c0aa898f0176152400f405380fe1a4401a84a680570cf4007802b00a601dc01284ad094e0ef404740778002003c01083b700ea51e402d402180fe1a4425280212379014e19e805300420ef48de4053867a014c00784ad094a0094348807f0786263c02b4053806e1524052805b0866014a015c02b006e01dc2a5809b00f602ac01e83c680f700dc2a5809b007a39e407283c680ef00ac19e80a5007a00dc00784a5000e1cdc08b805300b50136043809b007201d4ba7402b8aa6003c015802d822e0102015c039001e1d445f486eb067a))) (q (ReplayFast.packedGroup 4 0x13c61a401983ce05fcb988bcc800300045fc4017800230a200ac00117c5004604c806f000d001603680270072004c00682a5002e5ed4028816500224cbc00281690f26254c13b90e2802300e4006801300a2009c0b28011006a3df47439104802300040098039002e014401397b502ca0a9401986e50022086c003807d03b202bc48d801502124ca402e931d036a1a84c4780a2802f004c0198027178a001c03880130066005c01491bf01620a940329174802f00a400b801b0072003400c898e8037004c00380b500e2357a00cc60f054a004c0198039004e004410d81d901664b7c7e18bad17522eac3589732802f00041528013007200340138011043601b4003833d02ca5e5c99783c300e201bc025815905f646fc6af92c1002e0a2c7e180228023000400980110066006419586e50072003400d802f03ba13f435092828037004c008801900da001c00d803306562b74965807115bd006e009801100660064036800700e62b7c0f481908033004c008800715a200045fc84fd0072003435080330d621b9403e977d17be0ac43778855013e283c390850317f60b7c05b8129098d00460098011003213f40138acc8033000400c40118002004400cc02717950046019806d0d421b940138bc717522f14a2d400f800200bc5b2400780ae) (q (ReplayFast.packedGroup 3 0x6c01c800d0007006c0018008801b022c003400980722e8c00d40018012001401880270002015c00e801100322fea000c03700720034009800f0002079c00b800101621ab4b998014803700dc00d80210009006e0118009003600140188c39002e007470480271a8204045c2401d82fe0046008801e803700140118c53001a00440118031187200240408017003a006a011c0390046003200dc4f50035008e0028009004200c401c800b006202c40008bfb02fe2ffc010c03700ea11a4030854a803f009c00e401b8d5e1424034811f2c7e0da42228865078e1fb4170400b8022004c013800d0066002c00e801917a2) (ReplayFast.packedGroup 1 0x60024000400380060f0c00d4003800e000c000c00500022ffa002c00d00720014018800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38553 : (runProg 6 (evenMask 217) (s38553,get4 s38553 0) p38553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h54 h64 h84 h90 h94 h100 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s38553 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7051,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4664,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1935,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1935,Z1935⟩,⟨Z2761,(R Z5629 u96 96),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3984 u86 86),Z7259,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4818 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z5217 u86 86),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z5776,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4161 u20 20) u84 84),(R Z7452 u28 28),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z4953 u78 78) u96 96),Z1390,Z1390⟩,⟨Z2370,(R Z5435 u96 96),Z2370,Z2370⟩,⟨(R (R Z3258 u125 125) u128 128),Z5864,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4402 u93 93),(R (R Z7719 u44 44) u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1749 100),(R Z5035 u78 78),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2585 u54 54),(R Z5545 u93 93),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3519,(R (R Z6878 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7112,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z4708,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),(R (R Z5148 u20 20) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z5650 u96 96),Z2848,Z2848⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4038,Z7290,(R (R Z298 u78 78) u86 86)⟩,⟨Z1206,Z4864,Z1206,Z1206⟩,⟨(R Z2162 u44 44),(R (R Z5244 u86 86) u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5799,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4181 u20 20) u84 84),(R (R Z7518 u44 44) u108 108),Z481⟩,⟨Z1554,(R (R Z4974 u78 78) u93 93),Z1554,Z1554⟩,⟨Z2439,Z5468,Z2439,Z2439⟩,⟨Z3339,Z6305,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4448 u96 96),(R Z7761 u28 28),Z663⟩,⟨(R Z1790 u36 36),(R Z5053 u78 78),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,(R Z5565 u93 93),Z2632,Z2632⟩,⟨Z3593,Z6915,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7173,(R u1 Z45 1)⟩,⟨Z969,(R Z4741 u78 78),Z969,Z969⟩,⟨(R u71 Z2022 71),(R (R Z5164 u20 20) u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,Z5726,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),(R Z4096 u78 78),Z7351,(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4892,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2234,(R Z5280 u86 86),Z2234,Z2234⟩,⟨(R u121 Z3055 121),Z5818,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z529,(R Z4236 u86 86),(R (R Z7627 u44 44) u108 108),Z529⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5002 u78 78),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5489,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3413,(R Z6535 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4548,Z7796,(R u7 Z723 7)⟩,⟨(R u100 Z1860 100),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2658,(R Z5583 u93 93),Z2658,Z2658⟩,⟨Z3644,(R (R Z6942 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R (R Z7234 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4760 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u100 Z2069 100),(R (R Z5180 u20 20) u84 84),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2910,Z5756,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7430 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z4917 u20 20) u78 78) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z5310 u86 86),Z2339,Z2339⟩,⟨(R (R Z3121 u108 108) u122 122),Z5836,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4346,(R (R Z7674 u44 44) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z5018 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),(R (R Z5513 u93 93) u96 96),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3454,(R Z6769 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z772,Z4612,(R (R Z7845 u44 44) u108 108),Z772⟩,⟨Z1899,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1899,Z1899⟩,⟨Z2697,(R Z5611 u96 96),Z2697,Z2697⟩,⟨Z3708,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7059,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u54 54),(R (R (R Z5125 u20 20) u84 84) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5633 u96 96),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,Z7263,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4825 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z5781,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4166 u20 20) u84 84),(R (R Z7475 u44 44) u108 108),(R u65 Z428 65)⟩,⟨(R u90 Z1423 90),(R Z4959 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2407,(R Z5441 u96 96),Z2407,Z2407⟩,⟨(R Z3263 u125 125),Z5869,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z621,(R Z4408 u93 93),(R (R Z7728 u44 44) u108 108),Z621⟩,⟨(R u100 Z1753 100),(R Z5039 u78 78),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2596,(R Z5549 u93 93),Z2596,Z2596⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R (R (R Z7133 u28 28) u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4716,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1992 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z5711,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4050 u20 20) u78 78) u84 84),(R Z7297 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z4869,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5260 u86 86),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3021 57),Z5805,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R (R Z4185 u20 20) u84 84),Z7537,Z493⟩,⟨Z1559,(R (R Z4978 u78 78) u93 93),Z1559,Z1559⟩,⟨Z2444,Z5474,Z2444,Z2444⟩,⟨Z3357,Z6341,Z3357,Z3357⟩⟩,⟨⟨(R Z676 u30 30),(R Z4460 u96 96),(R Z7768 u28 28),(R Z676 u30 30)⟩,⟨(R u100 Z1797 100),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2642,(R Z5570 u93 93),Z2642,Z2642⟩,⟨Z3611,Z6921,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7186,(R u65 Z65 65)⟩,⟨Z1044,(R Z4745 u78 78),Z1044,Z1044⟩,⟨Z2046,(R (R Z5168 u20 20) u84 84),Z2046,Z2046⟩,⟨Z2875,Z5731,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z335 7),(R Z4108 u78 78),(R (R Z7366 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4901,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2239 u108 108),(R Z5286 u86 86),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3059 121),Z5822,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,(R Z4246 u86 86),Z7631,Z538⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5006 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z5496,Z2489,Z2489⟩,⟨Z3425,Z6595,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4564,Z7822,(R u71 Z739 71)⟩,⟨(R u100 Z1867 100),(R (R Z5091 u20 20) u84 84),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2662,(R Z5598 u96 96),Z2662,Z2662⟩,⟨Z3651,(R (R Z6967 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,Z7239,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4764 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z2073 100),(R (R Z5184 u20 20) u84 84),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2925 u118 118) u128 128),Z5761,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7438,(R u71 Z367 71)⟩,⟨Z1373,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5421 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5842,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z577,Z4362,(R (R Z7684 u44 44) u108 108),Z577⟩,⟨Z1712,(R Z5022 u78 78),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R (R Z5517 u93 93) u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,Z6794,Z3470,Z3470⟩⟩,⟨⟨Z779,Z4624,Z7852,Z779⟩,⟨Z1905,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1905,Z1905⟩,⟨(R u100 Z2704 100),(R Z5615 u96 96),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3715,Z7006,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7072 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R (R Z5140 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2826,(R Z5639 u96 96),Z2826,Z2826⟩⟩,⟨⟨Z267,Z4018,(R (R Z7279 u44 44) u108 108),Z267⟩,⟨(R u71 Z1175 71),(R Z4833 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R (R Z5231 u86 86) u93 93),Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z5785,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R Z4171 u20 20) u84 84),(R (R Z7484 u44 44) u108 108),Z440⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z4965 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2429,Z5457,Z2429,Z2429⟩,⟨Z3321,Z6011,Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),(R Z4416 u93 93),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1757,(R Z5044 u78 78),Z1757,Z1757⟩,⟨(R Z2610 u122 122),(R Z5557 u93 93),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3547,(R (R Z6897 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z7156,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4722,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5156 u20 20) u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,Z5715,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z322 71),(R Z4062 u78 78),Z7305,(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z4876,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5269 u86 86),Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z5810,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z509,(R Z4196 u86 86),(R Z7588 u28 28),Z509⟩,⟨Z1565,(R (R Z4983 u78 78) u96 96),Z1565,Z1565⟩,⟨Z2450,Z5478,Z2450,Z2450⟩,⟨Z3378,(R (R Z6435 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4524,Z7780,(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2646,(R Z5574 u93 93),Z2646,Z2646⟩,⟨Z3616,Z6927,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7200,(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4750 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2057 100),(R (R Z5172 u20 20) u84 84),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2884,Z5737,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),(R Z4116 u78 78),(R (R Z7407 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2304,(R Z5290 u86 86),Z2304,Z2304⟩,⟨(R (R Z3092 u44 44) u64 64),Z5826,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z544,(R Z4314 u93 93),(R (R Z7639 u44 44) u108 108),Z544⟩,⟨(R u1 Z1663 1),(R Z5010 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5501,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3437,Z6720,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),Z4576,(R (R Z7829 u44 44) u108 108),(R u71 Z746 71)⟩,⟨Z1871,(R (R Z5095 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2666,(R Z5602 u96 96),Z2666,Z2666⟩,⟨Z3672,Z6976,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3939,Z7247,(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R Z4775 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R (R Z5188 u20 20) u84 84),Z2080,Z2080⟩,⟨(R (R Z2930 u118 118) u128 128),Z5766,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4148 u20 20) u84 84),Z7442,Z386⟩,⟨Z1378,(R (R Z4929 u78 78) u86 86),Z1378,Z1378⟩,⟨(R u62 Z2356 62),(R Z5425 u93 93),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3211,Z5850,Z3211,Z3211⟩⟩,⟨⟨Z584,(R (R Z4372 u93 93) u96 96),(R Z7695 u28 28),Z584⟩,⟨Z1732,(R Z5027 u78 78),Z1732,Z1732⟩,⟨(R u121 Z2550 121),(R Z5534 u93 93),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3489,Z6823,Z3489,Z3489⟩⟩,⟨⟨Z802,Z4636,Z802,Z802⟩,⟨Z1919,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1919,Z1919⟩,⟨Z2719,(R Z5620 u96 96),Z2719,Z2719⟩,⟨Z3733,(R (R Z7027 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7080,(R u65 Z23 65)⟩,⟨Z859,Z4696,Z859,Z859⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5144 u20 20) u84 84),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2831,(R Z5645 u96 96),Z2831,Z2831⟩⟩,⟨⟨Z286,Z4030,Z7286,Z286⟩,⟨Z1197,Z4857,Z1197,Z1197⟩,⟨(R Z2157 u44 44),(R (R Z5237 u86 86) u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2963 121),Z5791,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4177 u20 20) u84 84),Z7503,(R u90 Z469 90)⟩,⟨(R Z1470 u30 30),(R (R Z4970 u78 78) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2433,Z5463,Z2433,Z2433⟩,⟨Z3328,Z6067,Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z4432 u96 96),(R Z7752 u28 28),Z653⟩,⟨Z1779,(R Z5048 u78 78),Z1779,Z1779⟩,⟨Z2619,(R Z5561 u93 93),Z2619,Z2619⟩,⟨Z3575,Z6905,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R (R Z7168 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4732,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5160 u20 20) u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z5722,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4072 u78 78) u96 96),Z7332,(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4884,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2226,(R Z5273 u86 86),Z2226,Z2226⟩,⟨(R u121 Z3045 121),Z5814,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z518,(R Z4224 u86 86),Z7603,Z518⟩,⟨Z1598,(R (R Z4987 u78 78) u96 96),Z1598,Z1598⟩,⟨Z2454,Z5483,Z2454,Z2454⟩,⟨Z3385,(R (R Z6517 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4534,Z7789,(R u7 Z716 7)⟩,⟨(R u100 Z1851 100),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,(R Z5578 u93 93),Z2652,Z2652⟩,⟨Z3620,(R Z6936 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R (R Z7223 u44 44) u108 108),Z88⟩,⟨(R Z1075 u93 93),(R (R (R Z4755 u20 20) u84 84) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u100 Z2062 100),(R (R Z5176 u20 20) u84 84),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5748,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7423,(R u7 Z343 7)⟩,⟨Z1355,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1355,Z1355⟩,⟨Z2320,(R Z5301 u86 86),Z2320,Z2320⟩,⟨Z3106,Z5830,Z3106,Z3106⟩⟩,⟨⟨Z548,Z4332,Z7654,Z548⟩,⟨(R u65 Z1694 65),(R Z5014 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,Z6746,Z3446,Z3446⟩⟩,⟨⟨Z758,Z4598,(R (R Z7838 u44 44) u108 108),Z758⟩,⟨Z1879,(R (R Z5099 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2677,(R Z5607 u96 96),Z2677,Z2677⟩,⟨Z3690,(R (R Z6988 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3977 u20 20) u84 84),(R (R (R Z7253 u28 28) u44 44) u108 108),Z194⟩,⟨(R u7 Z1146 7),(R Z4800 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R (R Z5192 u20 20) u84 84),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2937 57),Z5770,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4154 u20 20) u84 84),(R Z7447 u28 28),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z4934 u78 78) u86 86),Z1386,Z1386⟩,⟨(R u62 Z2364 62),(R Z5430 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3234 u64 64),Z5857,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4392 u93 93),Z7703,(R Z594 u108 108)⟩,⟨(R u100 Z1741 100),(R Z5031 u78 78),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2563,(R Z5540 u93 93),Z2563,Z2563⟩,⟨Z3500,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u96 96),Z4646,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1923,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1923,Z1923⟩,⟨(R Z2743 u54 54),(R Z5624 u96 96),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3739,Z7036,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7055,(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z4668,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1937,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1937,Z1937⟩,⟨Z2764,(R Z5630 u96 96),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3990,Z7260,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4820 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z5219 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2942 57),Z5777,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4162 u20 20) u84 84),Z7456,(R u65 Z422 65)⟩,⟨Z1391,(R Z4955 u78 78),Z1391,Z1391⟩,⟨Z2401,(R Z5436 u96 96),Z2401,Z2401⟩,⟨(R (R Z3259 u125 125) u128 128),Z5866,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4404 u93 93),Z7721,Z599⟩,⟨(R u100 Z1750 100),(R Z5036 u78 78),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2586 u54 54),(R Z5546 u93 93),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3522,(R (R Z6879 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7114 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4710,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1986 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R Z5652 u96 96),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z309 7),Z4042,Z7292,(R u7 Z309 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z4866,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2171,(R (R Z5245 u86 86) u96 96),Z2171,Z2171⟩,⟨Z3018,Z5800,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4182 u20 20) u84 84),Z7520,(R u90 Z482 90)⟩,⟨Z1555,(R (R Z4975 u78 78) u93 93),Z1555,Z1555⟩,⟨Z2440,Z5471,Z2440,Z2440⟩,⟨Z3341,Z6307,Z3341,Z3341⟩⟩,⟨⟨Z667,(R Z4452 u96 96),(R (R (R Z7763 u28 28) u44 44) u108 108),Z667⟩,⟨Z1791,(R Z5054 u78 78),Z1791,Z1791⟩,⟨Z2634,(R Z5566 u93 93),Z2634,Z2634⟩,⟨Z3594,Z6918,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7178 u28 28),(R u65 Z62 65)⟩,⟨Z1023,(R Z4742 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5165 u20 20) u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,Z5728,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z332 71),(R Z4100 u78 78),(R Z7353 u28 28),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z4893,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2236 u108 108),(R Z5282 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3056 121),Z5819,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z531,(R Z4240 u86 86),(R (R Z7628 u44 44) u108 108),Z531⟩,⟨(R Z1604 u96 96),(R Z5003 u78 78),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2478 u64 64),Z5492,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3415,(R (R (R Z6555 u28 28) u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4552,(R (R Z7812 u44 44) u108 108),(R u7 Z725 7)⟩,⟨(R u100 Z1863 100),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2659,(R Z5584 u93 93),Z2659,Z2659⟩,⟨Z3645,Z6950,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,Z7236,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4761 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2070,(R (R Z5181 u20 20) u84 84),Z2070,Z2070⟩,⟨Z2911,Z5758,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7435,(R u71 Z364 71)⟩,⟨Z1369,(R (R (R Z4918 u20 20) u78 78) u84 84),Z1369,Z1369⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5312 u86 86),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z5837,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z573,Z4358,Z7676,Z573⟩,⟨(R u65 Z1703 65),(R Z5019 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R (R Z5514 u93 93) u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R Z6783 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z774,Z4614,(R (R Z7849 u44 44) u108 108),Z774⟩,⟨Z1900,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1900,Z1900⟩,⟨(R u100 Z2698 100),(R Z5612 u96 96),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3710,(R Z6999 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7062,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4682,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u54 54),(R (R (R Z5126 u20 20) u84 84) u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5636 u96 96),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4008,Z7264,Z247⟩,⟨(R u71 Z1171 71),(R Z4827 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R (R Z5225 u86 86) u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z5782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4168 u20 20) u84 84),(R (R Z7479 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R Z4960 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2409,(R Z5442 u96 96),Z2409,Z2409⟩,⟨Z3318,Z5870,Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4411 u93 93),(R (R Z7729 u44 44) u108 108),Z625⟩,⟨(R u100 Z1754 100),(R Z5040 u78 78),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2602,(R Z5550 u93 93),Z2602,Z2602⟩,⟨Z3531,(R Z6891 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z7135 u28 28),(R u65 Z33 65)⟩,⟨Z932,Z4718,Z932,Z932⟩,⟨(R u7 Z1995 7),(R (R Z5153 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,Z5712,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4051 u20 20) u78 78) u84 84),Z7298,(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z4870,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5264 u86 86),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z5806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,(R (R Z4186 u20 20) u84 84),(R (R Z7562 u44 44) u108 108),Z497⟩,⟨Z1560,(R (R Z4980 u78 78) u96 96),Z1560,Z1560⟩,⟨Z2446,Z5475,Z2446,Z2446⟩,⟨Z3373,Z6343,Z3373,Z3373⟩⟩,⟨⟨(R Z677 u30 30),(R Z4464 u96 96),(R (R Z7772 u44 44) u108 108),(R Z677 u30 30)⟩,⟨(R u100 Z1799 100),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2643,(R Z5571 u93 93),Z2643,Z2643⟩,⟨Z3613,(R Z6922 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7192 u28 28),(R u65 Z66 65)⟩,⟨Z1046,(R Z4746 u78 78),Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R (R Z5169 u20 20) u84 84),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2876,Z5732,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z336 7),(R Z4110 u78 78),Z7367,(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2240 u108 108),(R Z5287 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3060 121),Z5823,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z540,(R Z4248 u86 86),(R Z7633 u28 28),Z540⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5007 u78 78),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5497,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3427,(R (R Z6675 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4566,(R (R Z7823 u44 44) u108 108),(R u71 Z740 71)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5092 u20 20) u84 84),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2663,(R Z5599 u96 96),Z2663,Z2663⟩,⟨Z3663,Z6971,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3895,Z7243,(R Z162 u20 20)⟩,⟨Z1129,(R (R Z4765 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u100 Z2074 100),(R (R Z5185 u20 20) u84 84),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2926 u118 118) u128 128),Z5762,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7439,(R u71 Z368 71)⟩,⟨Z1375,(R (R (R Z4924 u78 78) u86 86) u96 96),Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z5422 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5845,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z578,Z4364,Z7687,Z578⟩,⟨Z1720,(R Z5023 u78 78),Z1720,Z1720⟩,⟨(R u121 Z2544 121),(R (R Z5519 u93 93) u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,Z6795,Z3471,Z3471⟩⟩,⟨⟨Z780,Z4626,Z780,Z780⟩,⟨Z1909,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1909,Z1909⟩,⟨(R u100 Z2706 100),(R Z5616 u96 96),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3716,Z7007,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7073,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4691,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,(R (R Z5141 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2827,(R Z5640 u96 96),Z2827,Z2827⟩⟩,⟨⟨Z268,Z4020,Z7281,Z268⟩,⟨Z1182,(R Z4836 u96 96),Z1182,Z1182⟩,⟨Z2136,(R (R Z5233 u86 86) u93 93),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z5786,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z444,(R (R Z4172 u20 20) u84 84),(R (R Z7485 u44 44) u108 108),Z444⟩,⟨Z1461,(R (R (R Z4966 u78 78) u93 93) u96 96),Z1461,Z1461⟩,⟨Z2430,Z5458,Z2430,Z2430⟩,⟨Z3322,(R (R Z6015 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4418 u93 93),(R Z7738 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨Z1758,(R Z5045 u78 78),Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5558 u93 93),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3550,Z6901,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R (R Z7159 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z954,Z4724,Z954,Z954⟩,⟨(R u71 Z2010 71),(R (R Z5157 u20 20) u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,Z5716,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z324 71),(R Z4064 u78 78),Z7308,(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),Z4881,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R Z5270 u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3032 57),Z5811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,(R (R Z4200 u86 86) u93 93),(R (R (R Z7593 u28 28) u44 44) u108 108),Z512⟩,⟨Z1566,(R (R Z4984 u78 78) u96 96),Z1566,Z1566⟩,⟨Z2451,Z5479,Z2451,Z2451⟩,⟨Z3380,(R Z6493 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4528,Z7781,(R u7 Z710 7)⟩,⟨(R u100 Z1847 100),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,(R Z5575 u93 93),Z2647,Z2647⟩,⟨Z3617,(R (R Z6928 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7203,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4751 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2058,(R (R Z5173 u20 20) u84 84),Z2058,Z2058⟩,⟨Z2885,Z5741,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),(R Z4118 u78 78),Z7412,(R u7 Z340 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2310,(R Z5292 u86 86),Z2310,Z2310⟩,⟨(R (R Z3093 u28 28) u64 64),Z5827,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z545,(R Z4320 u96 96),Z7641,Z545⟩,⟨(R u1 Z1672 1),(R Z5011 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5502,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3441,(R (R Z6727 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),Z4580,Z7830,(R u71 Z748 71)⟩,⟨Z1873,(R (R Z5096 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2667,(R Z5604 u96 96),Z2667,Z2667⟩,⟨Z3675,(R (R Z6978 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3967,(R Z7248 u28 28),(R u100 Z182 100)⟩,⟨(R u7 Z1139 7),(R Z4778 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z5189 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u57 Z2933 57),Z5767,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z387,(R (R Z4150 u20 20) u84 84),Z7443,Z387⟩,⟨Z1379,(R (R Z4930 u78 78) u86 86),Z1379,Z1379⟩,⟨(R u62 Z2358 62),(R Z5426 u93 93),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3231,Z5851,Z3231,Z3231⟩⟩,⟨⟨Z586,(R Z4380 u93 93),Z7699,Z586⟩,⟨(R Z1734 u36 36),(R Z5028 u78 78),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),(R Z5536 u93 93),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3491,Z6830,Z3491,Z3491⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4640,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1920,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1920,Z1920⟩,⟨Z2735,(R Z5621 u96 96),Z2735,Z2735⟩,⟨Z3735,Z7030,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,Z7083,(R u65 Z25 65)⟩,⟨Z864,Z4698,Z864,Z864⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5145 u20 20) u84 84),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2832,(R Z5646 u96 96),Z2832,Z2832⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4032,(R (R Z7287 u44 44) u108 108),(R (R Z294 u78 78) u86 86)⟩,⟨Z1202,Z4858,Z1202,Z1202⟩,⟨(R Z2159 u44 44),(R (R Z5238 u86 86) u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5793,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z470,(R (R Z4178 u20 20) u84 84),(R (R Z7508 u44 44) u108 108),Z470⟩,⟨(R Z1471 u30 30),(R (R Z4971 u78 78) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2434,Z5465,Z2434,Z2434⟩,⟨Z3333,Z6095,Z3333,Z3333⟩⟩,⟨⟨Z654,(R Z4440 u96 96),(R (R (R Z7755 u28 28) u44 44) u108 108),Z654⟩,⟨Z1782,(R Z5049 u78 78),Z1782,Z1782⟩,⟨Z2620,(R Z5562 u93 93),Z2620,Z2620⟩,⟨Z3579,Z6906,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,(R (R Z7169 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4733 u20 20) u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5161 u20 20) u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,Z5723,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z328 71),(R Z4080 u78 78),Z7334,(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4887,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2228,(R Z5275 u86 86),Z2228,Z2228⟩,⟨(R u121 Z3046 121),Z5815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4228 u86 86),Z7604,Z519⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z4988 u78 78) u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2458,Z5485,Z2458,Z2458⟩,⟨Z3386,(R (R Z6519 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),Z4540,(R (R Z7791 u44 44) u108 108),(R u7 Z719 7)⟩,⟨(R u100 Z1854 100),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2655,(R Z5579 u93 93),Z2655,Z2655⟩,⟨Z3633,Z6937,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,Z7227,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z4757 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2064,(R (R Z5177 u20 20) u84 84),Z2064,Z2064⟩,⟨(R (R Z2900 u54 54) u64 64),Z5750,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4130 u20 20) u84 84),(R Z7424 u28 28),(R u7 Z344 7)⟩,⟨Z1358,(R (R (R Z4914 u20 20) u78 78) u84 84),Z1358,Z1358⟩,⟨Z2332,(R Z5304 u86 86),Z2332,Z2332⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z5832,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z551,Z4334,(R (R Z7656 u44 44) u108 108),Z551⟩,⟨(R u65 Z1695 65),(R Z5015 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R (R Z5510 u93 93) u96 96),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3449,(R Z6754 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z761,Z4602,(R (R Z7839 u44 44) u108 108),Z761⟩,⟨Z1893,(R (R Z5100 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2693,(R Z5608 u96 96),Z2693,Z2693⟩,⟨Z3691,Z6990,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3978 u20 20) u84 84),(R Z7254 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z4811,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R (R Z5208 u86 86) u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2938 57),Z5772,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4156 u20 20) u84 84),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u1 Z404 1)⟩,⟨Z1387,(R (R Z4935 u78 78) u86 86),Z1387,Z1387⟩,⟨(R u62 Z2365 62),(R Z5432 u96 96),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3235 u64 64),Z5858,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4396 u93 93),Z7704,(R Z595 u108 108)⟩,⟨Z1743,(R Z5032 u78 78),Z1743,Z1743⟩,⟨Z2576,(R Z5541 u93 93),Z2576,Z2576⟩,⟨Z3501,(R Z6846 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4652,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1924,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1924,Z1924⟩,⟨(R Z2744 u54 54),(R Z5625 u96 96),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3742,Z7037,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7056,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1942,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1942,Z1942⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5631 u96 96),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3994 u93 93),(R (R Z7261 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4822 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z5220 u86 86),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2943 57),Z5779,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4163 u20 20) u84 84),(R (R Z7457 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1392,(R Z4956 u78 78),Z1392,Z1392⟩,⟨Z2402,(R Z5437 u96 96),Z2402,Z2402⟩,⟨(R (R Z3260 u125 125) u128 128),Z5867,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z603,(R Z4406 u93 93),(R (R Z7723 u44 44) u108 108),Z603⟩,⟨(R u100 Z1751 100),(R Z5037 u78 78),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2589,(R Z5547 u93 93),Z2589,Z2589⟩,⟨Z3524,(R (R Z6880 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7119,(R u65 Z30 65)⟩,⟨(R u90 Z899 90),Z4712,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1987 7),(R (R Z5150 u20 20) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,Z5709,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z310 7),Z4044,Z7294,(R u7 Z310 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z4867,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5246 u86 86) u96 96),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z5801,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4183 u20 20) u84 84),(R Z7522 u28 28),(R u90 Z486 90)⟩,⟨Z1557,(R (R Z4976 u78 78) u93 93),Z1557,Z1557⟩,⟨Z2441,Z5472,Z2441,Z2441⟩,⟨Z3351,(R Z6309 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z673 u30 30),(R Z4456 u96 96),(R (R (R Z7764 u28 28) u44 44) u108 108),(R Z673 u30 30)⟩,⟨(R u100 Z1793 100),(R Z5055 u78 78),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2635,(R Z5568 u93 93),Z2635,Z2635⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7179,(R u65 Z63 65)⟩,⟨Z1032,(R Z4743 u78 78),Z1032,Z1032⟩,⟨Z2030,(R (R Z5166 u20 20) u84 84),Z2030,Z2030⟩,⟨Z2873,Z5729,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z333 71),(R Z4102 u78 78),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),Z4896,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2237 u108 108),(R Z5283 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3057 121),Z5820,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z532,(R Z4242 u86 86),(R (R Z7629 u44 44) u108 108),Z532⟩,⟨Z1614,(R Z5004 u78 78),Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),Z5493,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3422,(R Z6563 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4556,(R (R Z7819 u44 44) u108 108),(R u71 Z733 71)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2660,(R Z5585 u93 93),Z2660,Z2660⟩,⟨Z3647,(R (R Z6955 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,Z7237,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4762 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2071,(R (R Z5182 u20 20) u84 84),Z2071,Z2071⟩,⟨Z2914,Z5759,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7436,(R u71 Z365 71)⟩,⟨Z1370,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1370,Z1370⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5418 u93 93) u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5838,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z574,Z4359,(R (R Z7678 u44 44) u108 108),Z574⟩,⟨(R u65 Z1704 65),(R Z5020 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R (R Z5515 u93 93) u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,(R (R Z6789 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z775,Z4616,(R (R Z7850 u44 44) u108 108),Z775⟩,⟨Z1902,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1902,Z1902⟩,⟨(R u100 Z2700 100),(R Z5613 u96 96),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3712,Z7002,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R (R Z7064 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4684,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1950 u54 54),(R (R Z5138 u20 20) u84 84),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2771 u125 125),(R Z5637 u96 96),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z262,Z4010,(R (R Z7274 u44 44) u108 108),Z262⟩,⟨(R u71 Z1172 71),(R Z4829 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R Z5227 u86 86) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z5783,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4169 u20 20) u84 84),Z7482,(R u65 Z431 65)⟩,⟨Z1430,(R Z4963 u78 78),Z1430,Z1430⟩,⟨Z2413,Z5454,Z2413,Z2413⟩,⟨Z3319,Z5871,Z3319,Z3319⟩⟩,⟨⟨Z638,(R Z4412 u93 93),Z7732,Z638⟩,⟨Z1755,(R Z5041 u78 78),Z1755,Z1755⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5555 u93 93),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3545,Z6892,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R (R Z7141 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z935,Z4719,Z935,Z935⟩,⟨(R u7 Z1996 7),(R (R Z5154 u20 20) u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,Z5713,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7301,(R u71 Z320 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z4874,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5265 u86 86),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z5808,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z500,(R (R Z4187 u20 20) u84 84),(R (R Z7584 u44 44) u108 108),Z500⟩,⟨Z1562,(R (R Z4981 u78 78) u96 96),Z1562,Z1562⟩,⟨Z2448,Z5476,Z2448,Z2448⟩,⟨Z3375,Z6383,Z3375,Z3375⟩⟩,⟨⟨(R Z678 u30 30),(R Z4468 u96 96),Z7774,(R Z678 u30 30)⟩,⟨Z1805,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z1805,Z1805⟩,⟨Z2644,(R Z5572 u93 93),Z2644,Z2644⟩,⟨Z3614,Z6923,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7193,(R u65 Z67 65)⟩,⟨Z1049,(R Z4747 u78 78),Z1049,Z1049⟩,⟨(R Z2053 u36 36),(R (R Z5170 u20 20) u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2877,Z5735,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z337 7),(R Z4112 u78 78),(R (R Z7392 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2241,(R Z5288 u86 86),Z2241,Z2241⟩,⟨Z3069,Z5824,Z3069,Z3069⟩⟩,⟨⟨Z541,(R Z4251 u86 86),Z7634,Z541⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5008 u78 78),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5498,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3428,Z6717,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z4568,(R (R Z7827 u44 44) u108 108),(R u71 Z742 71)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5093 u20 20) u84 84),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2664,(R Z5600 u96 96),Z2664,Z2664⟩,⟨Z3670,(R Z6972 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3903 u20 20) u84 84),(R (R Z7244 u44 44) u108 108),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z4766 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2075 100),(R (R Z5186 u20 20) u84 84),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2927 u118 118),Z5763,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R Z7440 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1376,(R (R Z4926 u78 78) u86 86),Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R Z5423 u93 93),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3182 62),Z5846,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z580,Z4366,(R Z7688 u28 28),Z580⟩,⟨Z1729,(R Z5024 u78 78),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R (R Z5520 u93 93) u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3473,(R (R Z6814 u44 44) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z783,Z4628,Z783,Z783⟩,⟨Z1911,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1911,Z1911⟩,⟨(R u100 Z2709 100),(R Z5617 u96 96),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3719,Z7010,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7076,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4692,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5142 u20 20) u84 84),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2828,(R Z5641 u96 96),Z2828,Z2828⟩⟩,⟨⟨Z269,Z4026,(R (R Z7283 u44 44) u108 108),Z269⟩,⟨Z1184,(R Z4837 u96 96),Z1184,Z1184⟩,⟨Z2141,(R (R Z5234 u86 86) u93 93),Z2141,Z2141⟩,⟨(R u121 Z2961 121),Z5787,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R (R Z4174 u20 20) u84 84),Z7488,Z453⟩,⟨Z1464,(R (R Z4968 u78 78) u93 93),Z1464,Z1464⟩,⟨Z2431,Z5459,Z2431,Z2431⟩,⟨Z3326,Z6041,Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4420 u93 93),(R Z7740 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1763,(R Z5046 u78 78),Z1763,Z1763⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5559 u93 93),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3572,Z6902,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R (R Z7163 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z958,Z4727,Z958,Z958⟩,⟨(R u71 Z2012 71),(R (R Z5158 u20 20) u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,Z5718,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4065 u78 78) u93 93),Z7309,(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),Z4882,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u44 44),(R Z5271 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3033 57),Z5812,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R (R Z4204 u86 86) u96 96),Z7598,Z514⟩,⟨Z1578,(R (R Z4985 u78 78) u96 96),Z1578,Z1578⟩,⟨Z2452,Z5480,Z2452,Z2452⟩,⟨Z3382,(R Z6495 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4530,(R (R Z7783 u44 44) u108 108),(R u7 Z713 7)⟩,⟨(R u100 Z1848 100),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2649,(R Z5576 u93 93),Z2649,Z2649⟩,⟨Z3618,Z6930,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7204,(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4753 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2059,(R (R Z5174 u20 20) u84 84),Z2059,Z2059⟩,⟨Z2888,Z5745,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4120 u78 78),(R Z7413 u28 28),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z4911 u20 20) u78 78) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2316,(R Z5296 u86 86),Z2316,Z2316⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5828,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z546,Z4328,Z7642,Z546⟩,⟨(R u65 Z1689 65),(R Z5012 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z5506,Z2507,Z2507⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4584,Z7831,(R u71 Z749 71)⟩,⟨Z1874,(R (R Z5097 u20 20) u84 84),Z1874,Z1874⟩,⟨Z2668,(R Z5605 u96 96),Z2668,Z2668⟩,⟨Z3677,Z6980,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3974 u78 78),(R Z7250 u28 28),(R u100 Z185 100)⟩,⟨(R u7 Z1141 7),(R Z4782 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z5190 u20 20) u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2935 57),Z5768,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4151 u20 20) u84 84),(R Z7444 u28 28),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z4931 u78 78) u86 86),Z1381,Z1381⟩,⟨(R u62 Z2360 62),(R Z5428 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3232 u64 64),Z5852,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z589,(R Z4382 u93 93),(R (R Z7701 u44 44) u108 108),Z589⟩,⟨(R Z1735 u36 36),(R Z5029 u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2556,(R Z5538 u93 93),Z2556,Z2556⟩,⟨Z3495,(R (R Z6835 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4642,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1921,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1921,Z1921⟩,⟨(R Z2740 u54 54),(R Z5622 u96 96),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3737,(R (R Z7032 u44 44) u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,Z7084,(R u65 Z26 65)⟩,⟨Z871,Z4702,Z871,Z871⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5146 u20 20) u84 84),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2836,(R Z5647 u96 96),Z2836,Z2836⟩⟩,⟨⟨(R Z295 u78 78),Z4034,(R (R Z7288 u44 44) u108 108),(R Z295 u78 78)⟩,⟨(R Z1203 u20 20),Z4860,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2160 u44 44),(R (R Z5241 u86 86) u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5794,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4179 u20 20) u84 84),Z7510,(R u90 Z476 90)⟩,⟨(R Z1472 u30 30),(R (R Z4972 u78 78) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z5466,Z2435,Z2435⟩,⟨Z3335,Z6215,Z3335,Z3335⟩⟩,⟨⟨Z656,(R Z4443 u96 96),(R Z7757 u28 28),Z656⟩,⟨(R Z1787 u36 36),(R Z5051 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2623,(R Z5563 u93 93),Z2623,Z2623⟩,⟨Z3589,(R Z6907 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7170,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z4738 u78 78) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5162 u20 20) u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,Z5724,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z329 71),(R Z4084 u78 78),Z7341,(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z4888,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R Z5276 u86 86),Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z5816,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z522,(R Z4230 u86 86),(R (R Z7614 u44 44) u108 108),Z522⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z4989 u78 78) u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2463,Z5487,Z2463,Z2463⟩,⟨Z3388,Z6527,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4544,(R (R Z7792 u44 44) u108 108),(R u7 Z720 7)⟩,⟨(R u100 Z1856 100),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2656,(R Z5580 u93 93),Z2656,Z2656⟩,⟨Z3635,Z6940,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,Z7229,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z4758 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R (R Z5178 u20 20) u84 84),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5751,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4131 u20 20) u84 84),Z7428,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z4915 u20 20) u78 78) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z5305 u86 86),Z2334,Z2334⟩,⟨(R (R Z3119 u122 122) u128 128),Z5833,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z557,Z4340,(R (R Z7669 u44 44) u108 108),Z557⟩,⟨(R u65 Z1698 65),(R Z5016 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R (R Z5511 u93 93) u96 96),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3451,(R (R Z6760 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z770,Z4606,(R (R Z7843 u44 44) u108 108),Z770⟩,⟨Z1894,(R (R Z5101 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2694,(R Z5609 u96 96),Z2694,Z2694⟩,⟨Z3696,Z6991,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3979 u20 20) u84 84),(R Z7255 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z4812,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R (R Z5209 u86 86) u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z5773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4159 u20 20) u84 84),(R Z7450 u28 28),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z4936 u78 78) u86 86),Z1388,Z1388⟩,⟨(R u62 Z2367 62),(R Z5433 u96 96),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3254,Z5860,Z3254,Z3254⟩⟩,⟨⟨(R Z596 u108 108),(R Z4399 u93 93),(R (R Z7708 u44 44) u108 108),(R Z596 u108 108)⟩,⟨Z1744,(R Z5033 u78 78),Z1744,Z1744⟩,⟨(R Z2581 u54 54),(R Z5543 u93 93),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3505,(R (R Z6852 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z811,Z4656,Z811,Z811⟩,⟨Z1925,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1925,Z1925⟩,⟨Z2757,(R Z5626 u96 96),Z2757,Z2757⟩,⟨Z3756,(R Z7043 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7058 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1945 u54 54),(R (R (R Z5124 u20 20) u84 84) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5632 u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3996 u93 93),Z7262,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4824 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5221 u86 86),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z5780,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4164 u20 20) u84 84),(R (R Z7470 u44 44) u108 108),(R u65 Z427 65)⟩,⟨Z1393,(R Z4958 u78 78),Z1393,Z1393⟩,⟨Z2404,(R Z5438 u96 96),Z2404,Z2404⟩,⟨(R (R Z3261 u125 125) u128 128),Z5868,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R Z4407 u93 93),(R (R Z7727 u44 44) u108 108),Z609⟩,⟨(R u100 Z1752 100),(R Z5038 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2590,(R Z5548 u93 93),Z2590,Z2590⟩,⟨Z3527,Z6885,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R (R Z7124 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),Z4714,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1990 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z5710,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z317 7),Z4046,Z7295,(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4868,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5258 u86 86),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z5802,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4184 u20 20) u84 84),(R (R Z7535 u44 44) u108 108),(R Z488 u78 78)⟩,⟨Z1558,(R (R Z4977 u78 78) u93 93),Z1558,Z1558⟩,⟨Z2443,Z5473,Z2443,Z2443⟩,⟨Z3352,(R (R Z6335 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z675 u30 30),(R Z4459 u96 96),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z675 u30 30)⟩,⟨(R u100 Z1794 100),(R Z5056 u78 78),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2640,(R Z5569 u93 93),Z2640,Z2640⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R (R Z7184 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1038,(R Z4744 u78 78),Z1038,Z1038⟩,⟨Z2044,(R (R Z5167 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2874,Z5730,Z2874,Z2874⟩⟩,⟨⟨Z334,(R Z4104 u78 78),Z7364,Z334⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4899,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2238 u108 108),(R Z5285 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3058 121),Z5821,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4244 u86 86),Z7630,Z535⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5005 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5494,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3424,Z6589,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4560,Z7821,(R u71 Z736 71)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2661,(R Z5586 u93 93),Z2661,Z2661⟩,⟨Z3649,Z6957,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R Z7238 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4763 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2072,(R (R Z5183 u20 20) u84 84),Z2072,Z2072⟩,⟨Z2923,Z5760,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4137 u20 20) u84 84) u96 96),Z7437,(R u71 Z366 71)⟩,⟨Z1372,(R (R (R Z4920 u20 20) u78 78) u84 84),Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5420 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5841,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z575,Z4360,(R (R Z7683 u44 44) u108 108),Z575⟩,⟨Z1706,(R Z5021 u78 78),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R (R Z5516 u93 93) u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,Z6791,Z3469,Z3469⟩⟩,⟨⟨Z777,Z4618,(R (R Z7851 u44 44) u108 108),Z777⟩,⟨Z1903,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1903,Z1903⟩,⟨Z2703,(R Z5614 u96 96),Z2703,Z2703⟩,⟨Z3713,(R (R Z7005 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7070,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R (R Z5139 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2825,(R Z5638 u96 96),Z2825,Z2825⟩⟩,⟨⟨Z263,Z4014,Z7276,Z263⟩,⟨(R u71 Z1174 71),(R Z4832 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R Z5229 u86 86) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z5784,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R Z4170 u20 20) u84 84),(R (R Z7483 u44 44) u108 108),Z436⟩,⟨(R u90 Z1436 90),(R Z4964 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2428,Z5456,Z2428,Z2428⟩,⟨Z3320,Z5872,Z3320,Z3320⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4414 u93 93),(R Z7734 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,(R Z5043 u78 78),Z1756,Z1756⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5556 u93 93),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z7142,Z35⟩,⟨(R Z938 u20 20),Z4720,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z5714,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4056 u78 78) u86 86),(R (R Z7303 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1235,Z4875,Z1235,Z1235⟩,⟨Z2189,(R Z5266 u86 86),Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z5809,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,(R (R Z4188 u20 20) u84 84),Z7586,Z503⟩,⟨Z1563,(R (R Z4982 u78 78) u96 96),Z1563,Z1563⟩,⟨Z2449,Z5477,Z2449,Z2449⟩,⟨Z3376,(R (R Z6387 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4516,(R (R Z7778 u44 44) u108 108),Z705⟩,⟨Z1817,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1817,Z1817⟩,⟨Z2645,(R Z5573 u93 93),Z2645,Z2645⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7198 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1062,(R Z4749 u78 78),Z1062,Z1062⟩,⟨(R Z2055 u36 36),(R (R Z5171 u20 20) u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z5736,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R Z4114 u78 78),(R (R Z7393 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2295,(R Z5289 u86 86),Z2295,Z2295⟩,⟨Z3071,Z5825,Z3071,Z3071⟩⟩,⟨⟨Z543,(R Z4252 u86 86),Z7637,Z543⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5009 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5500,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3430,Z6719,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z4570,(R (R Z7828 u44 44) u108 108),(R u71 Z745 71)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5094 u20 20) u84 84),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2665,(R Z5601 u96 96),Z2665,Z2665⟩,⟨Z3671,Z6973,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3918 u93 93),Z7246,(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z4767 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R (R Z5187 u20 20) u84 84),Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),Z5765,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4146 u20 20) u84 84),Z7441,(R u71 Z370 71)⟩,⟨Z1377,(R (R Z4927 u78 78) u86 86),Z1377,Z1377⟩,⟨(R u62 Z2354 62),(R Z5424 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z5848,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z583,Z4368,(R (R (R Z7693 u28 28) u44 44) u108 108),Z583⟩,⟨Z1731,(R Z5026 u78 78),Z1731,Z1731⟩,⟨(R u121 Z2548 121),(R Z5532 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3475,Z6818,Z3475,Z3475⟩⟩,⟨⟨Z791,Z4632,Z791,Z791⟩,⟨Z1914,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1914,Z1914⟩,⟨(R Z2714 u84 84),(R Z5619 u96 96),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3722,(R (R Z7018 u44 44) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R (R Z7078 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4694,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u118 118),(R (R Z5143 u20 20) u84 84),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2830,(R Z5642 u96 96),Z2830,Z2830⟩⟩,⟨⟨Z270,Z4028,Z7285,Z270⟩,⟨Z1191,Z4849,Z1191,Z1191⟩,⟨Z2154,(R (R Z5236 u86 86) u96 96),Z2154,Z2154⟩,⟨(R u121 Z2962 121),Z5790,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4176 u20 20) u84 84),(R Z7502 u28 28),(R Z461 u26 26)⟩,⟨(R Z1469 u30 30),(R (R Z4969 u78 78) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2432,Z5462,Z2432,Z2432⟩,⟨Z3327,Z6043,Z3327,Z3327⟩⟩,⟨⟨(R Z651 u93 93),(R Z4428 u96 96),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z651 u93 93)⟩,⟨Z1765,(R Z5047 u78 78),Z1765,Z1765⟩,⟨Z2613,(R Z5560 u93 93),Z2613,Z2613⟩,⟨Z3574,Z6903,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R (R Z7167 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z961,Z4728,Z961,Z961⟩,⟨(R u71 Z2013 71),(R (R Z5159 u20 20) u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z5719,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4068 u78 78) u93 93),(R Z7322 u28 28),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4883,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2213 u44 44),(R Z5272 u86 86),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3034 57),Z5813,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4216 u86 86),(R (R Z7601 u44 44) u108 108),Z515⟩,⟨Z1597,(R (R Z4986 u78 78) u96 96),Z1597,Z1597⟩,⟨Z2453,Z5482,Z2453,Z2453⟩,⟨Z3384,Z6497,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4532,(R (R Z7787 u44 44) u108 108),(R u7 Z714 7)⟩,⟨(R u100 Z1850 100),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2651,(R Z5577 u93 93),Z2651,Z2651⟩,⟨Z3619,Z6934,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3876,(R (R Z7211 u44 44) u108 108),Z87⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z4754 u20 20) u84 84) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2061 100),(R (R Z5175 u20 20) u84 84),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2897,Z5746,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4122 u20 20) u84 84) u86 86),(R (R Z7419 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1341,(R (R (R Z4912 u20 20) u78 78) u84 84),Z1341,Z1341⟩,⟨Z2318,(R Z5300 u86 86),Z2318,Z2318⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z5829,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z547,Z4330,(R Z7650 u28 28),Z547⟩,⟨(R u65 Z1692 65),(R Z5013 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5507,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,(R (R Z6744 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),Z4586,(R (R Z7837 u44 44) u108 108),(R u71 Z751 71)⟩,⟨Z1876,(R (R Z5098 u20 20) u84 84),Z1876,Z1876⟩,⟨Z2671,(R Z5606 u96 96),Z2671,Z2671⟩,⟨Z3689,Z6983,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3976 u78 78),(R Z7251 u28 28),(R Z188 u84 84)⟩,⟨(R u7 Z1143 7),(R Z4799 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5191 u20 20) u84 84),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),Z5769,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4152 u20 20) u84 84),(R Z7446 u28 28),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z4933 u78 78) u86 86),Z1384,Z1384⟩,⟨(R u62 Z2362 62),(R Z5429 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3233 u64 64),Z5855,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z593,(R Z4386 u93 93),Z7702,Z593⟩,⟨(R u100 Z1740 100),(R Z5030 u78 78),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2560,(R Z5539 u93 93),Z2560,Z2560⟩,⟨Z3498,(R Z6839 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4644,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1922,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1922,Z1922⟩,⟨(R Z2741 u54 54),(R Z5623 u96 96),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3738,(R (R Z7033 u44 44) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7107,(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4706,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1981 7),(R (R Z5147 u20 20) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,(R Z5648 u96 96),Z2837,Z2837⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4036,(R (R Z7289 u44 44) u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1205 u20 20),Z4861,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2161,(R (R Z5242 u86 86) u96 96),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5796,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4180 u20 20) u84 84),Z7513,(R u90 Z480 90)⟩,⟨Z1553,(R (R Z4973 u78 78) u93 93),Z1553,Z1553⟩,⟨Z2437,Z5467,Z2437,Z2437⟩,⟨Z3337,(R (R Z6217 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4444 u96 96),(R (R (R Z7759 u28 28) u44 44) u108 108),Z657⟩,⟨(R Z1788 u36 36),(R Z5052 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2625,(R Z5564 u93 93),Z2625,Z2625⟩,⟨Z3591,(R (R Z6913 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7172,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z4740 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5163 u20 20) u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,Z5725,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),(R Z4092 u78 78),Z7344,(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z4889,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R Z5279 u86 86),Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z5817,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,(R Z4232 u86 86),Z7615,Z525⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z4990 u78 78) u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5488,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3390,(R Z6533 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4546,(R (R Z7793 u44 44) u108 108),(R u7 Z722 7)⟩,⟨(R u100 Z1857 100),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2657,(R Z5582 u93 93),Z2657,Z2657⟩,⟨Z3642,Z6941,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,Z7233,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z4759 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u100 Z2068 100),(R (R Z5179 u20 20) u84 84),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5752,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4132 u20 20) u84 84),Z7429,(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z4916 u20 20) u78 78) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5308 u86 86),Z2336,Z2336⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z5835,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4344,Z7671,(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R Z5017 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R (R Z5512 u93 93) u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3452,Z6762,Z3452,Z3452⟩⟩,⟨⟨Z771,Z4610,(R (R Z7844 u44 44) u108 108),Z771⟩,⟨Z1898,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z1898,Z1898⟩,⟨(R u100 Z2695 100),(R Z5610 u96 96),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3707,(R Z6992 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3980 u20 20) u84 84),Z7257,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4813 u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z5213 u86 86),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),Z5775,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4160 u20 20) u84 84),(R Z7451 u28 28),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z4952 u78 78) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2368 62),(R Z5434 u96 96),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3257,Z5862,Z3257,Z3257⟩⟩,⟨⟨(R Z597 u108 108),(R Z4400 u93 93),(R (R Z7714 u44 44) u108 108),(R Z597 u108 108)⟩,⟨Z1746,(R Z5034 u78 78),Z1746,Z1746⟩,⟨(R Z2582 u54 54),(R Z5544 u93 93),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3506,(R (R Z6865 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),Z4660,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1928,Z1928⟩,⟨Z2758,(R Z5628 u96 96),Z2758,Z2758⟩,⟨Z3758,(R (R Z7049 u44 44) u108 108),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38553 ok38553)
