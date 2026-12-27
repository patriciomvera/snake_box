import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s32169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 1117012568046256204) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 1103503967784779846) (lf 15503777987) (lf 15503777987)) (lf 2040049)) (node (node (lf 42334217805837) (lf 918820090991149084) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 1117021365884239974) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 693631313797922828) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 14161207443) (lf 131956025802792) (lf 14161207443) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 1130488178931875862) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191327264458147414166) (lf 8191237155624174780436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260687)) (node (node (lf 120407060603027) (lf 1080990366486544436) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548461) (lf 1130525563267301412) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973774) (lf 6789194542823244169252) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439))) (node (node (node (lf 1597573) (lf 123156845395979) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1117012568583127124) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 5682227753418909384712) (lf 1663051) (lf 1663051)) (lf 16175177963)) (node (node (lf 918828892453707908) (lf 7527091322972686172188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 1130504670667014152) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 14295474325) (lf 8486313016404165951532) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 1103500666028621846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 909809593470238742) (lf 1777879) (lf 1777879)) (lf 3326235)) (node (node (lf 86322065875085) (lf 1080980471015964726) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 1130522264866586662) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 7969822193439333613606) (lf 6913024035) (lf 6913024035)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 1053954470104891403) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 136354475982934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 7453277314084833198088) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090855)) (node (node (lf 1302663) (lf 1117012564825030684) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 137998104789004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 8781541968785162420236) (lf 48933972254741) (lf 48933972254741)) (lf 1810621)) (node (node (lf 14429905047) (lf 1080990365949673516) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 1130525562596212762) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 6789149501329412243482) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440941)) (node (node (lf 4228112411) (lf 1080989267109118006) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1130525564072607792) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 972874282441506864) (lf 15369543845) (lf 15369543845)) (lf 3490139))) (node (node (node (lf 581639) (lf 16107962503) (lf 581639) (lf 581639)) (node (lf 15772115117) (lf 1035953273654001764) (lf 15772115117) (lf 15772115117)) (node (lf 130305886871693) (lf 8781316788803793485836) (lf 130305886871693) (lf 130305886871693)) (lf 679987)) (node (node (lf 5436088337) (lf 954862082686615592) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 134700106776596) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 828743699054985236) (lf 47834326425623) (lf 47834326425623)) (lf 3350935)) (node (node (lf 118759605059732) (lf 1117009267900710964) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814629402) (lf 1130494776941264932) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 828753594659684384) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 1335331) (lf 1117012566838296634) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 1130514569895690302) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 999907975236288582) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)))) (node (node (node (node (lf 548869) (lf 136349911056395) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 131956429389900) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 138002265931850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 199018987479138)) (node (node (lf 81000834017453136398098442) (lf 1026906483658653724) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12684992677) (lf 1130480481410842632) (lf 12684992677) (lf 12684992677)) (node (lf 13893198023) (lf 747674506507845644) (lf 13893198023) (lf 13893198023)) (lf 2007253)) (node (node (lf 1220629) (lf 128657893703720) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1130493676490096662) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 693636811356061718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227925)) (node (node (lf 120409073868947) (lf 136355549446196) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 1130500274633703462) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926440472734) (lf 828752496758816804) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511))) (node (node (node (lf 1335443) (lf 136350984929291) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 136354475966548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 6051198663690790535176) (lf 58829979623499) (lf 58829979623499)) (lf 16175177957)) (node (node (lf 647185) (lf 8633913981795782049820) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 1103492968507588616) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 7231871351402665394188) (lf 14430150867) (lf 14430150867)) (lf 1121531563521802424)) (node (node (lf 117108525670533) (lf 1116994973712465964) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 137999044313114) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 747682203089240090) (lf 15101272277) (lf 15101272277)) (lf 3178785)) (node (node (lf 846763051944411276) (lf 1080981570527608886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104466222612656) (lf 1130504673351368752) (lf 104466222612656) (lf 104466222612656)) (node (lf 15369789603) (lf 8191237165519779430438) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 1053958868151468043) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 1117021364810498134) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173263995074) (lf 666609712812425228) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1080995317913796782)) (node (node (lf 1695903) (lf 131956428996636) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 1103483073171226636) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 999876089399083020) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 909375)) (node (node (lf 10134659209) (lf 1008906384169156660) (lf 10134659209) (lf 10134659209)) (node (lf 31339772813353) (lf 137999849668640) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066955) (lf 792718202181648410) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 6375858207) (lf 1117019163639726134) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1103490772705525816) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 882806687403638840) (lf 61029808136231) (lf 61029808136231)) (lf 3342687))) (node (node (node (lf 1630343) (lf 1053967664244621323) (lf 1630343) (lf 1630343)) (node (lf 102266259734690) (lf 131956832206950) (lf 102266259734690) (lf 102266259734690)) (node (lf 990904631520952460) (lf 7305586270103599759372) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007267)) (node (node (lf 11879456905) (lf 131953609588776) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 1103473178103300116) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 972858889278324756) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 1269787) (lf 1080981570393391156) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 1130504672546062372) (lf 12819341499) (lf 12819341499)) (node (lf 14832804045) (lf 1071953475719790624) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 12013838499) (lf 1117018064396517434) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 1130534361105285182) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 8781623067663315697738) (lf 131407143297191) (lf 131407143297191)) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 117656804573224) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 1080990368097157196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777863) (lf 134705073340496) (lf 1777863) (lf 1777863)) (lf 16040960235)) (node (node (lf 112711552868493) (lf 8412490002516081475612) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 1130488177992351752) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 891789696731185164) (lf 16040714439) (lf 16040714439)) (lf 974935)) (node (node (lf 10182981046450943836164) (lf 131956831207464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 1130504671606538262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 23086178388) (lf 6789149499130388987926) (lf 23086178388) (lf 23086178388)) (lf 3227927)) (node (node (lf 981886983818403986) (lf 7896125297933001785398) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341807) (lf 1103489671985922086) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095064) (lf 8191327236412815376420) (lf 123709958095064) (lf 123709958095064)) (lf 3342667))) (node (node (node (lf 1089541) (lf 136351521865739) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1117021364676280404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 6125057697579801018376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906676909)) (node (node (lf 385055) (lf 8486421093999130017820) (lf 385055) (lf 385055)) (node (lf 1433767) (lf 1103500665089097736) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 7453277316283856453644) (lf 14698602707) (lf 14698602707)) (lf 2056429)) (node (node (lf 10256632915856606773254) (lf 1117009267363840044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1130500273828397082) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 882790193923620890) (lf 16711950553) (lf 16711950553)) (lf 3293473)) (node (node (lf 8117414155484147122316) (lf 8634058111277509328950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12617973936) (lf 1130512369932877872) (lf 12617973936) (lf 12617973936)) (node (lf 15772442819) (lf 8191264187117543702566) (lf 15772442819) (lf 15772442819)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 136353804247126) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 131956429504602) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 6789068428839538032652) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 1140957193) (lf 8634112140179386712092) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 1130512367516958732) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 6125012668180596998164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162371)) (node (node (lf 14563860617) (lf 8633913994989921583156) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 138001460477984) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 7305793443383040573466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309873)) (node (node (lf 12819095703) (lf 8043699252721969889338) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 138001057972280) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 891820483728162884) (lf 16040911075) (lf 16040911075)) (lf 3457381))) (node (node (node (lf 9740061023700435124228) (lf 136354877718539) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128655344124066) (lf 16644964576) (lf 128655344124066) (lf 128655344124066)) (node (lf 1062970472097415308) (lf 693631310576697356) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023651)) (node (node (lf 1812111379) (lf 136351924568104) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1103486372243030036) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7231862348601457147924) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 50029859659795) (lf 1117012566435643444) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819325083) (lf 1103490771363348516) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 108857020432416) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 15235080355) (lf 1117021362931449914) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1103500669115629636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16711999717) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16106455051) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1008923978502946900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564237449) (lf 1103512765085892696) (lf 14564237449) (lf 14564237449)) (lf 16040943843)) (node (node (lf 774704907479523460) (lf 8412526031313100505116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709976289488437388) (lf 1130493675550572552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513254010252525584) (lf 1071933684510359564) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 16644964392) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1130512368188047382) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 7453367393773962166294) (lf 14564384981) (lf 14564384981)) (lf 3162395)) (node (node (lf 18143888236557) (lf 8486421108292781178934) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1103492970520854566) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 7231952430489609371686) (lf 1859683) (lf 1859683)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 1053944576446644282) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1026943874704900182) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 6494001586253917896712) (lf 129206375243971) (lf 129206375243971)) (lf 7449960551)) (node (node (lf 1187975) (lf 1117009266290098204) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1103463281961631756) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8191183108030599725068) (lf 14698569875) (lf 14698569875)) (lf 2007261)) (node (node (lf 12282159251) (lf 1053965469650599980) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 1130512368456482842) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 1071941381091754010) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 2214846487) (lf 1035951071812173878) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 138000521101360) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 8781623047872106397734) (lf 195719848542244) (lf 195719848542244)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 136354072313867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550791341) (lf 1117019166055645274) (lf 12550791341) (lf 12550791341)) (node (lf 1495237412451287052) (lf 7453151215494289850380) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177905)) (node (node (lf 2214731785) (lf 1117021360918183964) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1130525561656688652) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 693635711844433940) (lf 1761367) (lf 1761367)) (lf 3227907)) (node (node (lf 14564139157) (lf 1080976072835170356) (lf 14564139157) (lf 14564139157)) (node (lf 16711622837) (lf 16844980256) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 972862187813601306) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473717)) (node (node (lf 1297054836638056464) (lf 8634031091878768312378) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931139) (lf 1103512762938409016) (lf 13758931139) (lf 13758931139)) (node (lf 16040911015) (lf 1071964470836330564) (lf 16040911015) (lf 16040911015)) (lf 3408231))) (node (node (node (lf 106507) (lf 16644964363) (lf 106507) (lf 106507)) (node (lf 164929965760548) (lf 1080992568731058276) (lf 164929965760548) (lf 164929965760548)) (node (lf 6376005711) (lf 7010456379322219577356) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 12013707411) (lf 136353669611560) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 134700107169812) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 6494001592850987663380) (lf 122609976533143) (lf 122609976533143)) (lf 3326221)) (node (node (lf 85232590831888008332066826) (lf 136354475704372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 134701180911652) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195727) (lf 130849266335776) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 55528894275619) (lf 8043744298613848326220) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504854511622) (lf 134703462613062) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2040039) (lf 3539315))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1026943874033811532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430101703) (lf 1130525565549002822) (lf 14430101703) (lf 14430101703)) (lf 136355549855972)) (node (node (lf 80999653353768227677749252) (lf 954848888546983964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686309) (lf 136355549855846) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 7969687071156861091852) (lf 6375989319) (lf 6375989319)) (lf 9224480056518695862450)) (node (node (lf 12013756563) (lf 136354072313896) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 134700240994326) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 8781532965983954173972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293455)) (node (node (lf 120409073885339) (lf 1117019163505508404) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548445) (lf 1103512761596231716) (lf 1548445) (lf 1548445)) (node (lf 8265145767599913156766) (lf 7453277329477995986980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591))) (node (node (node (lf 1204359) (lf 1026915279751708683) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1026943874570682452) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033081294923) (lf 630578716770140168) (lf 50033081294923) (lf 50033081294923)) (lf 15906726117)) (node (node (lf 139275) (lf 1008906382558543900) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1130507969201946632) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 7453223273088327909388) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 12147925125) (lf 1080962878158569516) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 1103503964563554326) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 8191264178321450680342) (lf 16711885015) (lf 16711885015)) (lf 3375389)) (node (node (lf 121506572230805) (lf 1117009268034928694) (lf 121506572230805) (lf 121506572230805)) (node (lf 860289795624386718) (lf 1103503965637296166) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 8191183122324250886182) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 4630814725) (lf 131955086163979) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1117018066275565654) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300482) (lf 8191327221019652587528) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192090831)) (node (node (lf 1433735) (lf 1026943870812586012) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 1103472078054785036) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522516036) (lf 8191264172823892541452) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1126034063100707004)) (node (node (lf 100615985488019) (lf 1117019162968637484) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1130534358689366042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 7453232287984164061210) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 6375596059) (lf 1117018064128081974) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1130534360165761072) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1071953475720052784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463))) (node (node (node (lf 1122439) (lf 16107962379) (lf 1122439) (lf 1122439)) (node (lf 12550791331) (lf 1053967672163516516) (lf 12550791331) (lf 12550791331)) (node (lf 121509793800333) (lf 5682272791614206427148) (lf 121509793800333) (lf 121509793800333)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 1035926877187244072) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 137998641659924) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 855765297221861396) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 972878684649324680) (lf 1008923976355463220) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 172627486793754) (lf 1103478676735262756) (lf 172627486793754) (lf 172627486793754)) (node (lf 15101305045) (lf 909818389160312864) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 2617548835) (lf 1053965470590124090) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 138001460625470) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526567) (lf 1071965570347958342) (lf 131407143526567) (lf 131407143526567)) (lf 3441003)))) (node (node (node (node (lf 155655) (lf 94560953106443) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 136354475901004) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253893) (lf 1130525565817438282) (lf 14564253893) (lf 14564253893)) (lf 199018987479114)) (node (node (lf 86321394720901) (lf 131951864643612) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611185293) (lf 1103463281693196296) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 828739301008474124) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 46732801187861) (lf 16107962408) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 1130494776001740822) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8781343815899115896854) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 837756402579759250) (lf 8633913996089433210934) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564735) (lf 1103483074916057126) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 8191183121224739258404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342663))) (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1117018066141347924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 6124985639985762959368) (lf 58829979607107) (lf 58829979607107)) (lf 16175177933)) (node (node (lf 385035) (lf 1116994972638724124) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1130514566271811592) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7453232280287582666764) (lf 14698586323) (lf 14698586323)) (lf 2056427)) (node (node (lf 117110136283269) (lf 1008918478260371500) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 1103472078994309146) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777877) (lf 792718200034033690) (lf 1777877) (lf 1777877)) (lf 3211553)) (node (node (lf 990878240020267148) (lf 1117010367546572854) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12752224440) (lf 1130507971886301232) (lf 12752224440) (lf 12752224440)) (node (lf 15772475619) (lf 8781532975879558823974) (lf 15772475619) (lf 15772475619)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 131955623100427) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 136355549724758) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 6051198665889813790732) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 136354475507740) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 1130504670935449612) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 1071933684510752780) (lf 121510599237829) (lf 121510599237829)) (lf 778303)) (node (node (lf 12416376981) (lf 1080963978207084596) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 138000520839200) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 7969786158045244817434) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 10671579287) (lf 1080992565644050486) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1130512370469748792) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 8191246182614638837816) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795))) (node (node (node (lf 1122313) (lf 131956696973323) (lf 1122313) (lf 1122313)) (node (lf 128654538801314) (lf 136354878718054) (lf 128654538801314) (lf 128654538801314)) (node (lf 1062962225558880396) (lf 7453160222693544607756) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007251)) (node (node (lf 96766755176584) (lf 136351656099880) (lf 96766755176584) (lf 96766755176584)) (node (lf 12148170899) (lf 1130494775867523092) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 6125057704176870785044) (lf 135804653084887) (lf 135804653084887)) (lf 3293449)) (node (node (lf 50029859676187) (lf 1117010367412355124) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 1103486373316771876) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 909834881834975264) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 15235063971) (lf 1080990366889197626) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1103490773510832196) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 1071975465952673872) (lf 135805189808295) (lf 135805189808295)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 15033491496) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 1117019165116121164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253833) (lf 138003608223824) (lf 14564253833) (lf 14564253833)) (lf 15906726115)) (node (node (lf 95118293049477) (lf 1116987276057215004) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 134699301470216) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 909804095509102604) (lf 16040845519) (lf 16040845519)) (lf 974903)) (node (node (lf 10537312403) (lf 136354877718568) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 1130507970141470742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 792716003158392854) (lf 123709622509781) (lf 123709622509781)) (lf 3277079)) (node (node (lf 981886983952621714) (lf 8043699250522946633782) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228309039) (lf 1130511269750145062) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 6789194543922755797030) (lf 15101313244) (lf 15101313244)) (lf 3375437))) (node (node (node (lf 872488965) (lf 963870384875814966) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 136355549708372) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416455883) (lf 6493992579054663139336) (lf 120410416455883) (lf 120410416455883)) (lf 15906480301)) (node (node (lf 647199) (lf 1117004868243521564) (lf 647199) (lf 647199)) (node (lf 1564847) (lf 1103503963624030216) (lf 1564847) (lf 1564847)) (node (lf 14430134467) (lf 7231952416195958210572) (lf 14430134467) (lf 14430134467)) (lf 2056413)) (node (node (lf 10256777031044682629126) (lf 1117010366875484204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 1130504671874973722) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 891797393312579610) (lf 2040025) (lf 2040025)) (lf 3326241)) (node (node (lf 990895282651824268) (lf 1080983769550897206) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1597507) (lf 1103492971191943216) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 8781559997477323096102) (lf 15772442787) (lf 15772442787)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 123159932780555) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 136354476015706) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349)) (node (node (lf 2214731789) (lf 1080990364875931676) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 1103492968776024076) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 6789095454835348815892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3187075)) (node (node (lf 14564139159) (lf 1116994974249336884) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 134703328296992) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 8781532969282489057306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326257)) (node (node (lf 14966579351) (lf 8486421110491804434490) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 1103500668310323256) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007335) (lf 8781541999571487998020) (lf 15504007335) (lf 15504007335)) (lf 3506533))) (node (node (node (lf 1188972292932182022) (lf 131957099675659) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1417261) (lf 8634112179761805312100) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (lf 2023635)) (node (node (lf 1812127763) (lf 131955086164008) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1130507970007253012) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 7305649324896429572116) (lf 122609976631447) (lf 122609976631447)) (lf 3244301)) (node (node (lf 50031738740763) (lf 1026943872423198772) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824091) (lf 1130512369127571492) (lf 12550824091) (lf 12550824091)) (node (lf 6376087639) (lf 111056043720736) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 1466531) (lf 136355549495354) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1130525565414785092) (lf 1630279) (lf 1630279)) (lf 1892581) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 16643325963) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8486466160781729382484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613961) (lf 1130534362850115672) (lf 1613961) (lf 1613961)) (lf 16040943819)) (node (node (lf 918820095555379332) (lf 8486313007608072929308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 1103473177297993736) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525584) (lf 6125057699778824273932) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16712130791)) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1130514567211335702) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 882787995705966614) (lf 15101272279) (lf 15101272279)) (lf 3195163)) (node (node (lf 15944730714125) (lf 8633995060882726027318) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1130514568285077542) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 7305739406784581795878) (lf 6913040483) (lf 6913040483)) (lf 3539277))) (node (node (node (lf 1409392645) (lf 131953878056971) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1035951073959657558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 6789149491433807593480) (lf 129207314784459) (lf 129207314784459)) (lf 7449960527)) (node (node (lf 1302673) (lf 8486466129995403804700) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1130484879725854732) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 8781478918390379118604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007229)) (node (node (lf 14429642899) (lf 131956429127724) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 1130514567479771162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 6789140494130157486106) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 4228128799) (lf 1053965470321688630) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1103500667773452336) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 8781650069469870669862) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067))) (node (node (node (lf 73735) (lf 125359359058020) (lf 73735) (lf 73735)) (node (lf 15772016813) (lf 1080992568059969626) (lf 15772016813) (lf 15772016813)) (node (lf 121509793849541) (lf 666609716033650700) (lf 121509793849541) (lf 121509793849541)) (lf 132507124990128)) (node (node (lf 3288473609) (lf 136355549249564) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1130534357749841932) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7969687075554907602964) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 14564139145) (lf 1117004869854134324) (lf 14564139145) (lf 14564139145)) (node (lf 2039993) (lf 138003608223776) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 1071941381092147226) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 1297054836638056464) (lf 1080980471284400186) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14295802051) (lf 1130534360702631992) (lf 14295802051) (lf 14295802051)) (node (lf 16577781959) (lf 8781623064364780814404) (lf 16577781959) (lf 16577781959)) (lf 3424615))) (node (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1117021365750022244) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 7231817308207136849932) (lf 7449747535) (lf 7449747535)) (lf 2056371)) (node (node (lf 14161191059) (lf 131955757334568) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 1103500665894404116) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 6789149498030877360148) (lf 135804653068439) (lf 135804653068439)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 1080989266974900276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 137999715794980) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 6494001601647080685604) (lf 123710025162959) (lf 123710025162959)) (lf 3227973)) (node (node (lf 29140078370853) (lf 8412679180088710447180) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 138001997496390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712081637) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1035951073288568908) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909063) (lf 1130534361642156102) (lf 15503909063) (lf 15503909063)) (lf 1925227)) (node (node (lf 81000833945388945089052676) (lf 981870486713860124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 136355549888618) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (lf 2040053)) (node (node (lf 14161240211) (lf 125359358771240) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 137998775877654) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076770979996205891734) (lf 909808493958610964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326223)) (node (node (lf 102815008776339) (lf 1080992565509832756) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 1130534359360454692) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973726) (lf 7010591500505180471332) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227975))) (node (node (node (lf 1335431) (lf 1053936877918584843) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 1053965472334954580) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 5682263782215928414216) (lf 50032947060803) (lf 50032947060803)) (lf 15906726093)) (node (node (lf 253969) (lf 1080963976596471836) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8781388846397831544844) (lf 6107603027) (lf 6107603027)) (lf 16577650871)) (node (node (lf 14295408773) (lf 1116991675177533484) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1130525562327777302) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 1071939182068891670) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 103914386186381) (lf 8043744286519220420662) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341489) (lf 1130525563401519142) (lf 12819341489) (lf 12819341489)) (node (lf 15772459235) (lf 8781478932684030279718) (lf 15772459235) (lf 15772459235)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 136353132675083) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1080990368768245846) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576194228418) (lf 5534689831825006821388) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090799)) (node (node (lf 1695879) (lf 1035951070067343388) (lf 1695879) (lf 1695879)) (node (lf 1369121227842846736) (lf 1130493675819008012) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1531272257522515988) (lf 8781559983183671934988) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 974943)) (node (node (lf 118209782145171) (lf 1117021361991925804) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 134701180551200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 8191102050933888303130) (lf 122610379350171) (lf 122610379350171)) (lf 3506477)) (node (node (lf 4228112407) (lf 8634112154473037873206) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1130507972423172152) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8781623053369664536624) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1237127) (lf 16644833415) (lf 1237127) (lf 1237127)) (node (lf 15772115119) (lf 131956697989220) (lf 15772115119) (lf 15772115119)) (node (lf 130305886822541) (lf 675616912067182604) (lf 130305886822541) (lf 130305886822541)) (lf 2023669)) (node (node (lf 9731940489) (lf 136351521865768) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1103472078591655956) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 882786895388737556) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 118759605059720) (lf 8486466143189543338036) (lf 118759605059720) (lf 118759605059720)) (node (lf 172627285393434) (lf 1130500274499485732) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101305037) (lf 91264834125856) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 11208532131) (lf 131956429242426) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 1103500668712976446) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 8781623065464292442182) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 98959536488459) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 8486529206778466173004) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630405) (lf 1130534361910591562) (lf 1630405) (lf 1630405)) (lf 199018786078794)) (node (node (lf 95118293082253) (lf 136349911154716) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218149) (lf 1103464381204840456) (lf 15906218149) (lf 15906218149)) (node (lf 16040714443) (lf 855760899175350284) (lf 16040714443) (lf 16040714443)) (lf 2023543)) (node (node (lf 46732801122309) (lf 16644833320) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 1130500273559961622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189121973370964) (lf 82468741054486) (lf 189121973370964) (lf 189121973370964)) (lf 3162391)) (node (node (lf 981871590655615122) (lf 1080966177364590646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576148527) (lf 1130504672680280102) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 7453340379872779288612) (lf 123710025212121) (lf 123710025212121)) (lf 3162443))) (node (node (node (lf 1597603) (lf 1053941275965161483) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1080990368634028116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 6493920521460625080328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177901)) (node (node (lf 647179) (lf 8043699236229295472668) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 134699301863432) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8191102043237306908684) (lf 14295916739) (lf 14295916739)) (lf 2056411)) (node (node (lf 7822230220957683957892) (lf 1117004869317263404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 1130493676758532122) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 828746997589868570) (lf 16711885013) (lf 16711885013)) (lf 3244321)) (node (node (lf 990895282651873428) (lf 1008926175512969270) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12752224432) (lf 1103489672657010736) (lf 12752224432) (lf 12752224432)) (node (lf 15504007363) (lf 8191246172719034187814) (lf 15504007363) (lf 15504007363)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 136353669611531) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1026943874973335642) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (lf 1080995317913600174)) (node (node (lf 927837191354318982) (lf 8486529180390187106332) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686383) (lf 1130507969470382092) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 8781623033578455236620) (lf 121510330671253) (lf 121510330671253)) (lf 7449862207)) (node (node (lf 14563860629) (lf 1116992775226048564) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 134702522892320) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 828746999200677914) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 12819095707) (lf 1117021362663014454) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1130514569493037112) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 909828285167910968) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 136354743484427) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128655344124076) (lf 131957100642410) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472097464460) (lf 675616915288408076) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007219)) (node (node (lf 1204243) (lf 123157785034792) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1103478675661520916) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 6493992585651732906004) (lf 122610110881943) (lf 122610110881943)) (lf 3326217)) (node (node (lf 50029725442067) (lf 1008926175378751540) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819325107) (lf 1130507971080994852) (lf 12819325107) (lf 12819325107)) (node (lf 14832738461) (lf 107757508788256) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 1368227) (lf 1117019163908161594) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 1103492972534120516) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1071978764487606352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 125351036780555) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 1117021364139409484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630345) (lf 138004682096720) (lf 1630345) (lf 1630345)) (lf 15906726091)) (node (node (lf 112710479093893) (lf 7822230220953321111580) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 137997836353544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 76971182915596) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986798679)) (node (node (lf 12147925139) (lf 131957099675688) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 1103489670912180246) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 8191183113528157863958) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 1286173) (lf 1008918478931460150) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 1103490771497566246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313240) (lf 7453277330577507614758) (lf 15101313240) (lf 15101313240)) (lf 3440973))) (node (node (node (lf 1409359877) (lf 1035927978913873974) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1008926177660452950) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 6789140484234552836104) (lf 129206509478091) (lf 129206509478091)) (lf 8855504637150434525356)) (node (node (lf 647215) (lf 1008922875233206300) (lf 647215) (lf 647215)) (node (lf 1958063) (lf 1130525561388253192) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 7453313345080875483148) (lf 14430134419) (lf 14430134419)) (lf 2056381)) (node (node (lf 10256777044239291965446) (lf 1117012565898772524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 1130507970409906202) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 84667764310042) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 1302559) (lf 1117012566569861174) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1130514568956166192) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 999890383050244134) (lf 1876069) (lf 1876069)) (lf 3211609))) (node (node (node (lf 13221666949) (lf 1053962166686400523) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 1117018066544001114) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107185)) (node (node (lf 3288473613) (lf 1117019161894895644) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 1130514566540247052) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 7010456383720266088468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 12416360585) (lf 1008918478797242420) (lf 12416360585) (lf 12416360585)) (node (lf 1515701) (lf 138001997414432) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 7453376403172240179226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 14966841503) (lf 8633995063081749282874) (lf 14966841503) (lf 14966841503)) (node (lf 11953868503918561476612) (lf 1103503966845255736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577847527) (lf 7969903274725300846660) (lf 16577847527) (lf 16577847527)) (lf 3539301))) (node (node (node (lf 1122437) (lf 136355146186763) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 1080990369707769956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (lf 2023603)) (node (node (lf 10134659219) (lf 136353132675112) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1103489670777962516) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 7453223277486374420500) (lf 118211661586583) (lf 118211661586583)) (lf 3260685)) (node (node (lf 50031738707987) (lf 1053965470187470900) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1103492970386636836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913148743045081579550) (lf 1071967769371164704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3547567)) (node (node (lf 1859747) (lf 1008922878454431820) (lf 1859747) (lf 1859747)) (node (lf 12027664488512300269574) (lf 1130534361507938372) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712081639) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 1117010369559838804) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1777801) (lf 1130534363252768862) (lf 1777801) (lf 1777801)) (lf 15772442827)) (node (node (lf 918828891648401540) (lf 1080962877084827676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 1130494775062216712) (lf 3288719399) (lf 3288719399)) (node (lf 184723389923344) (lf 6789140486433576091660) (lf 184723389923344) (lf 184723389923344)) (lf 16712130775)) (node (node (lf 10537312389) (lf 1008905284120641580) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 134700241387542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 7453376400973216923670) (lf 136904298930391) (lf 136904298930391)) (lf 3244315)) (node (node (lf 18143888187405) (lf 1080976072969388086) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 134701315129382) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 7453313359374526644262) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 136351924568075) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1053965472469172310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 7453232278088559411208) (lf 129206509461699) (lf 129206509461699)) (lf 7449960495)) (node (node (lf 1433745) (lf 1117010365801742364) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1130485979237498892) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7453340366678639755276) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 12282224791) (lf 136354475638828) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 137999044706330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 7231862351899992031258) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309863)) (node (node (lf 6375612447) (lf 131956429209654) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1130522265537675312) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 891809488611885104) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987))) (node (node (node (lf 188423) (lf 125359358771211) (lf 188423) (lf 188423)) (node (lf 12550774947) (lf 1117021365078933594) (lf 12550774947) (lf 12550774947)) (node (lf 112713566560397) (lf 7969660049559096819724) (lf 112713566560397) (lf 112713566560397)) (lf 811091)) (node (node (lf 5435957257) (lf 123156845396008) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1130485979774369812) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 738671705165398036) (lf 52232775720983) (lf 52232775720983)) (lf 3285391)) (node (node (lf 101165137297544) (lf 1008922876843819060) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 138004682096672) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 828752495148040224) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 158331889238032) (lf 1117009268303364154) (lf 158331889238032) (lf 158331889238032)) (node (lf 15369543875) (lf 1130511271360757822) (lf 15369543875) (lf 15369543875)) (node (lf 16577781927) (lf 909835981749305414) (lf 16577781927) (lf 16577781927)) (lf 3457383))) (node (node (node (lf 614411) (lf 810733698323644444) (lf 614411) (lf 614411)) (node (lf 164929965760524) (lf 136355549839460) (lf 164929965760524) (lf 164929965760524)) (node (lf 5302214727) (lf 7305604284502109274124) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 10403111059) (lf 136353803845672) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869924) (lf 1103503964429336596) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804116066455) (lf 7453232284685629177876) (lf 135804116066455) (lf 135804116066455)) (lf 3211535)) (node (node (lf 102815008792731) (lf 1117018063993864244) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 1103500666968145956) (lf 12685107357) (lf 12685107357)) (node (lf 123710025162911) (lf 6789149506826970382372) (lf 123710025162911) (lf 123710025162911)) (lf 3260741)) (node (node (lf 55528357437477) (lf 1117010369022967884) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893165251) (lf 1103500669249847366) (lf 13893165251) (lf 13893165251)) (lf 1974501) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1053965471798083660) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 134703731048522) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098570)) (node (node (lf 81000834017446539126980612) (lf 123155771621404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 1103458883646619656) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 738667307118886924) (lf 7449862223) (lf 7449862223)) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 126458870415400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1103472078725873686) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 8781559987581718446100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195157)) (node (node (lf 120409073901723) (lf 1117021362528796724) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 1103478676869480486) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926708908190) (lf 7231952429390097743908) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743))) (node (node (node (lf 1597575) (lf 131952938418187) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 131956429455444) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829040083011) (lf 666607513789169672) (lf 58829040083011) (lf 58829040083011)) (lf 15906726061)) (node (node (lf 385041) (lf 1116992773615435804) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 1103490769484300296) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 6789149493632830849036) (lf 6107619411) (lf 6107619411)) (lf 16711884985)) (node (node (lf 14295670933) (lf 1116992774689177644) (lf 14295670933) (lf 14295670933)) (node (lf 101717107859607) (lf 1130534358420930582) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 738675003700281370) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 103914386137229) (lf 8634040096878999814198) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819308721) (lf 1130534359494672422) (lf 12819308721) (lf 12819308721)) (node (lf 15369789635) (lf 7453340380972290916390) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 123159530078219) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1117019165787209814) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 5682263784414951669772) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1080995317913796814)) (node (node (lf 1433759) (lf 1053965468576858140) (lf 1433759) (lf 1433759)) (node (lf 1369121227708629008) (lf 1130494775330652172) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1531270608053633044) (lf 972854491232206860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 909407)) (node (node (lf 7896026205551422750854) (lf 136355549380652) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 137999715434528) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 7305703371390492999706) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 6375596055) (lf 1080990366620762166) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1103489673193881656) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 7453367412465659838520) (lf 56631493189671) (lf 56631493189671)) (lf 3318163))) (node (node (node (lf 1368199) (lf 16644833291) (lf 1368199) (lf 1368199)) (node (lf 15772115107) (lf 136354744500324) (lf 15772115107) (lf 15772115107)) (node (lf 1062970472097464516) (lf 7231799293808627335180) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056437)) (node (node (lf 11879456909) (lf 123157516566568) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1130493676355878932) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 81369229426708) (lf 122610110882003) (lf 122610110882003)) (lf 3227913)) (node (node (lf 118759605043336) (lf 8634040095779488186420) (lf 118759605043336) (lf 118759605043336)) (node (lf 1414164371814629402) (lf 1103483074781839396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 891809487940616224) (lf 15101304989) (lf 15101304989)) (lf 3440955)) (node (node (lf 1351843) (lf 136354475753530) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 1130525565012131902) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941383) (lf 1071967769371213898) (lf 135805726941383) (lf 135805726941383)) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 100059182333963) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1117018065604477004) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 134704670638160) (lf 13356277897) (lf 13356277897)) (lf 1630363545429098570)) (node (node (lf 112710479126669) (lf 6641602571436743295004) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992653) (lf 1130485978969063432) (lf 12684992653) (lf 12684992653)) (node (lf 14966972615) (lf 882782497342226444) (lf 14966972615) (lf 14966972615)) (lf 974951)) (node (node (lf 10182836931262867980292) (lf 136354743484456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 1103483073842315286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 23086178390) (lf 1071939182068498454) (lf 23086178390) (lf 23086178390)) (lf 3211543)) (node (node (lf 981886983952629915) (lf 1116994974383554614) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 1130507971215212582) (lf 4228341815) (lf 4228341815)) (node (lf 123709958095064) (lf 8781559996377811468324) (lf 123709958095064) (lf 123709958095064)) (lf 3195211))) (node (node (node (lf 873787397950718084) (lf 131953475354635) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952419553286) (lf 1117019165652992084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 693629111553441800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676941)) (node (node (lf 385031) (lf 1008918477186629660) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 137997836746760) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 7305703363693911605260) (lf 14295916691) (lf 14295916691)) (lf 2056379)) (node (node (lf 1237015) (lf 1008922876306948140) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1130494776270176282) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843417) (lf 855768595756744730) (lf 1843417) (lf 1843417)) (lf 3277089)) (node (node (lf 990895282651873420) (lf 8486484158687564480566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12752191664) (lf 1103490772168654896) (lf 12752191664) (lf 12752191664)) (node (lf 15504007331) (lf 8781541983078813581350) (lf 15504007331) (lf 15504007331)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 1035945571099918422) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 1053965472737607770) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 6493920523659648335884) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317645164718)) (node (node (lf 1187857) (lf 1117018062383251484) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1103489670241091596) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 6051225691885624573972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720439936224313406)) (node (node (lf 12416376969) (lf 1008908583192444980) (lf 12416376969) (lf 12416376969)) (node (lf 1515703) (lf 138001057775648) (lf 1515703) (lf 1515703)) (node (lf 120410684874907) (lf 8191183115727181119514) (lf 120410684874907) (lf 120410684874907)) (lf 3260721)) (node (node (lf 14966579355) (lf 136355549462582) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 134702523088952) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 8191327247407931654200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424613))) (node (node (node (lf 1188959098322862084) (lf 131956831207435) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 128655344107682) (lf 136355147153514) (lf 128655344107682) (lf 128655344107682)) (node (lf 8707854107422429315212) (lf 8191029985643268849676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056439)) (node (node (lf 1543675923) (lf 131953878057000) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1130500273425743892) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 6789140490831622602772) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 50031738724379) (lf 8634058110177997701172) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1103489671851704356) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 1071964470836232224) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162431)) (node (node (lf 12013854883) (lf 1080992565912485946) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 134703328395332) (lf 125908377182341) (lf 125908377182341)) (lf 16175128805) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 126450682626059) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 136355549642828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777861) (lf 1103503968992739416) (lf 1777861) (lf 1777861)) (lf 131407411962059)) (node (node (lf 112711552966797) (lf 1008905283046899740) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1103472077786349576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525584) (lf 972854491231813644) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 7986798647)) (node (node (lf 14295408787) (lf 136355146186792) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930791) (lf 1103490770423824406) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043093) (lf 7305793441184017317910) (lf 136903762043093) (lf 136903762043093)) (lf 3326231)) (node (node (lf 18143888236565) (lf 8412634131997808754742) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 1130512369261789222) (lf 12819325111) (lf 12819325111)) (node (lf 15101296856) (lf 7010591501604692099110) (lf 15101296856) (lf 15101296856)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 136351656099851) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1117012568717344854) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 7453223270889304653832) (lf 120410282221763) (lf 120410282221763)) (lf 1957999)) (node (node (lf 81605370723245044590002182) (lf 1080980469271134236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1130534357481406472) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 828739302619283468) (lf 14698569923) (lf 14698569923)) (lf 2007277)) (node (node (lf 84023517546408279781031942) (lf 1026943871886327852) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1103489671180615706) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 972862187813208090) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 2214846491) (lf 1026943872557416502) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 134701986218032) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 8191327237512327004198) (lf 195719848542276) (lf 195719848542276)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 131956025802763) (lf 13221798021) (lf 13221798021)) (node (lf 11745468579) (lf 1080990369036681306) (lf 11745468579) (lf 11745468579)) (node (lf 1495239061920104460) (lf 7305577262904345001996) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175194289)) (node (node (lf 5435957261) (lf 1080992563899219996) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 137998105182220) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 7231817312605183361044) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3219847)) (node (node (lf 14563844233) (lf 8486421107193269551156) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 138002265882656) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 8781541976481743814682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424565)) (node (node (lf 999903581552459926) (lf 1117004870256787514) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940561512599404548) (lf 1130525564609478712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 972885277557784644) (lf 16040911047) (lf 16040911047)) (lf 3359079))) (node (node (node (lf 1187977) (lf 16644964487) (lf 1187977) (lf 1187977)) (node (lf 1351106279510409228) (lf 1117019166726733924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 6789095450437302304780) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 10403094675) (lf 131955623100456) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1103490770289606676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 738671708118220820) (lf 135804653068487) (lf 135804653068487)) (lf 3293453)) (node (node (lf 85231410240267290920763402) (lf 131956429193268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548475) (lf 1130514568150859812) (lf 1548475) (lf 1548475)) (node (lf 123710025195735) (lf 122052099571744) (lf 123710025195735) (lf 123710025195735)) (lf 3178821)) (node (node (lf 1351717) (lf 1117009269511323724) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1130514570432561222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974503) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 918828887084204043) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 1080983771564163156) (lf 30239321546787) (lf 30239321546787)) (node (lf 118760544960648) (lf 5460866824533992112136) (lf 118760544960648) (lf 118760544960648)) (lf 9224444023324234498250)) (node (node (lf 918828892453732493) (lf 1116991674103791644) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 1103478674856214536) (lf 4228259887) (lf 4228259887)) (node (lf 184723389906960) (lf 7231862344203410636812) (lf 184723389906960) (lf 184723389906960)) (lf 16712130743)) (node (node (lf 12147990677) (lf 8412526040109193527340) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 137998776270870) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 891795194960723990) (lf 15101272279) (lf 15101272279)) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 1117004869988352054) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 137999850012710) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 828753596270444582) (lf 7181492323) (lf 7181492323)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 1026932871938015243) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 131956429471830) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 6789194527430081380360) (lf 129207314800843) (lf 129207314800843)) (lf 13503516619794991923246)) (node (node (lf 1695889) (lf 8486484144393913319452) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 1130488178260787212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 891789697402585100) (lf 46734814781461) (lf 46734814781461)) (lf 1941693)) (node (node (lf 14429708439) (lf 1117018063456993324) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651925142) (lf 1130522264061280282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 7453223280784909303834) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375405)) (node (node (lf 2080595991) (lf 136354475720758) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1103503966308384816) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 8781541988576371720240) (lf 195719848296484) (lf 195719848296484)) (lf 3473755))) (node (node (node (lf 319495) (lf 128657893703691) (lf 319495) (lf 319495)) (node (lf 15772000419) (lf 136355549757530) (lf 15772000419) (lf 15772000419)) (node (lf 121509793849485) (lf 8191020978444014092300) (lf 121509793849485) (lf 121509793849485)) (lf 811059)) (node (node (lf 3288604689) (lf 136350984929320) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1130488178797658132) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 747678904554356756) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 118757323341960) (lf 1080980470881746996) (lf 118757323341960) (lf 118757323341960)) (node (lf 172627486793778) (lf 1103473179177041956) (lf 172627486793778) (lf 172627486793778)) (node (lf 14832853197) (lf 909817289648668704) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 158331889221648) (lf 8043744288718243676218) (lf 158331889221648) (lf 158331889221648)) (node (lf 125908377182403) (lf 1130512370872401982) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 8781560015069509140550) (lf 15503777959) (lf 15503777959)) (lf 3359083))) (node (node (node (lf 1155085) (lf 837755296490520604) (lf 1155085) (lf 1155085)) (node (lf 164929764360204) (lf 1080992568865276006) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989323) (lf 7453178237092054122508) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 12013723795) (lf 123159932780584) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869908) (lf 1130534358286712852) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061571270) (lf 7231979442191768993812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 120407194837147) (lf 8634112153373526245428) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548469) (lf 1103503965503078436) (lf 1548469) (lf 1548469)) (node (lf 122610245099727) (lf 7453232293481722200100) (lf 122610245099727) (lf 122610245099727)) (lf 3342661)) (node (node (lf 55528894308389) (lf 1008926176989364300) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036163) (lf 1130522267014070342) (lf 14430036163) (lf 14430036163)) (lf 2040037) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c36d81d11d2a2cbc5a481b7029e052c54e8aeb00b6065c75a46db9d063c0c7998b0b0db606e45a44f038d5e1aac03d8b2f039a3c0a799c0df16911b6e79f8e83161601747478f3b054202dc37f86db0e223ccc02e86af0d560acc13881e716c2094454e841d082a2e845cb84df02653cfe7418b0b00ba3a3c79d82a10d5e1aac159826d04e209cc0148b491d4a037c0dc8b2f00f63a2a79ecb9b1c4e2e5a79dc47b173d3ce602e80b71dd604da799c0ed01e63cca79bc2fd1caa0d8279ac8050ec93cce7528b2e9e6303241d14f2f8d5a1aac7138bfa9e5b06e40df8b289e571aac4e54f29973617245fb4f2790021bc2792cbfb1e0a304a791c5b91d37198c74d87cc9e43013c04c4ee99dd21ce2782c48f1e093c7e0db8199016e021478ec6fb0ffe1bba78dc0450131234e35786ad14ae27ac0b788d28da700cc36f807104561b8c00b86d30f020fda772c481090a2fda370c78b016e1b8438246df8e6e1cf436986df0dc61e247724f198dfe02da78bc0b70df61bfc36986db0dc61e14772cee500e13c5605b83f70dfe3c4e3fd87849e230a2c1364f0f8e7a1f1c3c44f0d80be01845cb4f0b83c209c2784c3b907ed3c1e1dc84e307f53c163568ef89e0739ac780c2b31dff00a41384efd80be1abc355822903c23bee15982709df313e42c54ef79c4e300a36ec05d0db93bd6036800502613bce07986dc9de301740984eef9dd602da36ec6dd016d3bb63fd87109dd71c44774c7fb0dfd1b7636e87009dcf03745dc42c3816e1c0c16187518dbe1d42772c00907ed3b8e07180db155d248631c89209dc32cc40df8b0c9dbf1ffc3864edd80da3a1605b8e850dc53b6615b8067064608e2741c2b71d051c7e3f6871e9d231ad41d84e838d5e1aac7414e8f8d5e1aac57f82b71d0707b41384c1b832a07625edcec10e512bfe76c8b850d6619e43378667174e3a0c1238245156e2f6c20d8415083a053c0aa8bf5180a141460d84cf164e2bfc70284df09822862741ce911d1e3a4c741828517851b7636e871302613a0e5d38e9304e61abc35582b304e200a47528b4300f63a0c76d80df16b93a0e35782b30d5609c40128e8308e639fc06681d518393b6e14e805f1d153b66747828b1d253a7e74f87369daf06fc0984ed5862a3b4e15f8e2504513b463ff87369d9f0d3c1d84ecd90021c6a747ce931d8e0ab435786ab050609c40148ea5170a3a4c1398adb007a2d740698e8f00f22d0c0cc80831d971bc436bc6d71d931cac0ec4ec78d6a1ac435786ab05320acc7624e839d261ad435886af0d5602f41678e8305323b160f382709d073a4c1678bc31cee02fc13986b50d5a1aac04880e5088e30545ae83b1156e3034747832300b601f45d3829d04963a0a761c4751829383e22686ad0d56389c22e8c0517ea30540308477076a3afc60e848b0b1613647074ec18ffe1e0275fc47700c2070c75ec0b70df61b4c75dc79d092d3ae605b871b10021bf275bc72903b53ad60ec8eb3816e3ac674287289d5f1abc356818e9d5b1ad43578eab87460ab41d84ea98cf619bc0328067068239ea753c6d30dc601b2752c1cd1cd51cee38987ed0e753a8e098806d1d431c3474fc7ff0dc53a76395870790021c1a74dc8050fe53a6636f873c8fc3200c3f04e978e7a02dc36f87029d2b1abc3568e8c9d271abc355821d856609b210ac215003e0872748cb5d1d1f06d435786ad036e06e45a18b271d1b03f40c94e8b857e3a2605b8e878e923a163ff86fa9d071ab435580e3057e1d2436986fb016e11d423b8e7c9d03013404c4e7f8d5a1aac241847f1cfb30147138c0c9cf71abc06080c3074539e628f85029cef1abc73ac0bb017a0e8a739c0671ce30adc737c1e5047139b6010802d042539ae35786ad032539a6352834f02820bbc19f4e678d120f842b484ce9cab39543b24e658d12145c35441f183de07c43414e3d870638f2731c1410681398634582e5061d397e34f868506a21aa272ec1eb005d396e02782169cb30df408f8e588ebf20143af4e598d0a0b9c1ac830e9caf1a2425485190ad604842684e55900a1d523fbc4a509891eee3fb86628f571ff43d547238f7620143914e538ace3942353c6a70b2d394629885969c9f1f043e5876a9c9b20143dd4e4b8d82165a724c6af06ea0bcc13547578ffa1d5a723c35b0755391616a82cd0199390e253853a9c83194c3614e3d8ada38f271fc1f5056a09aa71ec08f035d38ee1c186c29c730acc1344e37856209aa71ac5690c5e0fb42334e338c4a157c21d84669c63128c2614e2f86ea38b60f38e2b856609aa144c1e7051209a2714c4f909e2041a283c3c30a0d389e24483c30895389639b87ff0e91388e05d80bf0b0d1dbe3ff876e9c430e04361400180120014000847709be0fd40998e1f8f0e38763f687129c370de4173830c9c33031401741eb83d207ac3414e178916112a70ac4930199384e23a849a8f871ffc3e14e118aca11c2707c3f5092e38363c08e0b8ffe1e72704c115040a00ba703c2af0c9d141e24484428a03141c33985009c0b1acc2cb4585955614dc55a45818b0a03242c04e03842208240174e018c6619e4335856d07121b0a6ffc56d0d8537f615a826c9bf707b41344df98852182a6fbc5650d8537d634086730396073419f4df3885214fa6f8c105031937be25684af005d) (ReplayFast.packedGroup 6 0x2d1a758c0d901ba2d62579c1cd1d61109e0e6842706362bcc125824717563ac659f8b6c983702dc75881dc884f073435a83ad1d2a3ddc55e8033039e2c947b081cd16260a8c58280d9036a016c0638f7b016e1bf440086d50df61ffc39486e30dde05a42f886ad0d5e01b410f842715bb306c0c844279d2a2c1406486ad0d5600ac07680f70896006456e8b1b084e06740424f779d2a073c5928f61039a2c4c1518b0501b206d402d80c71ef602dc37d87ff0e521b8c7aa8add006a01b41238b091eee262a7bdc0791d5a2af27b0c6ad0d5611fc2418b1b1c4e2c62579c1cd018e016c35686ab0d5e0c6c7ab8b5101b201b437186e50ffe200437d870d0de22bcc055829d17563d6c756827104e62b340148083032a0642579c1cd16a203640e78be7036a016c35686ab1ec22bcc077813309c62f7c7138be100fa11fc05b4f61839a2d4406c81cf17ce06d402d8f55159a01e405b847f08f2120c7b04f7997560c6c5864f77832a3a540da81d916093dce35782ad1eb93b1632b864896cb1aac3578ec516c92cfe0f38b3e9e5b112c5da477b8ff61dea3c5c7730f153ab635586af050a09b273dc6570c9939e678e80b69ce3013c1458e6f83ce084a705c6fd016d2f1605b849d1c161bea5d4c0d916912b2e0ca819913162b2a59fc6ab0d5e0a0c1374adf9e66076251ec05b16922b1c06c81d9006628f43974a7f83ca3b62539c033006a2b9c55d898b15dd28f603787ed0dd1278e78186f293b303cc098476380ce1d8a4b7c2a904e1259e35586af12a117c62f8871300d60d3c74a867b0cde05747a5833e9213016c06c81b903b204c441cceed0e591c4e389896715be1ad448488391521242648485f10e262cc412a834f166520e60aa83b08e27259c56f85f10d661ab433d866f0cf21c4c0aa815702922cfc580833f073e20e45a0896f0a0a100c7b9496f8d661ab44b748398d6619bc355867914791c4e2f8831512122a4402d8839073e0e9c1ce8b331d522ca4129824d01b22cb459781e5066608ec5808f2d0b8a177c2ec8b39168612143898b4109c604d44ddc70d0ffe1ca40ee471380b626ec26c81350e261fb43c383f89377036402d86ad0b16122c0ee8b3b0e5a0ee43fd878507ed20e62f8867b0cde20e41a7833e9073259c41c8ade934f1e9c3b986f892df165c2c049678be20d3c35a83b10d6a1acc0848967166625bc0d682fb165a1aac4d3853113162b8c46349a78d6a1acc0d686ab11b22b8c4c5c0e7052a3c824b7c1090d6a1acc333866f0d5619e426886a91462042c0d688d892cf042433d86b50cce0c3c35589870d5a1aac4b786670cde1aa4291853112ce16042b98b4092a307b415882708ecb0aac11c45f18be21d9435a838b07560d6c1c786ab139922a635a8155075520e635a814b07551d9635586af0be20e2c4dd86b507551d8e1558e6e8be31aac35785f113161d943b1883913b22f1241cc6ab0be21abc3b2895113161d8c41c8909134e22a40e683a3056e0ab44f18a7f1cf62ea41218b6893c717c44ecc6ab0d5e26ee1ad89f091531aac35786b50d66199c33c8adf035a22a408589d909a214a44f149a79e962ccc1d38b31134e2cb41218e83165d269e7a583a7166239c4597824b02aa2a423b2c6ab0d5e17c44c586b50cce19ec1aa830d061e1d9453f8b348ecb1abc35687648be329cc35785f11d5a269c0e68f74934f0acc35686ab136219bc35786791e9a0e8c0ea8b410ae6269c73c89ba9d5b1aac2f889cd0d56199c33786a90a6226ea539c6b507561aac2f8835b139917c62f886b514e629fc1d54e7b8d6a199c33d8b2f171a3d2c187876294ff39ec35a83b11d5a0ab40e681d116662c0418c8e6f165d29ce3578a7314fe3dd615983a29ee7165c2c34a7f94e607340e881d514fe2d02539c3550be23dbc59a812f14f22eac53981cf17ce29fe1ad8f7294e71ab43578193031e1ad43598029003a03dc539821294f31ad415e83ac947b13742b885030b2228f2539c295036525fe36d8b888be31ad4333867b0be20d541864765822a047c0c845f18be21d8e48486670cde1aac1a38349130e1aa429889748be31a4c17089090d5625fc1b087650ece20143fe87550ec60bf418e81ff044a17c453d8a810bde2a122f8c6ab0be229cc2fd8a7e8be317d42f88a7892ff1aac4c3869305c224243558361130a1d9c3fe8763063a08942fa897e9ee71aac3568a5d0cde19e42b88573149239e45374f718e0602da7b7cb351d2a2c4a484c6ab12120d6c48b4b1196223a5459949098d56245c35586670cde1aa429889089edb0b7417f4f6b85ba0d827b4c05f1ecf1aac3578f659e1608a27b1c2dd05f93d867978be09ebf2f842408be89eb71aac3578f5a9ebb07341d14f5b84de09b401480c71cd53d660f0826e9d2b072c74a4f558d5a1abc7aa4f578d5a1abc0198035159a2bcc7aac0f7034206427a9c2e1071e0d822c2c58515213d4624985869e9f0ee400c4f3d890611fc79e4f4d8d5e074419283a29e37039478d4f4b81ee3a927a4c5d90ca13d1e05d8e8095c72b8c7a38abb032e2afa7a3c19d03322b7a571cae31652066c5604f458d56194423982c29e6f0b7479b4f2d9e5a2c040db8b049e8720143b2835e9e830acc35786ab04da09cc76d4f3f8ff61ce2799c72d1e071fec37346db9d1e0a847418f3b1e66)) (q (ReplayFast.packedGroup 6 0x3a5e37387fb0e9a0b120ebc6fb016d04c635a81d703a20eb477a81309d0f02dc74382c49cff175c5d84b199dea2cc2243c199110d04c60eb81d10262087e10f82a5054e2e3a10fcba705462fa2098ceb1043e04c40da80c700b61aac3578487174e2d0c60e8e7f00f602dc37d87ff0dc609c40f3898b1709121e758821f090e2c645d24e259dee302a58cc131168201ec0da80c9018e016c35686ab0d5e09c401681e708962e046058247006e120476e448783ae074435a83ad090e3ac40988b19165e04c40da80c700b63ab459f8abf165a01e401982471db92d2e75386fa9633121c75881b500b601ec05b86fb0ffe1b8c58c8b4913162d1a58cc4871d6206d402d807b016e1bec3ff86ef03ae0744366807b018e1aac357826d1d5a09cc7718acc960b262c5624a79889600b413846f78b922e7a0ebc1d702622c0410f8b2501921ab435586af018e09c4016844b163614dc58581e71612091c359859311fd1b6e74b822a843f075c0e98b0b043e092c1238f671619087e0eb81d316163dec0988b0100f6075458982a3160a03640da80c9018e016c35686ab0db608ac2e28a790ca22c3459385c91632389c58d8481016e1bec3ff86ef043d1b6e0ea86b5075a075c39e87c70dee087e09881d3160201ec58280d9018e1aac357826d1d5a09cc7718abc83af031c0eb821f0db62d2c0688f771c492d2e18d8b4b054606d47514e2587162bca4ecc9d9045d2d2e123824b168e2d2a36dc1d70db62d424ecce2505891b6e06381d710062d6c10f80c90d56276436d829d054a2d2c5ae8e9305a2193236dc131165201ec0da80c9018e016c35586af0db60c645a783a71696036c7968b5d0ca21714162874d0ff61ce4785822a9e5b2d2c2438f4093b309341258b4f074e2d2a401c1d516a11fd640187f50cc51b6e02d81b51eca1cf43e3871513b1087e5a481d78262032406386b50d661ab435586af03ae075410f8b2f174a1b6c1d38b8d04e23ab459f802d158e06bc5b0844b0332094c5cd853711093bd606480c717531aac73d46db83ae087c06480c70d562e2474886db084f19442fb864c843f075406c8131036a032402d86ad0d56109c5d48ef50e5a1cbc3fd87ed0db21b9c38887011ec201b41258221043e2cc45e0807b01e602dc00c847f07663cb27b0c0d9036a016c001800502663d841258221178202dc271847908fe3cbc5da4f6181b23d1e02d80729deb03640da81dc9753109c18c80d9036a0e9c59f8b6913161c3637387fb0e5a0772213c131036a3d842138ef51f01109e0da8f6101b2016c07989d912121c340ca81990ffe1b8c4c58ba9074e109a4c5c05b048e1d3e01b806c884f109c59f8ac4884f262c213824d16d1075e06c8131036a016c0eb874f1ec23d1c59a8bab01e62764484870d032a06643ff8acd0dc601bc4c5803716d93d1e06386ab0d5e09b43a781b503ae03641518ea3048e3d84097867b0cde0d140988f471f032cc459f8b2c9e8f06d4151805b0d6a1ab407989d912121c443fd8771075a0b441ca816f13651d3e0eb813101b2031c5978b8f01e63e044848f47158d075e09880d9018e075c5978b8f1f022b1c3a78f47832a065c5758f4704e6016c756828b17122d8414f8251006e0afc0368f7f9e061d323a7cf81158e04c459780d9036a031c35586af03b23dfc397838d0fda1d3c138826d1d5a079c1398b8916c2094415f4f8182622cbc03d80d9036a031c35586af0332076439787ed0dea09b4139803301053dfe079807b0dae05da0ebc13101b206d402d86b50d660c6c0eb8195035a06bc0ec804d075a1cb439787fb0fda1b9c3d1806f017600dc01c8b6d17ba0a5404e844d08ba2f8c7098be083af04c418d8b3500f63dec06c812f036a02ec02d8be303ae00c4019803700722b345b68bdd0132026c4c5827308ba3de45f0824b053a11d47454f7d9d0a01ca0ebc131166a03cc03d812f03ae03640da80c900b61acc35686ab00de1b8c3ff86d10e1a006409983b309b2112c2c08be10b2e0edc1dc8bdd08162f7a7bdc0c70d561abc78546d78dae1c6a7aac1590b2d3b8e0198ee29deb036409881b50192031c02d86ab048e078c7518ef5054a1f1c5a1873d1ea93d8606c824b053a3a8a7aac22d1e7b17143284ee38332020a764cb3f17092ea60638b64884f03640da80c700b63a8c036829d006e3ab45b24131884e073c09889671749109e09881cd036a0324063805b0d5a1aac357896717522e3c5a484271dc63d6c1388273005200b40f3819108962d840ca8b9b00fa3b2440086f101062b1c7568b89053e09447454ee3806600d45638f5515d5109e35686ab1e7904c60e781cd1d2a06d4063805b084e04c45828b13164a03641518f611dc63dec05b86ff0ff61ce47b282471ecf2cfc5844ee3839a2bce35a83ac826301ac579813101b23b8c5a5413195e6031c098824b048e2d92098c427036a04c41518ea29ecb031c7b34ea380b63bd43e3873d0452004c0038ea295e7109c0da80c700b61aac3578af302620a8c7be8ef50f8e1cf47b24ef580b61bac38a8ef49efb031c06c80d11eef3ab45604ee9890e39fa56ecee9045d04c621381cd036a016c35686af1eae2d4406c806d0dc61b9c3ff87fb0e1a1cb409880ed15b92bce12381cf0192031c3558af3167e2e047ad82d10c9a1b345c24b47967e) (ReplayFast.packedGroup 6 0x2e9c1c5821f038201ec098805b0d5a02dc37d86ff0ffe1fec37187851f322f0c1258b85180a3c142478b270b1603cc18d84d91e712e161dc813100b61ab435586af07ea01c426c8033006e162c56d8b8501963c427ccc6fb0ffe1b8c4b38ba713163b2273dc6ab092639ec7a4c2b91e9139ee2498e0f1e1239ec7c9cead1eed3e2e18d8ea29eef3ddc5fb847517f53dde23e847718113c2614f82a3171139ee7078493038201ec02d86ab016e1bfc3fd87850e7239ec7848ea91e9f0ad479e4f0989263ab635582b50bae1942754c05b0d561abc5cb8bb1056a09c412581e1045539ee35681310926162c26c805b1f1a0ee41fa4e0f8926242635582af1cf51c0e2748596893703cc18d8f3882e31ac435586af0cb618e44f7416b82d605c460e86ab0d5a126c7138c03090a01ec4b38ba5054a1724484870317ce0704707490982e22422707c967174a1aac3568e271806383c78b824b1781383e1548b4a893705c424d890981ba304a469c2a91d59126e0b58171183a302c240849b17ce1c0e03d813100b61aac357896705662e9413883a3054a07840f383151702091c114873d0f8e1c0c75f80b68937259c0b88ba502d63074240807b0382016c15380b709362f0412582a71d0d126e37e88010daa1bec3ff86ef02e201ec02d86ab0d5e0aa4756826d04e22b6413981e1006610967548083084a05b60b68018890f3e4c225417192ce05ac4848be91dd2070c03d817105360acc1548f77171e2eac2e480db04963c5a0b8c16b12122fa40b881690d6a1acc35586af1e1209c40f3849b043e0a841528b8916c20e9c7568b8d158e164c0d78b4904a6121a24dc6ad0d561abc138802d089211340f3826d04e619bc71386770bda3ba40e1807b00b61ac405b86fb0ffe1bbc3ce8ea91c1e3ab404b865b11a6126c5cf85c917f52fa67478be89213259c48480cb05360aa47a78ee781b63b9a7a7c16b0d561ab40b8844b077a3ba40e1807b00b602dc37d87ff0dc61b345fac05b174e2f0c5fa824b007201c2484cf0912ce2422784c0db01a203745dc8ead15ad24260b5838b043e05c477481c300f6016c05b86fb0ffe1bbc36689089d5300cc0434e0f958e2b445628bf38b92091c78b490980f604c435686ab0d5e09b41388273005a079c2248b85089a383c01b808715b505c60b5853702e23ba403d81c31812037402d829b016e1bec3ff874912ce0aa45cd8bb504960b120b8c537181203740b58c0d1dd2070c03d805b0d561abc4b382711736079c1528f8a82d71ab4355890902d6389c24684470896300c22683b3077a2fcc01c8c1300f6016c06e847702e20a6c15782b905762f045d28be70496070476e417188ee037435586510b8a1264706817482d70ad44848c0b182611d40b8816a90ff11d402d8f0882eb016c1fb416b8d5619344848c1301ba05d403d813100b61ad435886af12ce09b41388ba504e600940f380cd17020b4c1238bc105320a74745808d02d621fa0b8c9091816304c2488c0307723aa40b88be69d7f06dc5ad41718d5e304c06e807b00b61aac4b38271174a07840f38b81048e00dc03886e30ffe1b4400c817102da3e6a754c90908ea037403d81c11697016c35586af12ce09c45d281e705462d2c5c04e9184961b6a484c2b512112d5e72283a71d5124260ba89090a6e070c03d86ab16ae19347cb86ab0d5e2f8460480dd08f2259c1368b9b05a22ed41258f4096af01ec0b486b50d661aac3578473091a2f8460480dd12ce09c45cd81e716ee091c7a08bb51d5a2b545ab81af033221fa484c537038601ec7cb8c0908f23e320bac17302de05d47488ebf12120aec7a78be692132c9409886af1e9e2f9c1d1831512122d6a7c9c02701993afe7c9807b0d5a1aac7ce848d088e11347cc829b05762f8c75f8f769f331aac7cc8f9d9f2614dc748817502de04c43578f8517c20aec1d1831512122d5a7a6c0251db7030c1384e9182ea05bc0b981310d5e019476d8f4f17ce0aec7a683a306662e945eb824d02620aec3558c1301ba3e6c7488c0a9f37304c23a842100f605a435a86b30d623d045e08ead15b211b40d7845111013d3e03d86ab0d5e259c15a8f9704e22e9460581e103ce0a8c5c08247006e304c02d86ab01ba11d436d80b70b8a1bf4328880109221b547a78c029d231234066864d05aa3a4276dcf930a6e05bc0b98edb08f23e5c6044f99891a109a7cac5f70ca13b6e7cb807b02d21ad435986ab0d5e2f8460482b312ce09b47a680dd173609cc5e6824d1db62ed475682d1035e222a7c9c53702e601ec35586af1f26259c15a827103c2079c7ca8f978d5e1aac15a8271005a1ab4246844a9f2b016c3558bf718122e6c5bb849101ba11e415182470ca2171436d4f9382e6120c29b807b0d5a1aac3578f8d1f231234225802d1f1f0ad41384ebf81ba3afa7c6c05b0d561abc5ab80d912ce0ad41388b9b03ce0a8c7c5cb77169702dc123803716953e2660e84e3164d3cbe23d8f2e9f0f016c004806e8e0b1c1405b4f85964a14dc58d4f83964e120458d4f818ff61b6273ec6ad0d5639f27bbc6ad0d562f7c5f38e270a6e2f827b3c05b026504c64b381309ecb121423b8c149ec3136407981329007200c5ad4f2d9e061e8278bc05b1e2d3bde01b825100d93b967138c0a9dc73b94602847d18193a9e5f381d31625))) (q (q (ReplayFast.packedGroup 6 0x1e147cc85c9167e3c5c43f824716ed27fe0b5807b00b61ab435589ff159a38947c38be717be070c7138be11212087c05b86fd10021e3c5ee8b089c4b1ab4355847908ea38927c3cacd13fe242410f8fb900f6070402d80b71f0e1aac3568e270dfa20043c7816b00f63e643668fb69f73300c3668c049f6b016c05b86fb0ffe1b8c03880070db52d2e35586af04da0b4e16980cc959b27fc0b5807b00b61ab435580cb08e62d2c5f38bdf0386389c2488be1043e02dc37d86fd0ffe2004377878f1612002435586af11a609b4566827308a2021a5eec6ab0d5a389c5f083b7081a2f725a5c47313fe05ac03d805b03823ed410f8b4b016d3ede605842d11a6114456c4b4b9f321b340e08473019601ec5a54f878df61ffc3718f869f6b070423980cb00f61aac357848d09222fdc5cb82a3016e1bec37e87ff10021bbc3c78fad085a0024469826d15a209cc0434fad88a2234c5684b7380b600240388247167e2dca4ffc07b00b611dc4ff8909043e3eb45f381c317893eb64ff8909043e11dc03d805b03823eb405b4fb388a23ec64698ac69f5b1bec3ff879d1f113e3622684989f1311dc24e4f1187e60fd41fc83b3077227ac7948c0c93ff11dc03d805b13fe2f9c0e18f11043e2f12788c0cb08ee05ac03d86ab091a2f841dc8b0b1d8a21fa585c78310021e3c584c42d08a229ce4698acc93ff11dc15e807b00b607044ff821f016e1bec3ff86e31f1a136458480c502d204c402d86b50d6619ec3378fad028e0cf40a5806f035a00dc5394b0980f6070406586ab0d5e3e245a58b3f04e2138c58481e11e222c2a7c6c6ff0ff61e1437d87ff0dc611dc3a7c05b0e9d27fe24681c108ee05ac03d805b0d661ab435885931f6202dc1518f8d11a611b4563845113fd3ec624680cb08ee1aac37f87fb0f0a3eac0ba8ec58b8a3b127d7c34f06793eb606586ab0d5e3bfa7d5c1c100f60ee47c6416b9d6205aa7d4c51f0a092756358865b0cee19bc3558b9713aa2ec27d2c6ad0b0e162c359867b0cde1abc15683a30b2e0e9c27683409dd72f7c7828b1301e606fc73fc0b71dd604ca4ecc13100b61aac35782bb0746194418a85c50bae39fc5cb824b13b11d3e037800907e905b602d82b50e9d05ae356816b026205b42c38fa50b153e9e19983a29f4b1acc706c51b0b2d1d3e23b86ab0ca217143a746f7890a0fcc35681310b16136402d86f707660ee44f58f2907f127ae35686ab08951bde24286ad0262162c26c805b0dee0fea3a7c3f902e3383424e416d8e9e05ac33b866f0d621aac247849317d205c45ef816d1762196c7418b9713ab17b41258173922218e448a416d92ce05ac24781710e9e2d540db849317d2122c239816d172d05c63a7816b09262fa424786770cde1ac40b88be302e62ee432d8e83173e17b42e4824b122105ce4b3817102d61d3c5ac81b709262fa4245847302da2e7a0b8c96702d6124c35889d50cb61d3c5f4848b091e11cc06586770cde1aac35785ed04da09cc212817302e21abc4f54425958201ec02d8425176a2e6c7d0c24b1d152b0615082a5171127564b3874f02d6124c5f4848b091e032c33b866f0bda3e844ea8fa311a63e940db8ac09f471acc358807f08a211b44e949d58d561abc794826d05a227aa4e9c6ab0d5e275431c89d29f4311cc03d817302de3e8c7d088d31f4b1d3c0b5849317d2122c239816d158d3e8e3a7816b09262fa42458473173605b6152816c9f4300cc22880850de31bc4400879f092d3e7e2478bfa8e9f3ac43a74f6580ce0aac0664f6191a62b5a7a4c8d315b53cbe355847b1e9239f277bc6ab1e913b0e7928b1e8937070403d849a97eb124c60a474f838205ac03d874f08422fd47cb8f651e5e39f2748c9e3010d2fd635681310916162c26c86ab08960ef41d9802d1c4e0e2c02d86af12ce3e5c138821f055202dc37d86ff0ffe1fec371878517ea3a4477b8b969d23016c1fa474f9d861d3c23d848118111d3e4b38ec3054e07040b5816d1d2205ac0e082a700f6016c05b86ff0ff61c443a78ac58262016c3568b971e0a123c5858f610b151d3e153805b016e1bfc3fd87110df61ffc3a4838b02621ab435586af158a032c2c584d91dee3c147bc824b0e9e3e7613782bf84e60afa3a7c6ff0ff61ce437d87ff0dc6016c0f081e704520c6c3a78b089ef3016c7bc813516193bde37d87ff0e921b8c35586af1762092c77b827304de079c4c58b729def0a9c1604ac582621acc35686ab0d5e09b41398ac50df61ffc3a482a71762092c15f4e91854e01ec0e0805b016e1bfc3fd87390df61ffc37183f3084a2e6c7948bb5049608ac003806c884b01ec02d80b70dfe1fec3c281310d5a0ee42128b891d22032c2c584d907e93a4637d87ff0dc6016c35586af04e2079c77b8b60884b0ee402d80b70dfe1fec3c281310d5a1aac35785c910fe0fec26c858b019609c45dc81e11d2105b603d805b016e05ac09886ab0d5e0aa459f88d304da09c413981e102da3e6c2128bf69f371acc3568ac5891e162c3818586884b1bf440086d50df61ffc377807b00b62dcc5688037084905b603d805b016e1bf440086d50df61ffc3778ac5006e3c445cd8ac7077205b2788c05b0b92091c36d4ac58dfa200436a86fb0ffe1bbc03d805b16ee2b141dc803302db05b40414ec382d639ec6068ec312ce) (ReplayFast.packedGroup 6 0x87c03d805b016e1bec3ff86e302da109473e8ba7049601c403d805b016e1bf4400878f0e3605ac0188009000a00cc216817909362b6c226819504e602824ffc96702e21ac4163865b02da05ac213848f11fe28d224dc07b00b63e82213c6770cde109c602442582e20b1c0b6807b00b62eac5d88bc303820a9c4b380b717121bfc3fd87110936109409886ad0b1613e426c8f78893705c42478424858f05b424d896702e20b1c4ff89d9053a3ab45cb49ff80f6124c2488b971806092c0e18f408937259c0b6849b02621ab44ff8a3d038206fc47f8bdf14b73be45894a3d82da126c4ff8a3d1d5a2f7a52bc5cb149f1fd43ec4a3d82e201ec02d816d09360a7c05b86ff0ff61ce44ff86ab056a3ab432885c51d5127fe03d805b0926124447f8b9717be0a8c1258e86893705c4163cbb109223ab20b6c17102d619dc33786b107e605b432d82c71d062bfc213c5ed0f010b1e4b381710d6205b432d82c707e605ac03d805b0cee19bc10f85ed084e28f405b442787e619bc33b85ed0d62196c09886ad0df61bfc3ff87fb0dc61e1458484d90b16109c3c0805b09362e9a213cbab178610963668bc082db0b1c355816d0576109a0b6c2c71dee04c4356842511fe162c26c816c8937092c039442582e2109424d8f09053a2e3a24dc2c700f6016c35580b71f2e0ad479e849a884b05c44ff8baa858f259c1f9817102d619dc33786b1058e196c2f68425147b07045f487818d5a1aac52d863914ad10960b882c7084a1b9e10f8ac115fd10960b886ab01961abc163826d04e209cc01683f300f6016c05b86fb0dfe1ffc3fd86e30f3a1e143738781092a10945d38c0d04962e123c0c6ad0d563e3422446e797122d945f98bc2858f032c0b8813100b61abc24982c70162070c47f8ba517820e8c125831501961aac357827104da07841398ed2858f124c0b8807b146a0b1c5d28bc1053a28f2163c6af019628d4246817100f6016c355827104da07840f38273147a1e0414e8b61006e094403886e70ff61d341634781819605c403d805b17122ed45b283b9006e091c03886e30ffe1e0436883f50032138c26d80f1161a2ef40a68aee947b1aac06586af04da09cc246805b016e1bfc3fd87850e7228f47a28e8b0b8a092c43f8b9a947b04c406586af07460c545c48b65048e3bf251ac0cb02e201ec02d86ab0d5e09c40f389ff171e2eac5b6829d049600dc76e49ff82e201ec02d8f09178905c64b381709363124c60948ff8382070c5f3449b8dfe1fec3c2887f02ea3eac5f04171826219ec33786af02e20ab41d183a70682126c23986f7121222167478ee9090a3c9237bc47308ee3e94712449b893605c4098816b0d661ab47d2859316ae294231ec6fb0dfe1ffc3fd86e30e72016c4d8449b8262221424d81b70dee3e6c5aa449b910a05c424d8e8f0cde19ec35782ad02620e9c1d1834102d601ec02d86b30d5a1aac47f8b9716923c142c98a4f03ba18f475949b1849a01b4003822891ff0a9403d805b016e1bfc3fd873911fe04c415686af07460c541d3805b169e093411481e3168d23fe03d805b054a306a442c17109363a3c09882ad0d5e0e8c18a83a700b6221405881b716922d3c2e4824d0dbe08ba442c49b02e23a3c4428b4911a62b1c0cc8a3c910b04c40b882ad0d5e0e8c18a83a700f6016c15285c9016e18ec37d824d048e1ffc5a78b690e522b2c0ec449b82e20e9c0b581690d6a1acc356849b17a22e7c5ac824d1ec201fc0cc81af110918ee56e80b6893705c424986f70d66164c24883a702d61ab424d8b970c762f2a37bc1c31d7d126e0b886b30926164c337867b0d5e0ab409883a707460d040b5805b0d5a126c5d28b4903ba05043968a350ff6136c3738ba100de053401a8aea893705c435984930b26123415683a702d61ab4381849b179a18ee12688fe89370ee443f816b00f61e043c187ff10021b8c3c7842d08a22cfc4698b0482e305c45f1817102d604c4356867b0cde1aac24d84730dee24244ff8bfb1c4e3c141a28f83182a3cec18d863b136127fe2428c148def1ab435586f71dd2307424284811dca3ee237bc4731211126e0e0817100f6016c4ff8b0b1212087c05b86ff0ff61e143888c150dee2b144ff81711616070403d805b0262242410f80b70dfe1fec3c28c150dee1ab42c584d90ae2126c7614b0b82d61ab433b866f0d561abc065848f09262fd47cf8b9f0bda172452b8acd85a209b24ffc17113fe242460a86cd182527fe0e0817100f6016c4ff821f016e1bec3ff86e3173e2cfc4c58b7a93ff032c0e0817100f6016c246849118122e7c5fd83b9054602dc37f87fb0f0a0fdc381c6ab1d8905c65668703171e27fc03d813100b61ab4585858b1212136410f8eeb02e22c22585c16b00f6123c249848b17be2fa45f085c907722c2c43f4bdd8f062dce400878e8e071c0c566c47308ee11ec23a89091cf91c0e4ff81310d661ab4566858b0b0e242410f870316e52dde15480cc96e71ab4098858b09b2242403d81c100b602dc37f87fb0f0a2c2437d87ff0f3a1aac24b844d1f5a111c5fb4b0980b63c42566c1c113fe01ec02d84930916087c05b86fb0ffe1e745668b9b1f66125a566c07b0382016c05b86fd10021e3c37d87ff0dc6124c247848b02d62b345fb8fad16e610b2566c07b0382016c05b86ff0ff6)) (q (ReplayFast.packedGroup 6 0x945a5864c826301ec09886ab05521abc136827304e2234c59f8f0d1c1e3ddc2128391084e2e6c58d8bf718122b5460582a3063603cc27180d71e71109e33c8e0f0cde142433d83451e1a01ec35886b311a611b435786ab055209c40f0826d04e62cfc35a86ad084e03cc24d85370c7a22a420d831b03622bac5c98fb1173e066c22a88ac8c7b1ab44d284e309ba2ffc29789ac8937304c6018b8115b210ae1dc803d08a2035c04380191f021bca213c6b10d6611b435686af1f0a2c7c55e845113a20e3c4c9442580e20b1c55543918052009433d866f0cf2053c19e814702a213fa163c071153a2abc54c8a89054600f422880d7039339e4043413182622cd470781c88263383c47f40a580e22a540708aae80e3259c16381310d5a1aac357849b00e101ce3f6870a80e30e4403980a501620b1c038813100b61aac3578b2f1662092c74982b304e209cc1d181e11da90e4603980b3014a02c41638071026219ec33786af055a0e8c1d383411d2a2cbc59481bd16823c1459c8e0f07223a3a039ceb112ce109409886ad0d561abc03981930056112c065842a80e7109403986ab0d5a389c16380710cee19bc5978b391662092c7cb8e8f0bda12142e488171e8101ce16380710262016c33d866f0d5e0ab41d183a7062a0d040978e9516222cbc12680730dc61ffc39b8f69054a3e5c5a1442592ce0b1c33d866f084a109c74a8ee70be33dcc1d38340884f03640388b28884b04c435686ab0d5e109c14d8425058e02ac0388b3b165e0a745988b3f11a63a4c5968abf04e62cf401b898b08a23a42213c2c702621ab435586af084e126e780819288571ab43578131032600a43558270884f109c0388b3116762cbc2158475167910ae1258071167601f47a082c6884f0b1c038813100b619ec33786af055a0e8c1d38315068204bc74a8b1116762cbc03e863d016e11cc37b8ba911090b1e57982c70552126a163c96708560b1c21381310be201c40988b3916863e6c369442b884e1ab435586af0856112c016896e8857109c35681310856162c26c858707e60b1c10f866f0cf21b8474a8fa88dc30fcc771807100b62d0c5978b3b0b920ee459f83fb165a1e240f182470f8e1cf4115442b858e109c03881310d5a1aac215844b005639ac5a186d38d9a2d02215c42702621b4c2f8842a8da70b1c03881c9043e109c09886d30be30aa42f846d381ba0fcc771807116862cbc59d85c902d917c635a86b30d5a1abc38d442b80e22cf2213c071084e032c09886ad0d561abc2128b3c884f259c03884270be20724163821f085517c606581311f361b82215c0cb02621ab435586af084a037423980cb00e2016c35686ab0d5e2ce47138b3b167e234c136807d165a2afc13980b7006e114478e8086884f032c16381310d5a1aac357842512ce01c45a182a701ba11cc59783918b9201c402d8b3f11a62cb455f82470da50b1e03881310d6a1acc35686af055e3ac41638b351d5e064c01180f70e2201c47b78b351eae016c239848d092612445f08be717be0ee437d42c792120b1c758807102621ab433786af0cf211cc2468493092207242f88427167a26c46048e95032601f458f850901da138c4ef8391085517c624882af0dc110ae1c78f38884f259c24682af084e0abc09886ad0d561abc2128071092607242398eb1055e1aac59782a31d8a05b2163ceb1055e01c409886b50d661ab435782c7166a3abc0c9802301ee1c440388f6f166a3d5c2f8805b08e61234249849117c22f9c2158bde8e373abc0c9802301ee1c4638880cc858f259c163471181ce06ca215c42b0df7138c03783f50dcf3b04371449b80e204c435686ab0d5e109459a42c792121b9c1578071091a124c248849b0dc2109c0e482a3058d1b9e06880dd1ec10b1e03e8473055e01c402d80b70dfe1fec3c282c7167a26c43818e951e0e2c7a370c07102621ab435586af084a2ce224dc07102621ab435586af084a2cba213c07102621ab435586af1676109677f8192858f01c42f88429058d07260e281c9164a3a545a042c780fa016c75e416d80b601f4370887e80e33ac4038416b8a5e163a038c16d02d601c435686ab182a12142408bfb1c4e30220b6c16b08e63e5c7c9416b82d605b403882b302621abc1d1831500b61aac4b38e9304e22e7c13981e104960a74769417189b2162a0b5c96700e22e7c038842500f6016c163821f02da05c40b5824b0d62196c60a84270b8a1e02213c0b70df61ffc3a486ab0d5e1b6c0f08f9c884b07045f142c782da01c435586af173e2f8c15182b504da0704139849a82db01c40b88bb880e305c435686ab00e211cc05a847708f611d47128e7d1e5e27640b68e271cf62f820b6c47b08ee11d473e8f9717ed01c60b8816b0d5a1ac4163865b00e23a0c0b6890104aa092c4bf8b8c82db05b40b882c700e23a0c57f89d50dce01ec0b4813100b62e2421280b703863b847828bc0884b04c402d86ab0d5e1bfc3fd8739056609c41d18b6503c20c54123822880e3259c4ff81710d620b1c32d816d02d604c4356842700e207040df8a5b11fd01c6163821f084a05c4358865b02d601ec02d86ab0d5e01c45f48b8f0f02092c2e28e8b0db609cc7ac4071858e087c03d805b016e1bfc3fd87110df61ffc3a4842502da01c436682c504962b145d24071858e) (ReplayFast.packedGroup 6 0x1d1e3ba87468e4f1dd439347998f961f023cbc7cb0f5d1e463e587988e4b1f2c392478f8fe21f923c2c7f10fb91e063f887968eff1fc43e846d9900a1b623bcc8050fbd1dce40287d68ee31dcc3e447658ee61e9a3a4c7730efd1d0e3e387ee8e6b1f1c39a473d8fda1f1239cc7ed0f711cbe3f6872e8dab200436a473790021de2331c7f90cc51b663f9866280331b6400c46d58daa0062368c6d100311bfe06c805b0dfd1c6e079805d1dad05de0db81768e33019c3b247118d3a3992188c68b062108e603382388483019c120423d80ce08f211dc067047508fe033823e86eb1abc1ba44d18d1213422a9c6ad0aa5155635685548aaf1ab42ab45518d5a15420a3c065028d170e34385c289af1a2426b44d38d12134a267c689099d135634484d48c3f1aac30f430f8d160c3a189c68b06250c36345830c8d531a1435445598d5a15621c8c42107211c2e3458e1a80e301c4555470380e22a8237fcadf00d905de03d80f1032e05da37ec5b1005d1bee31286c28def1d640d5c7f10e8506a60d586c103511b4e0a783ae8c7b18cc233440980d210222f8ceed0ee116162c385890962155a284c3191d450e46052867b0cde0e4474a85f087230294156807d0d6a1acc35586af0c7a0e8c06481b503a2075459f88d31d2606bc13982d10c9a3a3c28486d307221bec3894391814a18f415686af074603243558e9305a2193403e81b503a2075459f88d304e614243698e8f07221e02284c0710a122a3a1c8c0a5055a1abc31e83a301921aac74982d10c9a3a3c35a86b311a606bc59f81d503a20e9c038858508520e4436989d30dee1bf45978b0106322cca37ec16f0df91b4e33b866f082a17b231ec6b50d66199c33d866f0d5618f41a086d311a606bc0a4839115c6054435488d90dfe1c0621488b28dff1ab446046fd8a6e10a45d28bd71702091444046fb8f021bec355816f11ad1bee35586af13dd1b863b987908da7029431e80710d6a1acc5488aa1152a2a7459f88d31d262a640d78a8905a209140cc888a8c7b0e9c052450980e22a4454a858515322a24079803d0332034c04181790dde1ffc38c43918d661ac423640a58d6a0eb44b380a4826300ac1f840a58262029403883911545029609880a507231ad435986ad0d561abc46982a90721126e2fe8214872309c40148191115206ca05bc65705ad029674a80710d561abc54e8aab152a2a3c15181bb0636029455b82a904e200a473581cf0721029603e805f00e21aac35782af155e029423a80b70dfe1fec39c849b1e1608c224dc2af0e0510ae0f28216884f1014282413192ce04c2212c2b50ca10b1e24785ec843f1c0405b413195e61aac3578131018e06d410f8b3516762cbc03e805f05460b1c5a18b3f11a609b42408b2d157e09cc01e84250392034c594442588a22cf2163c2bd1631087e163821f00e2105455142c7843e01c4163841515550b1e3578131018e1aac136827311a62cfc212821f00f606d420a82c6884b3bd409843178a5e165a10fc07b026206d40648f0d12123b8c10f831717c22e3c5f48bdf1ef60ee42e48425162603cc5398b3f16da00f400c86d510021bf43c180b71e0e034c4014425971e03244848be917be172433786770bda1ad435986ad025e3a9c5a8853714e6234c0cc81af117d0c5e33781310192242433b85ed018e19ec35586af062e2e6c6068f29084a0d1458d831b159a271a212c1d30d9a302a18bc1310192242410f866f0cf610941a288d30cde19dc2f68ee31e1a1ad435986b108da06bc18b8427173e2b1c5a484511f4606641c788a0884f1ac4359846d0dc21b4c28444258262032448486b503a6126c213431780f630547a48ec916ba114406b803d1e3d04c6038842515221054212813116862cbc59d8b3511a61acc33d86770cde1ac42f68b390b920c5c1a28b01063611b428443178cde04c433b85ed084a2d0c597807115222cec59a88d30d6619ec358814f067a2ccc23683170c7910960388425154610542128a73167e2db401e8b8f00be04c47af8be100f6087c35786ab055209c40f08bdf077210ac58980f3037e006436a88010dfa02dc06b8be288572e3c0988be917be172433786770bda01c45518a7317c2234c35a86b30d6211b45f1814908a206c457188b0884b01ec09886af0d560aa4136827311a62cfc0e08425082a10aa37bc5090c723caa215c07115560b1e0388ab709022a7402f82c6884b070403d8131043e19ec3378425068a10ac3648c0c88571ac435988d308da2cfc15486ab0d5e09b4139827100f619bc33b85ed1dc63c340f0842b0c7a1b847d88b9f16c2114406b803d1e3e2d22370c31b163e2af41c78fa28c7b234c35585090da63ec431e8b9e8a131ab43558509135d1b4e35585c917f62b4431ec4510c72266a284c9c508522662215c07b164e30547a48ec9180a03cc215442582623b8c78686af0d560aa4136827311a62cfc35a84250937053c1d5442780e22adc1c8c6cd156904c635786ab055209c446980710d6619ec33786b10cf211b42138493092204c45a08b39166a2cec5488b2f167a2afc1c88451068a2c04284831b09c62642098c4270922124c35886b311a611b435786ab055209c403886ad0cde19e40988aa317c22f8c5398be717be0e4422885371626142427189f8884f1abc35582a904e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c1154f0584e209ac1768f0186f60dd277fc1e31dfb0a941154ef9892e0d0e1a187a09def177c5f34ef5856e3e9a777c0bf017a1942775c45d1dd30ef4221454b8a96064a773c1f1047137fe1be8dfe9dcb14dc0bd4ee389663b861e586829daf02e41de8055005d3b562a685069da7040427a81469d9706844384a358abe10cc51a4ec59d8a1a0a764c51b0b1d3b16246861707961112761c78f0f7d3afe3bc87549d6f16742cf8a0c9d631abc1bb86c29d5f12a4756c6a50d053aa62ce85b69d4f159c2c94b9f869a2e7a751c6bf0d7a3a560d781ad009a0272237c43b08dd2cfe59f86069d270bac08d83109d230f741f5802e826300740984e8780a20282599c59d0b722ccc3ea4e7f8a5a1aa24d7c9af00d932e61bf830c995b07f42df4c67995a31b42278c66995b11442298d1a98df32e46378319195939f629986a89cf714c43544e798c521b0a670c5210a05334e6708cd303323142733c525099d39962dc8e2f8efe1d62712c2db05fd386e35084269c2b33740cc8c4a9c1f07f4704c59d0b71381e1d183ac9be310a430346098b3a18226b5c4290a7134be3ae87b08ba317443414ce386b6325a66ac77f0b6d32360fe8b7a98270d541d54c0d98263034671819b1919304e6098d2e96231a2c5884c978d3a1aa2649c19d032e320263cc6c1076130761bf83aa982733540ce8c78981b065c0cc8c529813066c64b45238d3a148c3544c058562300e0f6823a97ff3a847784bf785562f9a5fac05101392fce0a084a9099e10342824be983e607d43414be783ca08ea5eecbdd08612f8e2e483f897c303cc5d54b51888a112c2af8b5097bf01f423f81d697af01345e8c0e7050a02725e6c1cd06e2062a5e5c2a90506079c1344adf89622b7a5e1c59d0b792f06228844f18a929ce53983f4977b00cc2288084977314dc21647eb80821faa5dac2b301992ec607780f3188d2eae02e8e7e9753015c0174ba78b5a1a8c3414ba5839603f40a34ba183723bbc09a4b9f85ca0e1c1874b9b86e238e25cbc0e701392e4e2b6809703652e3e1d881d117130ab41d14b858926381a5c0c5630b2d2dee2cd85b896db1dcc3e64b658b363c8a5b0c11f061d2d760938355061d2d5e2b186c296ab158c2674b518962154a438c0f7031521be438860110dd2d3e2558e66969712ac2674b498c421b0a5a3c35b0d512cfe2db8b3d8f5e1f8a59ac65f0b792bae575845896671d7417e4b318cfe170a596c55d09561342594c4ab09a92c9e1068310964b0d541894b1f8d4a0cfa58dc3e7163312a42694b1389521342588c37f0d852c361bf830e96171de439f4b0987da170a582ce551ed92c063528141067d2bfe285858e95e7169430f4aef8ac22b7a575c7790f252b8e35281410a32140a56fc1830aa50b4e2d485a7005d0b2e16582d295bb0dec3614adb8a52163a56cc10b033d2b563a3827e95a30b441d64acd85a2196a565c2dd06c92b1e0f3826a958b01f4560c59d0c192afe252853e957b0acc1b88f5c956f017c3c48f131d323c64007822a956b01f424081d6955f00741094aab8abe155a527ca4f0b992a8e028809a95433c9c3c14a9d87ee1b9e373806c95330a7c1ca4a958b56187a548c0d508a600fc04341c981aa114c01f81c8951f159c0d94a8980720fdc539c6e700dd296e64984551ad528f6022809a946b15fc258855093ff072c07e818a93f3152c6f849ef817e02f43f285ab0c99278e297859481073b2c04149df82060b9c0c546ff83761bfa4ecc1c506363bc24eac14709da059a4e9c215070e274610a821705d20c3a4e2c0d7007e115404349b18316063c08285508dfb16cc37e45e7805603e407d84090bc317842f38682878f15ac36143c5878e0f1434149af9d3e08aa4d6c7bd0a71269625285389337078c4c58e9f04512666172830c93270e0c1d54991891e10224bfc47903ad25be03281d101992426019845500de23fe4f1808491af13e42c448bf9dbe3ada05bc2af016d22b620e81609153166c2de48a187360332442c1d50ffd220628a84a91ccd20e61da83f4902f190c066480581ea051a401c1db010a3c9c395480189261f923ffc2bb1c291ff679684968ff70b741af47f988aa02123eec4a30fb91fce2eb84088e7704cc39d82308fe307ac10b47ef8d0a1b0a3f6c4dd03b620e4099413789c604da3f5c4c102211f9615d864e8fbf15a436147dd8db21d523edc3b507ed11961f1846687832b7c03743bf87820efc3414297809e0a5c232809c8faf01b4750871a8ebf1d7c3aa43439e0601b219dc33b0cea0d0a3e8cf0f07ed072603c81c88db7017c36d463b80be18ea3e7c0d31e3d05b623e816c8dbf018436f47cb824638223e4c0dd092d1f1e23c849c8f8b0a7c16247c18d5e38ba3ddc1b91ecd05d623b817480db016c036406f80b601ba114c05f0451021e03c808682f301ec0bc417b80f605ea1fbc06107ed020e03c8082885f01f421743f580c20fd21fdc06107f50fe603083f8845b017c116423180be08c2115c05f045508be02f822e826f017409b413380ba04ca09ac05d026910b603e842c810b01e4042408980f20222218c07d08611ee63fe87ba8f6f1ff43ed47af8ffa1f3a00cc7fb00311e9e3fd87b68e131fec38441d78ffe075a368c7ff0da11e363ff87ea8eeb1ffc3c6476d8eea1db23aec7750eb9) (ReplayFast.packedGroup 6 0x7fc16087e70ea61e443b2849d08ad1bfe045829100f201f43168629101a1bfc10a8ca28dff18a431688228523149435e82910b26218a29fc447088a12ac1de84d4852320342928825103e113442a880d0a4a209471b86290116207c22680790522032c15a8445005a0f0c2fb821b104621bc6508ca50b92326a148ce370c52207c226807904d600b40f38445091a12244118ca1194a326c2e485f710dd08ae2e4822a8117203429286bd10e6164c431853f01ce02f4148881f089a1bfc04580bd104238dc135826d03ce202a37fc0a1003e09aa29fc291103e113435e807b00fa2fd404f809d009a1bfc41388190ed21efc429883b1956215c29f8abf0942135442546ff903e18a4226809d009a013c022801f013e38dc13582b30552208c0ca807d1b0630dc67a8d7f1b1a092c37f8d5e9957060c2aa4873901a149440f844d0d7a21cc2c988150c5a218a439c81f089a2094434c09d10ab007c0108849888a032c135482399fa07fc0fd8822904b208440f807d00f218c4316886b158a1f9c3c8845907a2212c41788629043207c03e807910e620943148869040209fc3a2879108b20f44424882f1041214e03d8aca905f1af456d4815817a02fc135802d08891496406881f0d7a01ec03e80790ae2149443988250c5221a4100827f0e7e1d1472687910a7a116442a83cf07a2212425588528a4b3ec44068f79103e15c42928e37105e02f4135826d003e079c32c880b8c5201f403c880b1956350c651480b8c52207c226807b00fa0394050881503420dc4405482f901a207c2b885251c6e3ec47bc8629105e196410a807900fa328c65586291a8732c41218cfc987b124c15a80cc905f38dc314881f089a027c04e801f008a013c026826b05660aa440548159a8634fc6208cfc9017065403e8079187a310440a880b105e33f640a8201101531066208c370496360a620c243048e310261ecd7f1b4e33f46ca8d63187a094437f4fb1901a207c2b88525089a1afc2458445088e00b401083cb078615347d84fb39d2e01b27d8c07b00f238dc137826b017a0acc15a809d06ea321463e8c750cea3eb62e485ed10dd3de635e8f78903301e40d5827f03f620627bcc8790a66165c43145258d7a01ec03e80790c6218b44358ac50fce1e443cc84590a7a0f3c1e88857109612ac267852510c52096439862d10492b5613f885d90ba116242fc371075921763a3879a908f14942cb4843840209fa410c81f0d7a01f403c885f0c4e188c410885d040209fc39f87451c9a1e4422c83cf07a2211c42188538a56133a421c07b00fa1284255853f10a520fe0c18f78905b079411c481f903e18a43178842903f207c41f862b10d5207e03c882d103e18ac3128873104e2106562820115aa1fa240fc82d00f2210c40f862104022104417c27f16162b12416c62d0c66210a415c2ed06792036406882e903b1454267480d8c5a2074314882b0c4220b456287e30f5e16742dc81fd10193eae29085009f530aac11f4fa78052007410c4fa583ca08f2116ca9d04593e8e06d822a9f431a041a04f9f8dc601ba7cecea100dd1bfe01a86fe9f370b9c1bc8374900b20140b3464b891a0ad430d864a84572a741154f9983c609141144f9389263e360ea85869a6f014c0964c8387a22f0a604cc83181234da7c3c56309a13e1614187c09f0728bc1e88a128a9704142a547ff80c603943ff4a3d81ca28f27c0c2831eff17047bdc1e7042d3de625585529eef073c43845af8b5e00ba7b9c3b7089e10b271bc1ed1c6d3c1e082854f032522661928abc9123176411f488f891615342c34889870a3c1a43dc87b1112223c0ff8890911307ec0fe889890f721ec444820110f93c7e2b383891e3d19260328339066207c434183cb005d191e32380cb0c9119c633886690cee19f40f88f6f855608ea7b4c05101313bf62e48efc9ecf15b40d94f61818a030c329864c9ebf12942614f5d8a9a06327acc1b901be2eaa7abc2130b8532ae03c807d1955320e0ce819719053d2614282d69e8b01940b14f41838e3cf627181329e77157c2364f2f833a034c0424f2b8cfa1352794c275010d3c963d8875d06093c8e71785be9337091c4cd4bf38d4a2fca78fc62d0d853c760dc81dc80e30e440384f178e5e0772788c7871e26387478c800d02651f3e150807b0f9d3c3e1518f8a9a6718cc7104c919e1e34cc0cd8c909e1f06740cb8c7c9b9f3b7c7784c2f8876187a613c633012e11c2612c0c5004e36da611c3b908592f860df8be0984330846138c1f03323092610cc211846066c6174c21833a065c6104dcb840216fa6dbc62b0c42111254ec017000e2a722ccc5990db10d6629983589b23166c2db4d158702338e16883b09887157c58848338dc63b041fa481395420212408c6310d850d66419881100ce018c00d8025188636dc409824d048e373c6c883590bfe0862408c811068e01940318164902301a403380651cbe338c1ad8f0f1b461aa46e58d150d36137c4084a89876a2a2217fc2ff1c5e16da427cf7f058120ce41980c5018201a403285891e22161a419c0c501821a742c44811909e20cc11288109e2312c42824f0f818a030464b858897270e245c94f0d86f21b0a785c37707593c262b086c29b03092c1238d809e0f18c41068b3106191d3e37487870e9d2a660dd8a988457)) (q (ReplayFast.packedGroup 6 0x216e2b0884983063ac43358552902b0ddc50f88490bfa215405188150d5e10840ca812d123a042c5788cff0ab6216c50383d1127208040408ad499ff0ddc35787ef1d62251467f8a149a071d741814af182161084578855b0a8e329442d8ac10fc61d5c3d78995190623760ff820111b926564ca892b04020b6c181485b9406216c49b808118be1b2c3638c5318c20e641cd848d01992bc6758866b15fa154c1b886cb15e133fe0408ab8923b24744c387ef0ab625d248ec42119fe1fbc2ad897315821f9c3c8895507a21164040891c99ff24944be8aeb12b532961bb8c9b85da0e5c1ba4aeb81020f445758ac0967b16741e88ac104022cf42de4849805200ac4244af587960ef47ab4ad1809e026a3afc31d0ebe38923e9c7d30faa1d743cb83030cc2131a50fc0c3143e2bd41bd82d104ae11141e48a290ab62b4250fca1f15eb0b4412b85f5084a2b3250fca1f05a2095c64d4a1f8186287c67f82d104ae11140158021077a04b453d8987142a23641e8810b15ea32945374cff86f633fc2ad8ca50cd62b462a9837115a133fe12e82590186287c1688257088a00ac010812d12f233fc680c10b119533fe22283bd0842299c505859d15820f443f18d010d961b1c67f8d0306da10941b883c90d5e154c6b186b9137e0b6c34987b9094629043508ee2994b156c3054b43897206242a94b4183fe2dea57fc3d11c6118361e8860c95bb1abc1768ba694f30f0c2448444943f15840c18ca493b70aec32d48b787022b42391c723157d182e3578adc851f15cc29c40c381860a3c2b68389012e182c53c8ef5032606ba305c3890ada1abc36186851cce3a9c538428f851e3e4453c818f0c162bfc5138565146622dc4ed8a1f02de0e043f78b410d8e2d0a57fc60b051e108457f898911b627cc6fd8a5e95ff0a3c3058e3f084225dc53685ff14ca2b043f4876d13ca2324528816f1595182e1478f9115990a3e357837b0c160a3c51385650fde28ca305c37b0d5e0a3c2108e010aca1fbc4c48a8511b6297c08584a50c162bfc2624e0192ee29c4536842114a22324252810b0c1613142858e5f137a0b6c70085f914d1182e3d687a90f1e393430586c70a713bd6014802b04e2032c2254a79818e032453c4ee58f1e2b0276dc02104313abe259802e9ccf2b34246844b077a208a72ac5650fdd147628e869d09fd38fe2b285929c03167c3478be29bf705bc55f8e4f1595369e2638d958f2e1f4a6c7c48d1599363625a802e9b070cfc6c0c1cb01fa06326bfc6610989358e1cb8f049abf1d5c1824d438c7229a269fc639130133f601782f5198b12d4341460d8b3a18342db4cab81c63af242fce4d157d1c8e3918ad8900b1994361428f86f6096416882570896009c010885f051e0a64168825d19360862147c2d104ae1abc048845f019a38841cd866d1e01095e246865a8187030c147417f900a0592061ccab086610dc7a680970712157c5c981af071206040bf8cfd04ae0aa466280c299fb09c406681e7059e0a62662c0530531330e5658cbd9caa3d8a306cb3d0c1932ae2af81831c02154a5f1cbe30c1f167c31c860e851f0a3c2af85530abe1ab43358e20818709c4061802e994b154c33586ad15b930de02b8470841f083c2e1428f986e0a3a651c8db021628ca61bc55f0b252f8e3dc87e2929f14c42c748ed856a196a1a2c65b13110a3e147855f0d5a32f46518433194a2f8c2af8421129e05a44ff8951068a11c41e78c3714de29942ce860d0fc61fa43d7876d178607fc56588ec986f32ac61b494f8d5a157c3428e20868b253c4b989750b3a18343f4876d06ca0b641708949068a1a7c4bc4cbd8abe1ab41bd86c304ba0624147855f086e11c465e83e5005d2e8602e8ba0997b1a144324cb1869e0cea264cf25099130de1688381186d32ae00f801d04e2031c0c54ca5817a02ec13880290315328e3438e20994303dc0964c9b8cb60ad42f78650986f0a64613c1e704310a3e2198285051e02445f183ac97e70ad47ca4be385662f340e6802301992e7e15a864c96c3037477c408381a6020a4eac1d313a91fb60de87ec8e9f03743a74509849a14225aec0e305892cee06c81da967314645f945e78922179a0b6c0dd02d92cbe01e8f2895e709346c04adf83863b92237c55f08dd27e63448eae921312145f147f981ae1fe2447c0d7121121ce07087c68f8b037c3e2486b8ac6399a434c561195520fe2ae883e90c7015c7c0485788ea3dca425c1cf111d20ee0e78f5c904f0e1c5b0482580763cba411c56d184d20861ad8e7e903f074477a481986fe2d72406c56115bd202e03d86ab0d5a01f459d8e271672259c5978f97168619dc3378fac8dff1abc01286ab1db519c63118af28a97073c2a546118ba619c2292c11f173d115e1ad85228523073c4fc421b8c3238fa056c2b11bf5028e40a88688117203403d807d00f2022c31086270c46209c435820104fe1cfc79a8853107602b40518c7f0c220dc466286c91979028e056808b0c42188c435880d00f201f43138827040209fc39f8f3510a620ec03d861104ce028c6c78d3f06e21b246c640ad8c2a022a051c04f0435022e406807b00fa01e4292882101160a446618c7f0dfe028c41388190ed2214c41d83710d9632f2051c07900fa207c05180ad015609cc318828d050e21ac6518cb1158a) (ReplayFast.packedGroup 6 0xff41e6492187c224826f9c48b0b052bc62468af10895363e7618606897700b425d4d7f840237ea6afce4d0f9930961e2840897c70f447af8b839b2a16fa5a1c2e715812cfe084850b09892bae2ff8a0484371abc10d4add817e162256dc589017e3a8a56ac4b31c052b3625983ff07992b061aa8826946f122c2234a258e0e1e0a506ce4d0a7517d616d81fb0be9281e2458444940b17f4538494983ce25224fec34f160127ee15483ac932b0d3c4ca4997941625d45298df314dd26561cb837d075525d652984a5145122d645a896d89161622131c02504c603324abc37512ab0bcc17a802e929f032c05f82d692930aa4135421b84361a0a49cc1111d3a076a497c6871cf124ae02e8ef2924315ac090852b09ad247e09081b2918f07ec17e45fb818e0754724428f894e0a3a224c3bd0891028e05188150bf522d6051855d15b617ee30085fb14dd182e316860a8bf718042fd48af809a039c04c489b8ae6290243dc7910cea38dc2f647919c560dd22fdc791014617ec42ac6890c5620fe2b48eb0905f15ac09084d4902b158c56d4791814620fc3c888cb0d1215744178eb08f23028c2ae86891d6218b43c8882f12791e46051855d0d123ac431584ab0aa605a4210882f14161e44307879b8bee29aa34ec7570f5e0c0c34e85bc8f231fa43f387270f221e6a3eec6a10d051ede6bf8bc28f37020422c819f0d3b0f3c08484d48c1b183c53540c38fc61edc2e640a38c02030c0518e3f1451028e05185fb888e1124065848d005a09ac2a7c62d15990f2e25284a3146d030e061862d014618ac2a740c38c02030c1e585fb1d4e23622fdc3cb14dd17d61a482fc8a3b1abc6ff40c381460f2c061851d116a11242fd8e3f14dd147630080a30796030c0ca89870216251453d8a6f1c7e111c2248a15017e00ac01083bd07a2020404f812d18a90f2e2fe851d018638fc1e584210c0224f453382010b3a17dc5358ac10b71153e2238449019600b413540c38146030c6c784468797028c28e80c30bea1abc2108637091a112c1e483cb116a153c2ce86070fc61f9c3cc8e3f12f21a141a8894912da1a4c25285390f7215cc16c89630d3a1a0a2a7c3770d5e153c72a89728beb17d430085b5042a25e449288e50aca07f47588b7f0d8e2e0a2fac3770d5e153c3f785fb0aca25ca2a7c97912fa15946af451d8146111c22480cb091a00b4566826a82d715942c740a3902a028c35e860102d628a2051c8150c5618b421080a30a3a153c46c894f118d153e31586bd0a9e17d4306879b140e253c50a460d8c5229ec4a78a628beb18b44a2894f1271153e4c3894f12e9147640a862d0c56028c42a860d0a3a153c10083d110f6180435e85931195153e40a86010c521af456a451d902a18b431580a30a3a22bc4a788b28a3b215430688150c5a18ac3148c250d7a1adc210810b0a3a1674100889b0bea2d0c505854f133e163c16d86930a360c0c3ee89fc9237128c36c489b8c5618b444d8351129e28144ca8ebf0c1d226e31586bd1426282c30787e30b1e1d5c3d5850b1449147653c84211406283c1a8899705b61a4c28e85f51d6e2f8c506451d8942128c28e89fa90f7042c3e98bc28c1b205443d860d1135238e1e88ea88c1b1084306435185da0e5c34f83511c6e0cf244dc62b0c5a24b44a7892a90f718a4316893f129e24da42ac8150c5a18ac05184211236215443d85f5113d21ee21088150c5a18a431580a31236215443d8aeb0842215431585f512b521ee2fa897c90ab18a43168855123e238c44d860f0fc61ebc43d48e387a2020422c87950f261ebc3bc8c8303fa183c471491f90aa18ac4ab860f0fc61ebc4aa894f1c6121563148e008a9f1a8c3578ca50a9e21545f48add005d246e40a862d0c5618a4210891f12360f44497862d0c52247c2ce8921167d028e35e80a29c63167c7188e6787a216da718c62b12b538064b9897d129f1af44a7492f8bea2492424c2db0d2e1b6240ac849102a157c2c986af125e28a26fdc2db05f935fe7178304909320542af88491abf1a1c7584a1f8d460d02461c54f0d05212640a855f143e21242c988c311952b063e687790c1d287e40a855f143e230c2af859314dd28966bf8302943f287c40a8dfb0abe38045608e310402164c2af88c30b3a042c51289be9583042c2108e3104023ac41cb86651c6e2b0441587e3068e357a718c8c30b2624f2700c55f11862b526fdc55f0d5e0ddc3f7859312f113fe350840509fd1e6e1e880810f35358e31b865a99ff013c0504b3d868e39f257ac6c70c0d2bc61e48ee094c317d45304ad58b26299a512c2db1cca0c0a4fac1b9175524be1bb87ee91871a14758479b821611643ca879b0f561c9c2638ad9094205a42a948b5805a008457a489781021162051c0a306fa060c0d7485b8cd61b0a40ac815112e1abc42d837711721fbc2ad88b4912f205450f85fd112e230c51886851d62156c51248c38d5e10844618ac10fd21d1c1bb8ad50fde156c497820104fe02044fa4ad5926227dc4aec201123b020413f48c394561a14758855b1445225e40a89610d0a3ac42ad895c902b287c2fe86af08420ddc40a885b112e23643f7855b118d225e42d83770d5e225c48e87ef0ab6230c56087e30f5e22bc43dc87b1905247645988cf167a224a44bc3770d5e227c3f7855b112d))) (q (q (ReplayFast.packedGroup 6 0x18943198e488ea7038c24c42c181c60b0424c87650ea53f4e1098e371c713b9601a80f1032e03640bc8ee500dd3f4624188389f9f11dc26f88389f9b0ac40664fcb88fa0ee41fa4fc981e206dc0bc41f584da09a40fa861e967706f459d4fc781fa20ea09bc1c7026d3f161da8fc389820f525cfc61b173d3f060dd83c09f7f036c0364fbd8dd201ba7ddc34f06813ee60c1837d06e93ede30d8444878303641e04fb19e6601ba7d6c56b1c751bfe37f80c100463ac436183830315219616e86d88b9f2db42e7486190ca18044304f9789c629ca3f0c7e10c113e5679585c29f2317a451c4f878432085c7c0c3851e230b941a6830e8e9f11dc3a74b5d85422d72189c387062520862b08820965f186c7c84b098c5e2c223ffc1d50ffd035606a8b2e88df18942374e3786f238da5a5c55d169539ee34f83531cf511ae02e8f1088d311ac35e84688fa317243e88efc967f06e459f4f79807201ba539c74f1c3a1eec00a800514e53dce0248e5c9eaf0b3c16480cc9eab129c0b7853a9e5f0e143614f298a523e1a792c299059209c2791c39705060eb277cc14506813bd63398675020d3bce072809c9dcb3b343724ee187062a3a761c4a5098d12be25584af03253afe44d8a529d6f12cc1e64ead8276041a751c2131d2707945044ba785ca2e9a731c6450552196a72dc6af06fa228272cc3df095a1352662c6a1198939560ea83749c7b0aa413647f9807e1fe2137c1e704dd38de173830e9c5707340c94aaf80522aba4f5c6ff035e06cc4f580f71e9601540528d5f877a00ba6a1c133001a075a59fc0ef026527ae01680290d5a064c75280c913d6029256ac3c9088529e63438b3f0d0e29e456a435181760d4258fc14114122c7c641c2b7047530fe0d08166986b0aec3284be189c62f8259fc2e51d592c4e3518a4d0d052bce01a806e9407280c61a8af31af92bbe0fd8f6295d70d040808682867b293419e49d593aa057253cc6a51989298e3228268834b06943614a6185d20bac0174a4d85de2932528c1d302c92836476826c940728345014a4d85e200ba51cc2b9047506060c08556946b3a4c18882e9005d288e4f8863913d928361288243187528263528e628627047c1894a039b262bcc61f49b781f203ec34149ad8c4e1aac3614973921a0894535491b811a06ba450c5670d8521ee1cc88a090d3189c35585671c41009e00d802700c601a41f8841e90ab3c8c17e48218306155a406c9430402260a3f1c20103fe237a3dfc3a117691e562b88ea68d8f251c10089888d3b159c706460d8ace165a303cf55076117ee20b85968aff04a429fc567062d14f6348869313550d4605f858a84c712942538a1c825304a4575835114cd06c60f38e5a82530d4453788210ad6167413182ed05ce0b64340835106fa24f44328979137e080434e87950f7a1f8c538869310aa21a4505853f14a6129c2148a410c0e183431b86c7025214f426a8169079e20340d8453f86a229c413182e712f21a04410856b127a0b642ce82010d3a1f8c432837d03062bbc2fd85570afe108429f86070c1a18dc094c56b0cda3ac417a82f30cfe0df4094802f080e21ec1b78659075914fe2b584d50362117429f426384c60d4453742639042395c48d8351127a0804410826314a6167452084a70f7e26fc34c88688f7f0d44410826314a629042538ca502d229c444d88550a76282c3df84291dc921a616d89ac8b5f1a8434185ad8b5a16ba131c26310d1246e1a88ac112f1098e1be818304c61e42434c4ab0bf520ae28a8b1290430d445758a6706a20df44348b4314de24f44bc859d040220ac340866d0cfe0bcc17689bf14e220844db8a0b12ea320c0c185610aae1f342108a790ef21834303863710f520ae1a8893d168625e41008a6f0b3a21a4538891b12ea26dc4df8ca502d225cc1cb882a936f0b6c34989ad8cc61d7417e83491219246e1a8893d040229bc2ce837d030626b46528791141626fc1318c8305b61a4c520891b0f99203603f845884c70df40c1802d06ea0e6c2b0880d096215fc2ab82631c7a1112415c665105526b61be81830f220dd41cd8e3d1042098c3358a350bf5265e15e827892e7208450589971abe320a45ac62b08e11f7625985ad0fb921a61a88a2890570d3c41548218c5614721a8c457104221a41a88aeb06fa1abc53189b71472299451184a31cfa280c72c8973116a293421485730a721ef472a859f14c121a6410845710d125b669784c6927728343aa486986a221a472c8ea30c0225dc5368a2714a216742528a09147e26f421489ac90d30d441be86af0ada25b45368a270b3a21a452884a51cb225dc1ad83b1057a24ec51f89bd040239543a0827890d31abc1be856d12da289c53681831c5638f425086730cfa1a041ba8791073638dc131843310d2123c24985ed1a8618243f187ab06b61aa459f81ac9d53365464149ad8ae626b2751c68515d61584758863508ae22d2415ce37105526b672a89ac851f10a41474adb812a3d9a45ac37d030617ec340837507361a142b08eb10d5e22d473e8adb10d120862b588209cab0b6c34c87b8904320843398e549cfb15b44b64e799c162dcc42b4e55824214b4268496d8c561fba2fdc56103060df457785570bf625b2718c7470fa938ae0c1837d15562bbc21985fb0b11380611285cc9bff) (ReplayFast.packedGroup 6 0x6dc6298c45188e2e940a783150666314462685c91f3209241148c611896078440080491a2a3f4a845d01d08ea0384030807d03ae1e740708475092e106c5e05089817a02fc327501d85360a741508c4d203a318283dcfcb1e0f138c26d8c4502a231725e7c0dd00d92d760f28f868c17151c305478d81c61e343ce848509391e962e28c048e9b0c541cf839718923c1c0dc8bb11de11d0e38d8c46802f316c15285c9090a038c5e78c1f002e0924628815b18ba31247c487a10f4a3c4c3a183f707f218fc1d983b920f6136c3028c5918be122c7b38444802f005c3a68b5c802f17242428f131e7e0fdc00b8efc979f038c1528bcea10f11dc62d508581c6316a841c47b18b542060de8c48935f000c00789ae9da7051c76980ff0bc13e2e7c58c449ecf06d40dc81b7188a311c07e854d1f8e064c1be8f66a0ff311c83ec1b7189141ee00882a101c611dc0308bc4a0f317142e49077980a313283ac72901c20772839c3a718a541c65828f6a8ba317542e8506f871202340d94d019a0225e2669cc8b19a541b627e8682a0d704fc0b15065894e363a682d0651a0a114c62d506588aa113c62c434381ba0d0c7094b0796fa2c1c5b8906515c93e462488f90a0d31a1c34581e504313e467c885e9005a1022833c1b909be04d2832c4df0125418e02b83f0a0c30134096505f89321e7c5b9842ea0bb01540964e13889e384a82dc0dd093a3cb4037410d821a1a1c3428a6720b307fc4864b1789be136c5914af7962e2ff457b90450125415e5d5846b1c2b00541fa4df1839e15140c745438206062a22dc45b0a86407a66dc59f1be130266048cda9b1f10a46c785389a4f38546674c87990e349c0cd8cdca09b2bbc821c6f704f132260cd8c88a05b16242ad85569e5706640ed4b098ad20fb47958b089e9b0a647a68b769f8300bc0c48956841f18c41f7820e9d3716a41038b0896d71c2c71b805320852d1635d83b0966f1ae47064963837a077249bc2811c6216f23f2c48d0fc9237646e8960920b10d430f48dd87a2256a44cc4030a09077e06e80db176d024e28586b90b2e024a086c68b0219024e3458093021b1a144bc4093966e1304285810912c6057c0b386b90d76042c0868e9b1f8206cc816904711ba077c5c980930d1622647388b6e91331a1c344868b07e200b410c889916d5077e343868b042a2a5c5a28b6f01b22de42068b7103be1cbc3a748dda05a1aec35c81b30d0e2af41d6828511ba24dc0fd89049f832cdc085850b0d0a411c4654e9b8212142c4b18beb869e059a5b5ca97168a3f045b54bcf849608aa59bce9b20992b3e06c806e92c7142c4b190472099258e2608bcf12c6105420d8beb17de11dc07081df0e6628663b2849c92c7065428586b900ee01d40848963068e058403186bb0d6e06740cb841b159e2cdc04c8a3d1b02072c23384331eae0ec24b1ca1909822f3c28586b90cca1a2c335841508362f1c5f78597029e2c542828b3f0372258c776810b0e5a400a5e7c41b16a5286674d8415083628640a78bc7179e2f2423b850d10723b043d94a198a161994344866b0a0a286274dc50b208d16de74d85b6a0971ae482580cca0ab0adc1d450539d821dda424c59b10914146085895a9027035c7e584511025413e06e8f78a09b1a143448a28a09715ec76450498cca19ac03280690a09411e35c85969f8b01047e2504589be13746004e8981c63a22821c26104ce085a700c6971c01086e1b9829104350f1e3448389078d2cce0ff834905b62cca820c5ed20820cb43415041856e3b9a4dbc9b7005d40fe02680a0a07b0adc1918ee6a0770ba41864a958926122c54a4e55839e395281cc4a90d4a050428250378d121ab42ae86c2927303bc0dc8938a06b156c2b3818c9de701147794ae389522b8a698c38f05c20d7a696c4a71ad5322e6988c8b033634b2819c6570c9540c607b80fb0aa52076254881ca05f190454a502d8d761ae40d64d31833a322a63ac19d032e31d2674c1e50666339615b8238845712141154cdf8376038438244d78ad2135a63dcc7b0336065c6474c7b98f606746984cd199a2313266dcc5d19b606646744cd799ae06646724cd199a2066466f47d198aa313462b848503c60ed43e84c8b9916065c63b502b921e239410088dea05307ec0fe897ca04f00dc0374329847e08ec19481f0a04b03cc0995023870606ba810cbe904d13ba6245854d1dd1407e2458ee8a03b07b480dc5d90475406629a818ca02f0a7c60d50158ba61a0a809c4df0a1940461dc847d07ed403e019806e9f633ec40ee500d85c20d82805c333064e0eba804c47b090a32fa744c2a11d122d72803c1b913763bc2802c563108d1d263a486f8a00703840ed48a39146221c11288c4a00307b47ffc2b104713ff624483c308113fee10a842b05ca0d2c1bf8053061d2ade55b83f70022005c36d4ff9877a281a7fbc43b15553fd615c823e9fe7042c7124ff182820592427c0db109e01b27f7ca61005e04541874fd586f20c42749c34d05ca3a4c7ea4fed824e14ac2694feb8916110a5d3c68b174d3fa61ce83a89fcf15a42384fe584ae190c30f4fe38d8213427f0c37f1fb53f7e25a85049fbb0d3c1d74fdb869626627ecc78f0c11310e3568c429faf015c6af4fd5869a2c7a727ce4f0a753e8e14e8fa29c930df41ba866d0a3a)) (q (ReplayFast.packedGroup 6 0x31343a68872970b315c1da847707ee3c4c3d088728c9704f4245864b00c603a45bb464b8c96318462b8c55183e41e423b8bff1511192e62b8c550cae04f424582af15e2307c23b8bff0c96171454449d997fe31240de8eb312c50a1e15582d70e86122c62c887f180a1e2c376838117fe0a0c80081ed050e312c54a8f25006e0e5c0368c531e2e0a9c62281c502d91d0e2e290770b8a17245c28c6088d711ac1fa41b589be415a0a1ce1d0dd23a8209ec13d189a316c0a1847918be075462981d3188a0c6c62481cf17622ffc803414398b606d4624814318a607440e681d5188a2ec462f874318ba137409987170ffb1d94439474398b62ffc62487fd183e050c62981d1188a07345d8813d189a056c6288319200d050e62d8bff02861ff460f8743189204f4626805f036a0a8c60d474398b62ffc3a18c57027a313403d80ab188e072c0e681cf188a314c62f801309ba104c62e47fd98b62ffc09e8c4d0ffa01ec001800d188e072c0e68c4518a63e744ec4d058e1a3d1a3fecc5b17fe1d0c62b813d189a3e2c63085d7081a315484f829d189e40cc7bc8d050ff9427e3a18c57081a315462d8bff027a313402f81b521373c647818f789f17316c5ff874318ae04f4626805f036a0a9478c8f031d433de479e4bff81c231220a1c74318ae050c20a8c1e82872ffc09e8c4d0546089c1118c531d42050a5ffc74318ae2ffc79ec40d18a92ffe09e8c4d00be06d401c8f7917fe1b8c1128edf03ae01ec0068c471de2072c6224ba18c3619423a1cc5b027a313402f81b50e8631140e881cb03a6314c6238c5f18920a8c03d80e117891d0e62d8477027a31340da8c4901c21d0c2718c5f03aa073c6298c4717620a8c18d909a8e87316c624847701c229cc60f907b1892316c0da80e1137604f462690670e862e82750cea11e8d2ffe09e8c4d00be06d476e807b188e072c0e68bfe9def2fa41384bff9f16314a5d0c31b18a51d0e0da81d1039a07546228bb11e7a317a0a1c1d1039a1d0c622413da00204f40a148918bbe08ea0a1cc450286427c8004143989231140a18c6103da428a0a1cc1f2106050c01b8ef71895050e0a190a101b206d4448806d001a2ffa448c05b028606d406c90a10fae3b7462382a7039a314a0a1c143188a07440e98c5318be22443668c60828740045d08142a14b1c5c3c583f8974342942e285d90bbe318462b841b18aa0c546248c5b090a0ed40708ba107ee314c3c381cd03aa38745d8813718bd4296063823f213f0c54624841d0836105462e8c5518ae316c8338e1f1f9d050e0638c1f02862f9c11f8c4b1e2e094c6228c510646427a0a1cc1f0b8a17642ef85dd18c2315c24290a5188a312406c8a8918aa40040608abb157208d478b833102862ea462550a58bbe307c85390a518be075484f50a7818e08e40f28c4b183e094c6288251189e0e9c84fd09f1891429662b84e3036a0c5409a8e1d0e9e316a851c0c720352246063813d1121427e84f90a1862a400284fcc1f01b2314c84e8c6117422f6c62b509d8bb230125d0c1b5054e12145d084e318be073c6238bb1213701ec36e4ba188d62e841fdc0110f4a0fea77bcc1f01b2031c0f2882d1dee2f9c62b85c50bb231842428a8918aa015c2e08f86a1330a0c16b5097883a307a84ac4910811424e0e881469e7f06e4624496381ba258a217c475076e10ba5edc5df18091f4662480e107e6106c62a87d10e9a3e2251ccbdb1e391d361da84770f423c4c3d283f68c23316c308833515762ae41968683083631541da908718923c1c62c83f70f0e38743a642318bb228e2009c1c500ba0c6c39d8f191e723cfc00982308e770034007873aa1230adc769c01718993a7e0748c1f006e316c06780bb15762ae405a847508ee11e423d8c5918ae317c63084f91ffa3b4c2f483151e2e31341148e9f00d9423e8398c50a11b01dc0754bc588f22f12845c1d50c3640b6816858a9f331424782c3a718a1350e3028270984b1e843ce8eed1a852fae20a8f0718ad2d762e286570c9d2bc603180e90199230e7e3854d151e0df4746460b80d62faa1cac07b0156000c623839507820d740ca818a8bc7033c05c8f47204e01bc1268c4b006231340f28d5e867b01ac1a3815d045e059c62d80cf067a102c62b887f0f161bb47a3902700de09346258031189a17045ae433d98b6033c62a8bc10ffa3de219cc1bb053e075a190c33305720cc419c8abb157207b430d832115e23c142f188c286430ae40f6861b0c962bc4782826b0c163e3a117c32b06420cac60f80a9016a050418a815318a2316c23b847508f6315c62c8c6108163ff462a85c50bd23de462686e3049a3b44117432b98b6053c0a0806508ee11d423d8c5718b231841e18ffd1f321a8c2f4807506790c860a0847315762ae40b3832b0642316c23b847b18ae31842eb8c249f3311e423d8c5f18c201dc4424f1784a6091c628832718992ea61df8ba89e0f038478b8c4f1e0e1e847c44f1781c20ee423a806301d2106c5e08f9918be3c5c0dd81b9036e314c6228c47110a125c63087a11e263f2c1fb84d90b922e941998c4c9e2f106c5e08f16a0f7107462e4f1781c211d424b8f170f453e6620d8bc101c211d424b87a11e2641ea783cf131f963e647838c5e9f33407423a83b91e260fdc2e28fcb09b23cfc84581bb0372) (q (ReplayFast.packedGroup 6 0x311400c80ed004604f40668af1019e307c62481b91de21b7470e80031f7902be8418c610bd208ea055c3150479029e05380ab056a3182055c0a701560aa462740ab814e032c08080ff005600a455d8ab9027231340578c57015610240a2823c815f03f46238139189a02bc03d821f183e016c242802901fe040419b8e8918b50cde55d8ab904aa3144193823d0bba405210fc0a70272313415b82bd0da504e609c824b183e005c0e1c41518ad04e6841805f210a02bc05380fd188e01ec00c8f710ea20acc62987c5189102be07e907e814f312419b8c61210603f462381b700f60064011813d014e033406780af189a017c382876506d2315c0e18c5901fe04e42e28ffd1c52317c4398c5a827302bc626805f01fa311c03d8019004604f405380cd019e087c38f836918ae070c62c85eb0272314c08080ff01da00ac55d8ab90c760c541d1835d02f614d4225861d0d0613f42ed840886d30cdc63085eb004604f405380cd019e02bc62680fd188e00642e484850dc1070e19b8c610902008c09e80a7019a033c09c8c53015e313402f80fd188e01ec07f801901da0da462b85d1028a38a41d18c5f06ba070c75c8ade8ba30da462b833718c2120421085eb004604f405380cd019e04e462980af189a03f46238101003203b401584090b8a185c8168c5e86d30cdc63080af189a172438e4337820203fc55d8ab90ba2186405385e10c9e04f407e813918a6174430d8c590bd6008c06680cf188e0064076833707460d747228c4f058a1d2c7668adf18be13ec1b445e195722aec07f81010ba2186c62c85c50bc21c7462b45d1814e04e4629810101fe2aec55c85d118691c762f58023027a029c06680cf015e313407e8c47003211f4370d07d156d185e02f807b038618ec10f83150e3e0e8c1ae8ade8bd704e462980af189a17ac62b84150bc917ae09e80a70272314c0578c4d0c2e318400b8c4f15e217aa30bc0af189a029c08080ff15762ae42e8864f0ca2195c30d8c4f18b631641258c1f1e0e3122053c64d014d17ae60f824d1e09179660f824d049631440e0c3a7189d029e07e8c4720fa11cc0578c4d00be03f4623807b0032087c78c87050e3e3c4c37080a718c20704244848b18ae317c62d85c90bca0ed462a841b13b2307a2f2c47307ed070607e8c4700f6006423980af189a017c10f871f0e0a1b840538c611e323c4c076802918b20704138835d15be17920e0cc5918c211cc03d801900be1c143708f191e2618140e085370bcb317c2478c570b920ee41fb41c188e610c41dc83b71e7a315a053c47301da00a42488493091a315c62f8c590a6e2b7c1dc80a6827302bc626805f01fa311c03d80ff003200a41c581c10bca193409c84730922124c246870518ae317c62c86e10a6e0ee42f584308273179408080ff15762ae42e885e501fa0e2c07f80290c2e316430d81388c2f00ac2f28aeb0e3a315c32680fd188e01ec00c81c1015e313402f80ff0202185c38286e10772194409e8abb15721814218853516a2186630c868296a313ec2c54aeb8bca193407e8c4700f600640e080af189a017c01580ff0202185c38286e1071600a455d8ab918be2bac62c853702721864302868308620ee462b84fd21292bae30d844b088a157c2a9461795762ae45758c5f090611fc62b8c59212a185c8364aeb8e3a1c868438c568e3b13e484a45e58bca19365ff8c5a8c231b3462f45eb8c0a04e22f2cc61015e313402f80fd2106311c0e0807b0032087c39781c103ba312209cc2711e0209aa057c139015d02ae2f285eb0d05029e218835d1a85006600c80ab18c1006600c829b005208e41508c4f054e314c3268c57003202d405880a7053603b401483150666311411d85c50e3a184460f471d95123bc462a8e1d10c61ba48138c4a8c9b2f6c00c40af805208e2055c019053600a480d40198536008c014813d189a0a9414e8c61189e0064055826b05961932055cc4d0546314c05583710056008c00e895500320a946308029027a2aec55c8619015e317c1b484b519fa13ec0834369a11612e42c540af989a0a94630861b18b218141518c5301560dc4623835d053a313c09e829b00322bc460f8c49016a03b429b8adf0e3a1c8478186e10862002456740ab989a0a74627813d053600641518c530046033401482cf1c710066626829d189e0a8c62982a518c2029c14d80ed005204f455d8ab900320e8c138831505e231241d3861915d60cdc8038c4480330a94630848d18b2124462b83b90926317c0118c5b053a313c1518c53016a02bc05580ed005600741ae895506e20da4623853715be1c7439086e10862215c3028c551f0a312c0f18019006e106c60f4617891a185c5a847c3983e11e45ff840d18aa3de484086e30dda1f0c3b285750f9214d42268506a0ef016c23c8bff21352f0601684091ffa31645e081ed18992f062398bc09f7f06f45e24bc1882a103460f8c55178200e45b0824703ce312a7cec3190636423a7c5c1c500ba2ffc371800d03ae0a8c84e8c4c9e2f071402e8bff1d663c5c3718f031d823b7c09a8ef109b2003400a8c1b18c23e4462b87a502e93c5e5ff806e9d67071402e8bff0006002400280371de2312c38b8eed17ee1e2c2e2817518ae17a46308c1b88f60a9c78c4bb184963efa5c2c25318951d3662b8b850b92) (ReplayFast.packedGroup 6 0x1663d28c4d027a016432b8c6118b60a942e48c5700d22ddc247848918be316403e821e80b3016415482d680b3171462d81e300b2315a10fc40d18aa050c60f908120ed016620680690286001c09e828316ee01641fe8403178238620f1c7a5189a316c5ff85c50286307c2e4874318c2317c0f1860320660a0c62c8c4b048e00dc03686e31d823f2c26d853318b9078e62d82730286307c2da81e304070a0c62541e3848e078c01b8bcf04061cd437541f183e208ea0e1c2a11e31050e0e1821f189e40740a18c4518b631245ff907b031311dc0dc84df0312004482b421f8482087c630424198b6312409e84150482315c7838c58843f106c62a8c5b1892105462b874d1e0e317c3258c588287316c10f8c49000e04f455d8ab9028606f40dd81b718be314c62384f909f6315c7838c5909163d9c2a6844303260dbc7714143843e050c627841b06560b1462f84f90c950cae6248beb18b10b160a18c4f027a09046308415083631543a68c48848312341578af0843f3124003813d028e0cac0a88c5d082a315c62d8f0718b2087c20d8c55076a090462f84db07ea3b0483a424198b6105462b8c491e0e316410f8143189e106c325421f989204f40de81b718be311c24588c30a9a160a0a1c1c30286106c62a414382a2312480e8bff029e31440a181dd189a1cc412487510589050e80e8c4918ba3c1c62c83b508ee2ffc0c48c450286312c12787d1213a31820c4c1b909be11aa0a1c00700c601240f2802f07922aec55c86492001041623b87da820307b444840ed84a6312c2ec8bf6815f0c541938323188a3c5c62940ab806e2b3c62440a98dd61d44125829d210a0b12053c5a50b85008e0dd81dc8033018c7a240178556005c62b823b0b8a176463090830c9a2a2200bc2ab1121004e0de8bde800f001c62b90871892004c0118c61015e193400b80a7188a006407689f48047040462f80130c9a005c0038c57014e311400c80ed027a008c6278c5b189206e45398c1f15e2122c62c807d1755008e0038c57020a3b4a009c017020a31340038c57014e311400c864d056a31842e4801318a60ab48488c4e802f19340538c451e7e0414626800718ae050c6298023055a0aec627801718c1008e26c8023014e31140828c4d01520c64628814318a6001c62b84df18ba017400c8f191e06062405581c10496087a055c105189a02ac62380a7188a017400c80290db6078c1b88b9b18962f2c1398e8b189d06261128f47212d02a626c80a88287029c62284d9020a313418d80a98152029c622801901da1b74011c10118be02ac6238023027a01f462c848b0a9a0d4406640a98202317c0558c47027a032c054807d18b204de2a6858a8153029c0548c44820b0ac40558c47020a00ac00e802300522aec55c82390476174c5894101800e315c07680a7188a050c09b87170f16040462681c709c6006432683fb1e71050e0808c4d062a00a47ff4101814e31140a1831b0202314a0a1c00718ae050c63085c9014e31140e384e3003203b4326873b1e7104060808c4f014e311418c8f048287040462780a7188a071c0038c5709c6006407682af0c9a2eac057c0ab188e00ac014807d015e3162080c0a7188a071c0038c5709c6006407690851892050c6308bab005201f462c810102f7186c7c74143800e005c62b41018156311c0038c57014e3114076835d06e2314c18d81370be22a62057c48d0c3609c40c4844a8157001c62b80a7188a006403d8101189e42140558c5f09062f82055c00718ae421c0558c530202313c1208023027a42141b480cd014e31140df807b02d2017400c80ed005600747058ecd015e0c541d1835d12aa05ec0838535028502be0808c4f210a02ba10fc15b183d02ae0808c4f015631340538c4506360cda080c10118c202ac62680a7188a06fc03d800718ae0064076813d055e19341b48af1183e316c284847718a2087c36e4369820231840538c45037e01ec0038c5700ba0064239848d09261c1462c8c5f0f160ee427183f4866f421405780070e410906842810118c202ac62680a7188a001c62b82bb18a60c6c84380ae820319340038c57015631340808017189d04060538c45015631347ce8100843f0c6c839413990fe3162080c0070202315a055c029027202ac8428f6f189d02ae0b48139043e00a405580ae843f001c62b80a7004600a409e8473090a120c6308c5f0572090406682f1020e12e40a1c4b506a104e632685d92142001c62b8c6102031214057c0a7188a01ec0df80a981da006436e4007814e311479f80a7188a001c0808c4d0632314418d8c530382105460f80af0152171400c9085049626bc7da41018bbe02a2057c0a918b611ec2eb8c608153316c0538c451e7e00ac0548409014e105460f8bff09b231140768143026502a60538c45003203b4239848f0912317c62c8c5b038e01f45ff8bab18b62ffc0538c4500ba11cc2478c5f038e00642448c5900fa075c37184dd18ba102c2098c551ef2307a003c007091e317c0538c4508e6071c62d8bff01da00642448c5900fa1b72003c1391c3a1ba420a8c1f000e31340548c4f210a3a82054c02902020aac0574007882a307c09c8e1d0dd21c5474c8019000e3a8462780a90201001e1258bb1000e08a209cc0a7188a3cfc0538c4501da3bc2080c2a9014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0098c450286307c00d80cf000e04f40f68059188e1f5c0188037189629fc1418fd2801b006c62d8017189a003c0098c450286307c00680b50162033c1538eb318c201b43718f8b1b9d01661b88bcd1736064c2b0906e802f0034003813d053a0a8c6278c53002e311c1b88bcd032615841d281b2802f004c622801718a20c64006801b053a313c0078143183e033c3eb8039006e31544318c4a802f00341518c53053a0702007c00d0286307c0078c4d053a0a8c126908f189d003e0068143183e003c629829f054e313c62d8c61200202bc0768c50801f050c60f80a90646003c5c28c50801b00348438c570026050c208815e801f006c05e81e504761a8c05c8143183e001c55d8ab906460cb46288ba904aa315400b8c4e801b006c05c8143183e001c55d8ab9001a003c626805901520c8c196833518a209541298c4f18960794055801718a902a600d80bd03da08e2034c2e71fa901660098c451e7e00340078c4d00b2004c622801b019e050c60f805b1dba001401b86dd18960c540eb40598036001c09e807d00f6316462381ed06e22f345cd81930a8e41ba007c00f0036033c02c8c4f1d2e003c00d80cf0286307c03680a9000601a2054c0131e7e3112034c00f0036033c0a18069183d01660068013188a006c0678143183e31240dc8f98801f00340a185e4801b004c622801b019e050c60f805b18a607140078c4f0152313418d899b001a312a007c0590286307c00782510496078c62581e51899003e00d80cf0286307c0098c4518a607140078f0f1899003e02c8143183e003c01b8c4b03af079400d80bd0471003e0098c4518a607140a18c1f00b6006c0678edd00b2314c0098c45003602f4001800f03ae312c0f381e303c21b8c7688203105a3132101c31b0451078e00d80bd0286307c12582391899078600d80cf028601b460f41d780b2004c6228c530286307c12880a9189a0c6c40740a9a00201666298059189a316c0a1801b015203aa055c1e5175102a60a18c1f0026311418a8f1680b30c540098c4518a6071400d80cf0286307c02d8f0f1336092c6258c4f001b00340eb86dd0dc60014037400d8036004c62280cf0286307c0068ef110c6387462a86e91ef1004e05481410152004c6268c050d420782009c01b189202a402c8c5709f2317c0de8c5b08f213bc0a18c1f0b2a02ac067805b0026101448389b910de08840eb40138036312462d80a900b2315c27784f90b2a317c05584d9019e050c60f805b0f8631640098223044e239a02cc0ab1d82016462d80a909b211dc4848fcb07f2318462c85c5206507860558ec10036016405484d9017a2aec55c8c050ec617146258ee70e3213d40f08c571d3e0fe2055c0a90036050c60f805903c6313460286a10dc6033c05c800715762ae40558f79189631543b181e506622ea20f1c6e3003601640678143183e078c1238c4b1ef2080a0f1c01b019e050c7a38c1e815301640548c57000e04f40a3822f062a006c0678143183e078c6298333064a3134628824d1e8e1b8c768822d003602fc05e822a83c7006c0548c57000e04f40a3822f062a02fc05e81e3189a087c115c5c916ba318210fc01b019e050c60f82a31336312c544820390c631520f1c01b189206ec0548c570286307c62d8007027a051c1178315019e016c1938c0518a21714544833d18aa31642f183210dc63c0c630876f072a306a054c4110151016602c8c4e8153050c60f8007027a182c0a340598286006c15e80ea8037050c60f801b00b23134125908501523d1a0b6c039179d04062a2818c80d3016c7be40598562316c00d8143183e04f455d8ab90202315c23b8c030b8a17642ee85d318c20a8402c806904a209546258c510f1a29fc41683270c7e314c18f8c450c0a1b3434181c518be05b462c848b0a92121a034d0850286307c5e78031001200e401b817518aa312c3c485c103ca1d4415f821680b311dc84282408037313c00d805917b6313202cc143183e01641268c5118b62ffc627801b00d2016c09e8b77091e122424883a718be31646308c4918a601f415281bb1789016602c8c4b18b6313c00d80690286307c09e8b7710c6122462a8c59027300e41a1405998b6313c00d806900b204f409c86e31da23bfc630849116ed04e60a18c1f17fe262a00dc13918ae016409e8c5b003631645bb8f65189a01946228143183e21fc3c586ed17fe3cfc0b682a318a60e9c628824d1e8d006e62d801b027204f47b28c4d18ae078c5cf8c6083c7050c60f82a50456091c62580258552426200dc139027a3d946268c5b18ae01640a18c1f0cae3184152822b048e09346258c5105a239141d380250036019462982170426311418d85ef069620d209ccc5703c601640a18c1f043e31346248c5b04063184249813918be1e1c39789628407050c60f82a50456091c101422b8286307c5ff822a8273050c60f848d0272316a10fcc050bb231840f182d108e6050c60f8c5b17fe0a1c62f821f18a640041998c451f2e312210fc143183e0a1c30841e380b211cc0658143183e02dc16b8c6118b62ffc10f86df153a3bf462681e3189600dc5e7824194321bb210fc143183e316c10f8c4d03c6312c1298c51015e400210fc143183e0a941268c51074e312462981bb02da3164245861083c72fdc3b185ef1ff5) (ReplayFast.packedGroup 6 0x215642a8d68920f08dc09788ac8f87137c3e148c380c2121478a433f8d460cfa400c60709a50cfe172834d067d1f3e6418fa51ede3f7211bc1e5046e3e947b7900b046e1f3c1a78fa48f9f22b40f2823707bf320c7b78800846f261c48381e5009217cc10c85dd046e10ac2ec85d30bf217dc20e8415083641a41ef8a708a8f230c2a343df869a0b9419f852500ee278c70281d50d060a44141838504e6381429285c500c6151c06683b3118611cc2dd8a3d07be262c6868d251a26347c68d8d0918da018401f87ce9317262c06b80e118c9262e37884970f421e8c789872f07ee224468b8c69152234724bfc6ad12fd261e02481e50be60864739876308560e141aa83a8930b37bc7f6497f8d06242625c890892c70ac42598d8c921312dc017490783ca01242f9821919d205247c388e78ec621fa461c3c9174d0f7e63383df18d61154690481190223bc2448cd671a8e1474657487f86aa0eba431c47708f611d46ef4855831236fa41ac485214a04d2419c3810759205e249858a9023137c852480f9ce620060aa83ae8fdf1d8c73983ae8fbf3dbc3edcc83075d1f5e1c083b087f707fc68183fa86a70d4c34f8e7e88c7118c55147d18312352a3e2c7c51a1e06dc68547c5837e06e469c448d891a3eda3e1c6a70f4b2a844e2478d89ba068a2d9c1cd06de150a2d8c5b10b66181a3c4c6890fbd1dbe0318047136d044e08981a88ea711ec65547518ab615e42aa474d83a20eaa3a5c1a90366158471547499c3e068a3a1c6bd0b2d1cee2368f6908cd1cd6360831687f307fc1fc40af8a5602ba398c52b169d1c7e290814102c21c7c01484b501f20ac458f472180560084096471f828205847f8804702591c761dd86548e2b05bc2528e4f20191bfe2548b548def19fc0f846eb9a5e0c0a373c6750cda19ec3408ef68dc303fc849418b8316155a2dbc59d0b6d181e08b8125005d14760db86068993132428e42b18d420ac236fc1b71dc90cf601c833c831303840c446db81c23e22369c47b0ea51b363108fe48c771abc31d46b588fa308a217c44f085d149e2b185268bc314ac2f042a38aca0a8a353c4771071050e319814283630a2c0d8466381a2403a32ac5192071194e29790468c9f136c7e8464d832e3f22033c0671f99192e28a8b1a8c93188481741cb83963a3231fc0631ee518ee35a89ea8c330e0479146178c42398a308c565062d183e2b28e0c83af15340eb460b80a63972303c0d31e55068e0df90248203073c07b81a3020117c62a68e168bdf0ad430d8ac68bd719cc7d044658aca18bc23245e9856e08fa1e3c62d078d147609486330a3917960d582808bc70e0c81b45e1824a0fa426945278a4e13422edc69b168d17462e889848baf166c70045c987a2172457f45d58d122d5a2e8c601130d172666a87ac8b7715942cb41c1870207022d6c5b91c5e0d022c4ca830c722a122a3c34d1fde048c73045458c3e142615a864e89fb15a426744f5955e34da1a0c2dd060507c619f8341056e07c2277c37f06ae0c3433a86a889cf3bcc0ae44d785ca29e2264c6250a3912661cb82ed1601029e31180a6843f0504736821f149a3a8a244ce931fc1109e23b8498857700fc1ea8749010902e61a98522816f109c24984c9017219b405b81d5084e408c1c18493166e3d440c18abd1d9e0e9c7ab80ad141102e605b8885057607542139023070606cc07b8f4b092602e41d1818306de162c7c984d71d621a84244868309ce165a05cc427092602e4264c317015102e62139023070606cc7a58e41084e408c1c181b301ee0e5c715857708ae29c205bc2bb03aa109c811838303663d2c24980b701723d442c481830746132443b86530dfd132603383598cda0d3c50440b9884e0e0c0d980b91002195c30340b985760754213902300ce019424985d5017219b4264858b03063eec1d140b9884e408c1c181b31e9602dc2778876816f02e41c184270ae21fbc1ac8f610c4e02dc35383b089df194c45044d7892620041168c348993147c82444898b5a27bc023865501d5121e23b8a7288df06e40ed44278ac2159c7c943fb8b361a5433143f985ba2152018c62f014e11bc0f3804f051600c20c5c18b0322073c2a843df98ce34621d2c10b09910e561aa8cb886d30a0c0248bcb1cde0d0e1aa8e36867b2cec7998ace866f400c74e87ea866711fc5dc4331979e11dc419432b835e01340d643278dce3f2a192c0fb1d5d0c862bd8594863f0e141aa8ce2863703dc0c642c59ae6114c64a42bf809a026a0c9c6bd0d82064c59883108563148421342a58c4a30ba151c6650cde34ca110c1ff04420c12143c029003a085a117c62b1bed08b63558b488457191440b422986fe2c92113c37f1fc2014c7884223871206b2110ce2f0b75080e0a0851f03da08d47f082030966101c2824203869a080c10fc0530092058a101c02f022a3e1a0f6c2e5069a28220f1c3770755078636083aa83af073c6f941c38d0e2042061c60f0b3e030a0e0c2d10751064e1ef83ef099a28d208cc38505d6046459341438d5a157c076413d84ee1bdc17e40ed8d163cba057c3e109ad02ae31885c2815307542c44031813202f4719826a8037037c0e1401787060eb2009c0e112fd003e1bf8f10801b01446af4007800e0c5400b90011899001e0a1801b01d600346298017189a)) (q (ReplayFast.packedGroup 6 0x63418d828700d1241e073809e804f009c483492b804e30f2484c02712112006013880091cf009c4b145b1804e16c2305c0270c15181e0138606843f009c10f4203804e080a192c027064916be01385ae8327009c0c9422b804e08aa006c027001922460138fd6910b009c825487b804e3f02169c02705a521de0138f5690c7009c7f744d7804e135a430c02710f521560138a6090a3009c51a4819804e293240ac02712a920460138956901f009c74847ef804e2ed2165c02705951f7e01388848fb7009c72247cb804e1f2a3e8c0271c05033601380cc805f009c01747cf804e37ba1d0c68b07411f162b3837d1e3e08b42bf47c38c6603b23dfc68b070e08b23d2c9b10aa91c3e1c18e7c816b382405a87d486c30e2c1b044bb805212ea382c16f0102067a37ec0a11d0e013c05346e78d061b7601386fc8d37157c37d432386464002307c371031d174e1da83d48a9318942b28b108a8f0e0c1d8446b88d60c420b5c243153503161168128818333e4616824719d9019615e806381020a02013c02706b60194031853302c9009e013852f10c1009e43080c110a2401443b860f004d030606280c109b221dc26a858b02d6205401344d58ab6165a24ac55b045912162ae8b28890311dc1fa44738a6a110a235c68109a9009e2fe802687ef06f40ed4249849230ca1efc69b0d510e861bc822e867f1a0c1b99020865b3d0c3e640198a560062162c37f18250066093835500322064340835506fe0b14196433585661b9a196c5e11fde0f6c4c242c585d22062149c51f0b290a461488d2683370a4c0cd819919cd0a4e003819719290a46643819d032e31ca146c39f075508de0a0816083931ae42c740b58e8e09e2058c62b0cb5021e3948f1c80cf0d442ca40258092019c14d8be70be610ac14580630092079483487cf02aa1054033829b17ce20b42ee85d30bb217cc10c8115023e0c1c11b812f067e072424080770bee0a342158273062a171405a80b10836021c01282931bca376c66687a505210a4e14980f30e3620443878dd319823c9c4e242939aae354c3e18c84804b02d405882a105260b14012830b89be20d2012c0251a8d0b16079871b10223bb439682c485270a4c38d87171dda1e2c3968291058b009444841c99d4a07248204293804a352a148c10520223752146c3150b8a02d4058906903ca259c82081c905220a840128dbd1b820a346a442919ab637ac6f1828d81e62042043c06705362f9c41681e5009217cc10c87cf0616018c4b3854680cf1f3c0f28049010e320c2f9842b0bb2174c739832d066a019c2b8841500ee41a40318967051a0b1414984950f7d021e033857113c6021c2fc81b58bee29c2043c7cf02aa07947b783ae80cf1f3c0aa81e500ce1f7a008d057002211aa033c7cf02aa012483481e500c617742f985d30432047c18389670d06019c0e4900080cf019c2268087009241a420d82370f9e120420a85c50bba174c0f285f30432047c1838a3d036a11ec097829103720e84070815507be0c543f743df80ba0f7c23987050dba1e2c00a83f71aaa114463e447380f201f463f43df80f624aa1d0c7cf03ca01242f98219060e174c2ee906912ce0b12148c0630522296c4b182c512fe38142c08b5a858b1a0c1e4876e852311442278c8e836b11340da8b591ada35dc34183a1058906d60dc81b5197e40246648cc715ae137c473868301e60a4464041b5837201e406983df1bae374424281b487bf01e42268453118637845fd8ddd0d060e862a4848b15a9021e033844d082a12043e782370836012483481e507be17742f985d30bb2086408f8307147a021c60a8ded1bd6378c6bc8dd919961a0c26f81b9076a034c229846b1bce11cc2a48ad4810f021c1d081891bb6115466643a19ba6115466040879ade115464c4067882a1f3c0aa8481046e106c0f2804900c6019c04387c507421f6c0f285f30bb2086460a8deb1bc635e46e18dd90616151c26f81b901be0ed46f3847d08d51f1640787ce8743019c04384150f9e055424082370092018c6028315025e41a40f285c50bba17cc2e985d90432047c183830b067e3a0c34185470392218c3e287d101c60e846f48ddf031235d23e8c8551b890e8603e805d0e0a1b743c580f32022355a149c61f12a1021e03b8237025e106c02481e500c62fdc3b182ab0bf217cc2fb85d905ae08641498295067e3a3c2a38469142d019e1ef808700cd07266fa897f0635021e23d87cf03ca01242f982190616047c08a842b04e6174c2fb85dd0b8a105403b8481046e04bc02e841b20d2018c4b38025200206c43b78315067e151c1d98bcd03920fdc043807b037e03cc3a986dd01ae32ba043c7d11aaa354463e80e3010d07263c38f131c3a1e8438d86d30fa1019e3e781e500920f7c2f982190616047c08a842b04e6174c2fb85dd0b8a18dc20a8077090208dc097841b20d2018c4b3802520020a340d8876f062a0cfc2a3861f07662f344a883a100ce11cc0e483f70f0e387438d8d5920ce34d20e4c1c91ba1239e852813287bf1f3c0f283de8fa3351c3e88d2a8903055c3e741c980ba36f465f8ddd1ae20a8424081b903911f3e0f288e70f9d261e2ff8a70810f00fc23a8451092e269c04349079bde1352461c3b51185239e02481e50be63e1c48381e5009217cc10c8a7f11cd) (ReplayFast.packedGroup 6 0x2a7411546458a9e191413088b717c238fa647c7751d753226392819e990f2dac71682c4931b0b744c6427184e23c92642c3d1098d32060fe827e98ff14d42834c7d8402020464f4c47947a2a8c20f4bff988e2faa14acb430529173e2cd85ce895712ac5ff4b5986922d62639c24b18e531ee2b381ac867f3d6c19f4c7581c23efa095c6ad025531ce23b8fa281871a3c0614a958c4e2a5443b4c6d8c6e3f62634c68918d1315e05e8c5698d7386c3014c698d56189c5e64c67869e078a289c34f19391216743903f013e121428941f18d1212a435281410caa17840f883ff103131967178dca941333bc81f8c9c8def19542ef8a0886531a1c254851902820f9c37b8328900312a428c88008def19f433b86f686773294602833a98c3106c2e14b5d96ba0b5a38fc34f0e3d247e7258ece89cf15ac48f41b38ad60e0c1a78121035a06cc0e584e68677360419d45138ac6164c2cb851306a1317e8028a7098bb0e0c7674c5b869e3fc2428c38910a1316631186ab0d0e2a6262bc0bb1c0d2c9e20d841702ce2c9c82e496d821625b47f94c55810217962f2875898a718c414c47a588760a942af82610a8a124c06487a498a310ec15290890e7509c615f80bd04e1313e1738394989b27dc040893098970d541bf8c498762311e1628c459652278a373c6ab0dcd29ee5218a5514f634b45074c3d93ae10a44f04c3382de31ca4b1c88d11ea020446f4951822a048c017469792c63822175c2e706f21e446098950852b0e1c560811f06aa08a417583b107561d2c02782948b9f1a5c11285cf191930be5b68c8c985b2cc4831831098570d5463c423d847a3e9481d4b5b87c6029a013cb5b004d30a651483d114150f2e1e584c6984b007c04c4a198a5e1352503ca19088a281c06488710aa52fee5fd8a169807300c0174c23926227dc04088b8983f31ec66b8006978716f45e1859b15012f3e01b8bce9807242460145cd8b3617324f5c4930a891b7636e89ea982b18ac1f08fe69827031c1354a5187a2369c733417f94a205fa2e5c59b0b962db42dc4c0388820f32592c3ff16490ff61e183fd0a89046e3e7811a8df71aac37d4a5b8d5a296a531c62114c6187a5ffc02b0aba11040c545019f1a14025fdc3d114650f161e2850497ef144c5c041ed885607b25f5c35507612f860ea83a297bf15f42bd87da97b72f6c61045af8d5616ac1f7ccc50b5e00ba121cc29048630aa0c9c19307dd0ca626786bd0b850ade15b832895a311240528ec71cee2b425edc291048e2c6a5e6c5631c412f1638c8ce507592f0681a859697730a7406d824b1f65018e0d58062976b1d8c73983a892930d545d5474d8506252212ac1650e9a05fa126c25504a609346bd4bb1868e2eae1bf83b0975303640ee4ba7948615cc52a4b9f83fa02d2584c0cb1e612a3e1d883ab17120ab454748518d5a2142013cb0907da15a43178e5908e2013c0138e9b013202fc2258e34972f18e44e34b8583ee09fa5bbc65d098d13f628c84a909f922262cf86391c01214631886871e111afe3568f0888d71b0435f8f9487df396423583ef10a11196317852f0be60f8c2328e111ffa3c6c20f43eb84ba181a186c20d070a222418683dd07d621525aec9e309aa0d425adc3ed090902ae40780aa96b307fc6fd4b5790aa0c325a8cfa91fea196a12cc24b04b124e6070893894ff1a2c53f49858c56261234dc6ad0d35246e1c0891a884f0384213448781b2121a2a4c6ab0a91183e0e6860e852715f4149463b8d6618ea19ac36d06691b8619786e084071a8410140c38c72030a02cc1cd00b12d3e02e8c249693124c845475385421d4a19cc0df0671004e0de8012968f18b42ea4b3180aa0fc208dc86b07d20f6c08d87cf1e5112c628d84b0965307545c44295852a2e5a27fc165164e424a258c4b10aee13fa593c16701ea05924c6c2db1319031635780c49023145458c4259853a213a0c3c18704b215543408e5484b3061c2ab418586f600ac00e881104b206140664b25827e39547d54b1f85aa423258dccd118ea32246944b13894a35aa4b3c70b05ce259a2d9c5b3039a21c41874b01827e0ac2575c1d503a2140256fc053005d2b76091885495af19742de4ad58a562d2a51aca3516592aee303882a8a5314a42dd4ab9818e2b1a55bc2dd0dd52a861c481c2953b0244236483390ee20ca54cc5671c752a460638a8f81760b5a53fc38711412266290889894f3096c11d41638096058a539c1150fa129862cf8d8e8f8b1abc3e243a18d5e0e8252dc55b0d8529360168021042d247e1c1891e946b12ac2ae8a19831603dc2ab49f581762b724f7c6890d061acc26849eb8d121ab425586828257154435c8682823704ac08d49d981ee06424eac2ed072e360c65249b990ee0eb249dc93b1ed9046e08d802e83c70e5c0f149b7873e0332375c4a302161bac26247cb880a19521a6c38505ca3e041a687cb061916be25985ae93630d1c68a49af997a1fea37fc5130dfd269e2a3899317120754753499b8ace2a3c78f822f1de627542c9498b8712025c2b681ae8f8715943e1498585aa196a4bfc6891f5903161e386890ad603124b3c9510f8103161be80c4927705bc49d49638f9a1de4304495792ae258c228844f1965258e6e384551969255e65b8dcd08a637224aac1cd0359211e2b5884692a3))) (q (q (ReplayFast.packedGroup 6 0x4244ea802714ed0706541834f0c56319c0e08e3d141917961a58fe103ce1d3477d83ae833f067c04088b71285148e46a85230b5b18445094523922607f41bf844d010240145f582bd050238c42d6409d8bfa2a0a03fc2dd15960d7c0b4838b002e264c2b38383035a04240d7807f068e0af404e82d11226250c0fd85e4813b005c4c98567070606b408481af01ce01fc1958347057a148c4a1809d0bd629dc10085e58bca0c122f5c8d3041d148e2b38383035e025c30186871542214443480a5146e3a9a1abc3570a45170e06c8eb48b7f1a1c2e186b10d050ae62ec82b917cd16de78186628b53229c08589a288d3136c23444e7869225aa234c64f0f0e1ce428743e58a9a3faa083c67d0cfe041a05bc7ff016d0efe29a858084a7094c4924293852640aa175c7e304f10a4e13c90290fc6249213cc90f205224fa137c1d50fdd09160fd904c819703d41df860a812b0914501405380a6079c04a80cb04de17f417540cb8d16079c310822d06f209a45e588ec812b1af42fe85f71ef6015c024852f083e014c0658a4d012a33fc13c908d0cb608ac149909484f3032c5e581a986aa2daa065c1e705d609ba04ac1f70c5617f47bd83e5009e38442348c1508e210842f7855f0c02196c10a82bd17961d3430e8a53130a32547cd893d02d209e4514885f0e7d014e029862b012a17f47bd40538bfa085434583870a7e139c31086bf0a7e139c2fe82151ef600840f3805304d2032c2218a630cfe2b02029c5fd1ef6013c02981a90bfa085429f84e7070e18042fb81e703ee2e6c2d4856b075a0af453385ad0faa1d1c13c893c8b5b2dec7c185be8b53188410a868b1d61139e094826e897717f44e744a789462d92244c55f0c4a1e94628448383fa23aa1b4c2011151083e343820e8427079c141836912a2084a232c475089e1f2221fcedf1d82138c2418e151e810ff601c806f209e03646b241eb897607aa1c2c68b077e30b219dc4a314a10ca61e885b6858f304c0c68790849b1f3c269420f8c5e37da0fac493058d0456108811505a608240fa83fd18060cec1348bcb073a21fa0fac385041a2662090c121068e3f841bf83b1058a0e5c5e541e3840e083c4354121868e078c12683290a5e1654247812107020ec416786110a7e311c1d58c67071634548028e7b164e081c21f81f71312236c4f981f514650486126834703c6345473d812114f90ff62f98ffd0bfa0ff484a86708337066c69a819b1926336221fc631014e3c92126c1e3068e34544c3824c87b322b40ae432987020eac1d8839f10ed081e31885a9040e170a107c67d041e1f3a126c24d068e34540f1424f8caa0ffc303421f8d4a32ca0f1c24f0a7e078c2f981e3068e0ca4352821f0e3d0ca60f185fd049e0d1c194852f02c60f6421f82d7073a1cd41d5443f8a5e247a1ecc52f017a2d748464329849e11940f141b38a3e18340d941e3849e085409083471cf625f449f890f03f614fc308852f03c6233c0b18a0f13d2020418b89e30ab637c46198a5482c73c6c0b1424f849e17f41ec418b8abe10ec0c5421f8652146410f4435926224cc4498ab71251093e1278a7087b3093c0908a66849b0484532420384063a4a090c12106fe2fac6338bcb1fc108de1ec846883e3089c2f5848882c740fc0b34121824214fc1268163113e048429788e50b6a0d1c633861112a607c480285971a2a278c46e855b042a24946f88b2712e207f40b78d3c83e309344c481638242319c126834702c60e0468a900507620eac4f9891914660b3c1c5839f03fe07c40fa853f11b507d608583410eaa3cd47b5816f126e297a0b1c121049a0d1c29f81630367401438f416382c6319c18b89e30d7a1b042ad83b107560d44166839f0fbe033424581f482c71f8c63389f31232251c46d90051466042c1a087590efe32b43088bfa824309344bc8b3d049a0d1c0b18c5d1956345463382cd05aa1f6c09087e3057a24f4514890d016a29bc310822b03ea108421f843514a625d46148a0b195a2f8c3e687d30a1639340848539046e226a090cc5d05aa319c68a83830ad6048427381b3035a18ac2578bf5105d058e59e824d068e345463388cb0fc6279c0b18a29021616b42cd879a82c7058c4f387e314821a44295879b05ba166c5b285ad094e04245968a52986323640858a3093ab28bc08588d4895f37d4257433b872e0cec35189d4967b0934538469f821623e2129c9310216224a127c5331cbd093634f8b3c849302440754245848a09341248c30848b093c1228253187132ce1788ef8995f10f41ed8dfe99570e0c1464b399d52321249bc55b0af2164a490c59b126d239e2b484668bc73f841138f7a8367319c2f18921036517ae0a082b111ce08d42f546f79a7e17420f8c381019a21dc7f441638282146432a81f10dee101c17788191002181c0b141f183e21acc59c4c378456153a5c9c41b02cd194606380c90ca102562b68095186d27ae4f5861e823b047401749d393a60a5231dc0970c661f0c31d8e1095b710442f649d38706047c1aa831315b62e4c4e944019d560eaa1fec40107f932665f0860a900b19bc4024adb823a2b6a482c6250b0e3d444824c9587361894430822b12092f860168eda854b0e041524add8c2229c254ec39515ba08a2152c6330abe10ec34d866b0cd2154455582a5039e) (ReplayFast.packedGroup 6 0x366c0b68ca7090a12246cc8d9f08aa0a92244c41909090a966b08d9f08ee033c24b879f1e4e0a92242c0130822366c0b68d61085f329c61d8d9f08ee033c2db872d0f4205ec6cc84970a3a113422883339a8209067748d9c833f033c05d8825010a1ad41fc417b88ee115424b417589b213b42438d1082db104404484171b3102260728c3b1b36033c01c806f0dda1d946cf84770911004e6d1819f1b3605b46538d6100f201846cf8479019e06f404480131e321e742db84971876115406ac41b1b3102260ba8d9f08f2090461d80e91b260a7c6cb84950f421e7c7898b731e4e02246ce83b908a23f2c199842d09c6350429a8d1106e2072a044cd9f019e02f430d842f01aa35f40f38ac702f609cc1b884d7011110be2268455091a0ef46cc41759b4a05d46c980e9187635846cf88730b6e1e820bac07900c2367c1508c751ac105b60cf8d9b00c2368c6cf80e71b2635840b68d9d00fa05d46d282a118e905d66ce83b901ce364c0728c3b1b3e368c31b842f02ea3662217c479007211942278b610f421e7c128877b16e60f5c34b842e82eb01446b080e701ca367c0ba844505163dfa222cc3b012a2f3c6be4175837a033c386416d82da1bb43b2817482db367c23c80cf02da12720bacd9f08f212220b6cd6101ca30ec6cf80cf0f423c4c25780e71b26039461d8d9f017e0a846d2861b02da11141d98f4f02e905b60738d93054236940728c3b02da367a0cfcd9f1b4611e4242819f1b3a0f0c2918ca701ca039c61d8d93054212546d287a1091a3c0c0b6c09108ba17bc6cc809502d9148e6d18d9f08f2148c37c87650929148e6d18485033e36741e18241187603a46c98d6105423694246861b089a389c06a88250abe35f467d903103ce2b7a120cd9f08f2033c120866289af06646a0419f9b3e11e426b87a10f3e3c0c3bd8b731e4e148c6c980e701d2067c65345239b3e0a7c1508d970a46329c26188570ff214d429b81950c1e3502291c0e51876367c2068d990072113c0b683b7085e0f5c128869689af367c0678497089e130e2068d98890b367c6d18479090a329c0728495187635846cf80cf095f016c3d0879d1e06004c001806e892b367c244c0cf093912166b080791b3e368c23c8489090a004a244cd9f019e1b8c3ce849708aa3664207900f1875121602d807718750fe667d83c7852a36721b0c19d117e2cfa0a8c1511a210a96412815719f50a560ca81991a8203dc7ae4245907635020cfc6631875060639480db03b904568218f62813b24240c0802e80a7328c4c440318d6618c401885c1051611c2018c67b0cee19bc33c83e30b7d009e0188a830a9e29ac01389ed022a0dc4541819f0c862a0424980310c5a0b4412b863700a602744c186af070217542ca8751145e27542858a590fee1eb43c78fd91bf229dc1078a12833f00c401389ed022a098461a4115806222dc541409d806202743168a82813b009c4f686af0d16027454c8a6a813b00c404e8a7715060b4432d8637022a07dc01389ed0062098434b8a80822b2a0c01882d1004e27b432d838100d2098414c8eef009a026c1d08a6a804f2a0c2fe802680a714fc5354027950629ac018811500a61aac1e382d10c4e29dc0138a7f0c8a151c4c189131f060d1c1fc41158062014c013819f145e29ac5418645022a34541aa8982833f00c40298c6914d5045601389c9142629dc25e82e1022a067a029ca8300a628bc5408a77048a1d9c0138d3113910916018862d0b3a009c4e482e10f5e09144c186930f72129452c8c4311c6284a122c757004e27245ac891280a74014535403194d600c401389c900a6260c16d809d14ee2034802819f0b5907060b78f52833f113451789d51f060c0c3e9875b015b16f43cb8b7680a7009c625837f05ce0d5471b8cb900a61f0455c80f7206a0c5a029c37f0d162a0c24a8052806300c44c18a6b00ff184414a403194d61844535860d00fe02b4523819f145e29dc50980271392250c2858aff0f621d7401840ad85f201fc53b880d128629ac05682450eb21dfc5e18a13128601fc53b82f9101a136453580ad033e28bc12281c10ace0e0c1168a82848b009c01889c883831d643ad877f0f2e16f432e8c850126130a0cfc84714d502b61e786ff1f0501fe4a180ad14d6159c1c1876700fe27b4357892f150502b601389c90eae00c62fa8912804f319c4f680270a4a260c1a7838302420ec415e8a8305a2250c1228912804f2a0c63389ed11aa009c509803113060b740cf81c10eaa3cd43ad8725015a05bc52c8a1914d5067e63388d50062260c013819f024204244ea834f14d6121479484af191507060cf894318ce27b4018898305ba04844638912833f0e0454182d11d9d02b61b0819e80632a0c018834b1a2900c64a18a8314d6148c0e04027804e00c42a48a6a8063319c4f688d5015a29640b78983006229dc0908115198502b60568381004e0a9424486690d3502b663389ed13060b740188a77004e2354090880d1ec61d5479a80ad19860d7c0b4816f071629647fb86730d023eba08ac1ff122500c60138c6713da048408a898307c62354053803103ee29640b78cc2822b169431286ab001e0d2c7f084d707c604520e0c5fd14ed009e5408c6713da04842f28983150607041c5821d0ff61d9c3b4854f0eae1e3c31b8f6d0c12)) (q (ReplayFast.packedGroup 6 0x1ccc24b810308dd01ae6b083cf01fe01ac68881d30292107c24788d680d701ac6cf80e11e3901ae6cf806b187603fc6d0872d1e263f3c0b6c4151b3501ae09780ff00d6059207fc0ff0822366a081c195016d03fe20b814d1a2235846cf81571876121c2718da308ee038429080031b3200e482783b515121b8c37286ed1e063b7c3b2817b194e03fc6a081a10202075c740863d057d03fe24384e109ca06e402d80e100f603cc38d86d505c616843fa8a4f0ec2306c18e40f98e921a9a065c0e1087e1ca423740b78006113422a8089857e329a041c4551b3d01660a48c3a809706f45d4403d81ae00f2023c4550575004e22884968007090465380e51876039c0018da31ac206f406780130516025468240138482329c0728c3b00b6039c6c980031b4635840de8d9f08f2004c33f86750d02033c05e8b8b03e609a419f836d1a82365c03d9016807b1bc4042401b8e5e2ea2006c4550de21fe2004c7fd0e65000e00980031ac201640068d99001230ec01c83c100060d4400d8ca71ac2011c6a0819719f6013400980f9001a3664004808918760ff43718775007a367c29a88571b3a0f0c42a8ad520c1011e0068d99001230ec1fe86e30eea00f40098d9f0176040c0c6883b008d006e0068d99001230ec1fe86e30eea00f46b080131b3e02ec0cc801b1a823674081818d0a6a215a01ec00d1b32367c0ca803d01d203946c98ca708aa1fe437c87650da6369405b83ae807b06540068d990026000c6b08059187600e41e0400d801a30ec0728ca70026358405d803d032a06646a083730a8500f60068c3b01ca329c00980031ac201646cf90030e661d94025803d07760ef46cd8d9d08a2109a025cd9f1ac2004c001805920061cac793800d1876039465380e91b26033c0418085009611441de8d9c80b306ec0dc8d970dc2344201ec0e5194e004c33a868117162e3401e803b1afa33ec07c863e801b01ac07f800d02c9006e0ce82a4801b358403580130816366c21781f3003601f403d8d9d1a82040c006401b802601ac6b0840b1b3610bc0738d9300b603fc68881b91b3e11dc02880cb1e0607cc0018681017605b46cb801b1b4a0cd41b68b4902063b2c02c40cb80d6004c6cf80cf00de111401a81e90b82032a0b6c06b1ac2102c6cd842f01ce364c6cf847701fe34440dc805b030103fe035805b1ac2000c0098d9f019e02ec37080ff028e365c177816d19f6059c01a840b00de366c3718477085e039c0068d931b3a01f419c416d8026000c05d80ff028e0b9417782ed0dc2365c6b08d9f029a3b5c6ce807d08ea05b40ca905d146a0d420b6c1bb1b3e400c242872d1b2616dc0738ca68097004c05e827304ea35f40f48057102a09a2023c5350095000e6cf84d9000636640238c3b209e1b8c7608edf0d4e366c27c816d1a21012e42b8d9c808f000c6cc84d90026367c06780bb01d203940258d93194e35846cd807908aa13a427c8da11a2201740dc83610ea633ec6d2804702ea1bcc37a8eed0f4e1cbc0d1850d08de350425e819513be32820bac0130cea367c5c587f9138a06540cc82731a82086c7bb404b800636640728ca7007e367c22a84d90d4e1e0c5b98f27033d000e6cf800308ee008e2068d9a8007367c0018da1083230ec0118d608007000c0ba850b002619d4340804b02f214141dd8815103239d20bccd6101ca329c02584d90026367c19784f91b36052467d819d0076204c6ce83bd102a39d20bac00309b2004c6cf8c3b1ac205d4688832f09f2366c3a7872f02f206dc6a0836f1ce905e606781dc82eb358406781b9137605b66b081b909b2033c3dd80051f61000e0018d60819708641838cfa8007365c0018c3b01d20eba001c1bb0006329c06780b380663ec2001c0cf01ca039c61d8d931ac206ec7d880030909008e27481751b35004e6cf80130482329c0598d990046032c5c58b8d08f611dc23a8da51b36367427884f708ba3b12065c1791876367c82d802309b202cc6cc8d6102f230ec0098d9f17162e3401a803719f635f41f28d9b090e344427d84f30195008e6cf83e51b3611dc1208ca702da05e461d8d6101ce364c0098023159e000c24283f91b2d121602d81bb03030ce40c0402382da358400980cf0dd21cbc1fc80231b2d0fe605f835109aa02a21f2c4c3016705e461d8d6107fa1ba4376872f0eca12540598ba8878f11d46ce42419ac205e461d80330026367c56786e50dd21bb4793872f0eca14746a083e51b320f1c226845104810f1e6cf80cf01762094042849719f611d41e343e582f230ec0198acf0dda1d943728f271b3e004c05d84550ff2119441283f8854b0a5467d4179802600266cf80cf017603946538d610012366422a8179032a06740cc8cfb1a820a5418d8d9d0a6a11d4647885682f303946538d9f0012366422a8d61019e1fe437a86f90e5e1d9424b80b320050026004840f1b3500260728ca71ac205b46d080131b3e033c1528d99001211342288d9d077a407c1f285351a8206640db86d70c9a05e467d80f3090900266cf84771ac20394653816d1b42004c21387a10f3e3c4c5b98f27104a33ec0cf800907ea137c242c1491a21067e0728ca71ac2209467d80cf017602140cf8195033214d418d8d40854b35840728ca71b3e115421387a11e261dec7e78fc51a22052467d416d8822) (q (ReplayFast.packedGroup 6 0x467d80f10f6a1c1c07a87ea801b035c653803b008a00346d18da1000233ec0018d9b09b6011c04d844d08ba367c6cc86a720a63f12023c00d1b4636846cd803b000233ec0048d4101e2065405b80d48077003401d8da2801b003406e80d7194e11746cc8d9f089a36840008cfb082a366c7e2877b0f42011a07ac1971ac103760008cfb091600246a080d7194e03740108045088630ec29a86df1ac1037606e8d9901ae329c001809b01e706546b0800119f636840048d4101e206dc19b8d9e81bb035c653800317162fd422d8ff915460e244d6400981ae329c00180091b4615340e780dd032a20ec0c7801d0056026413085f081bb367c6d080d7194e00246d1848b0a9a3bac6cc800119f6130402080dd1a2224e46b040dd8012368c06b8ca71f8e30fc06b8ca70012368c6b0854d0396122c7758d99039e000c0668d9f1b42037422680f304ca17c2079c00119f6130402083b307860f546cd80df8ef61e8421340dd81ae329c0048da30a9a072c2458ef304c2111a004cd9f01ba358407081bd0012076a06ec0d7194e367c01d8da108f2000467d8195147a113422e8d990982037424b87a10f4e144206ecd9f01c2358206bc00119f600546b040d3800233ec00ac19d0029020e2478507089a000467d858b010e073c39587331a823584766876502ee0d746cf8b2f092e11ec6d2403b800233ec61d80351b3e11e482d40158076106c00a4047884e358201dcc3b1ac2367c04180159b3e36643fc86f30e12223c61d800119f600ec0698da1002a12fc023810f01a21fe4379877b1e261bbc22a807900c20ed4353810507ae1b4434a81f905be2d92023c00119f603bc0a840158ff21bcc38480d70076011c00a811081a71fe4379870901ae13043f58015008d00f623b803c81a3104c6cd403d88aa00f2065c0df03b102de3278a250fd5022626d84e302a23682043c00119f6074c0e78d111ac235040cb846e80d7413c796846480b3123c09b401380fa11d42278ebc801b059c000c0030002004c043800d1b3202246cd80cb1a2203d46cf80b71702052461d805900d6329c23c84751d0241846d18d9d09f20f0c1a6817e8197367c0688c3b019603dc6a080891b3600346cc8b8b171a01ac827847b0dc6369476f85e709b2068a068c08902d9032e0658d41037e35840068d99010e004c00080031b3e02dc07080d1194e00fc0cc880281a316ec15f40cb8196021c2ca8000819701740448d9b001a36640098003091e073c41d831b019a367429a829b00fa35840dc8d9f08ea038473c40b380722b3a044c00d010e36840098001016612f42b184cf01f6022468884df20261ecc7608edf087e3f2c0d18da3048a3672044c0b3001a021c5a584bd1b32004c0018d811ac235040a48c3b0072036403786e50dd21cdc39785d30a3a113404440b3802600040018b8d019602cc6538e8101a2344407a87c320c103460658003002602cc6538e810c6600042b280871b4200346cc84df1b3e119c07c8d4101ee20ec4f140cb8006004c15f8ca70167367c0438da1001a36640098477016e035c035849718761e840a48f131f9e3442006c0870002032c2068d9b001a367422d8594801b004c00180cb08c6329c0438da108fa0ee40068c3b0292344426f8d6107ea034c51c400d88fa004c00180cb08c6329c33186ed0eca367c06e80b3001a125a02cc6630dda1d94374872f01a2004c24b847908ea368c6ce883b00b23502065c0870b2e0002059c0131b3e000c15f80dd0109021e297800080d7004c05b904f1e5a1f22009c1950026329c0d08d611a8206dc0438d991b3e03840ed872d1e06413c0358c3a810f00042b380871876055c2cb40878026329c6b081a11a8206dc00081951b3e03840ed872d1e06069c0018b8b171a409c6be829711410216226845d078e125a009c195002636640358c3b1ac2367c041c0d10cc602cc3748da30e5e0fda035c00102ae1832009c01301a6358202cc51d1ac1004e0358d11032a020c01f801300b101ae01f81950106021437a872f08de3582009c66301a223fa006c451194d00060068d9901fe36846cf8d6101c2000420781491b36344426f84770372021c7608edf07ea005409940019b3e358407080011b4600346cc80ff187601ac0658ca70cc602cc0b286ed03a61d9414a8d9d08ea004a065c0e100063a0415f844d08ba367423a84970f423c0c813828b1af901ae61d8d9f1ac203840008da3001a36640ca80b3194e06846a081b720061cbc374902700d635f2059c0e10066198c37286e91e4e1cbc0428bbd0a3a1134199406b801a36642e081b0800300346cc80ff1b42367c0358195000234440a48c3b1ac202cc26d802281672cec397874f004500066cf80ff1b4200346cc80b3000230ea059c06b032a367c0068d99081e366c0658d6080d701ac6b04001804603740e38001087e3e7a035c0ff001a3664035841b02c901ae0de8d9f01c211e40068d990006052461d801b092e113455180b3194d006e0de801b0f45003607f8da11b3e01ac6d184791ac2003468881491876413c19e86ed032a1d9405b87c8801b06f4070847909ba040c2ba8535001a3504079878d0fda1c5c0ca8765016e125a006c0f7001a02dc0c68497039a1e845a78d971dda0e4c09a400d832a06840068ca68207038439e87710f46) (ReplayFast.packedGroup 6 0x8f4000416d824a045c25588190db9055e087890a82a30f9c0f14143895a32ba09bc689179900361aa800c826b0d3c24c41338d7a196a08fc6ad15a1044625983c4807f02ec419403d807e00f2087c9191ca6222c48c845706b639ec29885db11f623a4488900511ee128c72886c10aca156c63c83ab11e62404033838b055a15cc38a82d711de098448a817314c104164b989be820725dc300897881ff32345b6888881f70b741008f630eb21d543c78f350c121b241af40f9a0de246c084816920e103d60908349139d03ce085804081e3279430089e681bf0d2400080dd9f5217a41d740d9886a2492041c083124d035e1c089ac81ab175c5b68d908167048448b80b30ba1034e626808120a1034646c87011181032e297817e816f205c32d40b386922732051c5a91299024661e89f081130e6c7854087874622da034c04d009e01a2042c29316cd020e24189c280c30ddc356855f0c56018421d80850d86020c219866d1caa0dd43f78bf31309020e35680830aa50216356836b0a9a1b0c34580a28107028c3358f0c80c318ac030855f1d61018631580611e7501ce572809316f901ae0868a9680c319ac4108aab00c20dc42af862b0e76039c032c6bb07590186315855f06f60194030818705a201ac14c80911256196a035c0610c560a2c79d406180ca0dec315855f0d5a1534219806b0d860dec33682d11caa3c043f7809100c101ae032843708660dec3158029003a0bd443d8e550fde0b2c04882990abe1ab449781431f4d0196032855f0d5a0dec315885b0aa101961308143014501861bd862b053222d412e889080b7048402d89c3024212ea02dc121129a016c49381211362273a02dc121139e0484475805b114e04842418347137e14bc2fb8027191a1f543a386110b2e31e4032899e80b7048413985b50d160d1c08f8313104e0e1c143867b133626fa001d02304ba000a02cc121068e1c6467283a8808b424c0b0404194521804513402391e20a4c66188e480370e04629401592f224341a489be8023165c538400d805600a442a89511619002e1c081c2800300046b04009892630d2001c3711df500060058d9f01c200246ce847f000233ec0018d9b001a366402083b7089e01ac24b8c3b0f42104c3bd8fc31b410036011800381a6329c0058d9f01c206f40048d9d00060ee40068d99082e368426d84810f0e3c4c39787a1002a400a006c0091b3a0ee40058d9f01c211fc227806b092e30ec3d0800d1e261202006c089001700246ce800b08ea367a005c00b1b4a00346d18001000624ac0e981608017002c0698ca6801700446cb82a7037600246ce807d000233ec0058c3b00b600d406c8e85159d002e0058d990022365c153840f1b3601846cf81bb0012367403e800301c2337c75a8765002b06540428aa2801700346d080091b3a000467d84c1002a01740058d110036113c6cf401b801236741db800119f601041ea87770efa1dd4039842d022214d40ca81971b02350200ac00d1b4200446cb801501c2367a00ac0091b3a01f40dd82a7002a30ec1db800119f613040208f19156a1dec39483d5089a114c6538045147a06540658bd11b25005602d80d91d0a02ca008c00119f6367c0088c3b006a416a008c00d1b42367c6d180091b3a000467d80111b36106c6cc844f01be113c7e240118006075424787ee801b368c2088d9b001236740008cfb082e14bc00684d909da3f2c06b8d10801b36640048d9d1b3e107461d904f0dc61dd41df88568013000467d8d61001200546534009810e367c6b080111b4611e40068d9b01c2113400484970826006c61d4011801a366c6b08d9f01c200240008cfb09d200442098d4118761b7c29a8082802313a40e78058801b35840438d9f089a00446a0807b036e035400680b701a2000c14d80cd03aa365c153829f1b4a364c30d8285184a09aa006c0011ac200446a081b700f602dc06880871b3e117c226800d0006208c0d6837d01aa0a6c06681d51b2e0a9c6d2861b1bf9035623b806101c23af2008c08708c2117c5c58b8d034a034400180b7039e033414d854d1b3e11dc6b080e11f8e34440dc8171002102de0438d9f001a366423b8d6101c211346d184970f42006c78980b7187503460438d9f08ee3584070844d000233ec24584331b4603440de81db092e06540cb879d1a8210fc6c08d10810f35846cf80e1010e122c6d180d1037a076c0ca8a3d1876006c43940879b3e35840068d990012000467d80d5010e136427484ed1b36344423b883901af387c59f408781aa3584004800119f6021c6cd85071daa14d42098d410dbe30ea043c0d5001200045c58087187628f4779838901ae163411189ad0a9a28da06bc08718763bcc1398a3d008a367c23b806101aa3584070800103ae3504111807b036e15842c1844703aa365c30d8bd11b4a364c15382c2810f367c0068d99209e1ba4397847700c203546b080e1000233ec0018087019a0a6c06b81371a81035e03d81b7032e170a06acd611b3e03846d181bd03ba03460068d9900121cb4781904f187603440068d990e5a3c0c8278c3b1e26368c05bc0890d4d011e51e8f1f1de500ee23b8f4109c61c5c3c58838801b105c004c03b001a00242078d98801303cc06b8ca7007601140048d411b42000467d8003013611746cc84c10a22))))) (q (q (q (ReplayFast.packedGroup 6 0x44628a802b014a31a4088411f87b612a42f0882b022e00bc12f80a58a2a0294015811f0ac6044208fc381014a047c764857d0af626e208fc0a50a2a00ac088c8b714e1029628a80ff081a2bac7ba83db0a2a103457580a507b60faa052c4a90bc203fc55e833505660e8c12e8ead005d01c628a888101fe0e0425486af0d561ac433786770cf61ab435989ef103a0f6c22480a5161239dc72b8abb02220afc14c8f4d200201c2088c6ab0d5a112405286af023e07945c4807180e2103c57540ff8caa103428c814101fe1a9425486891632133c359811117d2181a07fc0ff05de093c32540ff9cae049417882ef05da0b9433d80ff0d4a0e0425486890a3213f440884cf19321af4138412587d20bbc178871d005d03fe07f82ef05e204940a2802f078619520a2c14507021a240b684cd135905b609280ff05de0bc4313867f005e187c0a282ed0d4a1bfc75b84070282395c571816d1f2629e46584125824a051632a840d0caa104458c40ff828a1a942548689102203fc1f486e6828b1aac2d889f88227103c20c8fde821f00dc19840ff8a4203fa080c62b14e103fe25a81451c3603fc1ce802904760d3c10f40ff85e227f2072c5a71d6d015e04680e50ade145420f404980ae012420f40df98ca35fa015c35b00550376733865d190902b60ff83d106021d643ad877f0159011654880888057180406f84ef03ee05fc06e81570056011472f8a6d137a22245b68e0881bf00ac06f80450d521a341ef8e5f1296174437b85ff12f6055c44480ff0f0a248c4038381020616541d5857107161b3a015c0df033e044c2da8b6b0056037c4bb402b808a166c08080df00564014087895f06762562089c0df1cbe044c27789770b2a39440f08b2918f1044e06f8113033f05fc2ff897a82ff03742ff8a648227037c0898019200a040a089c0450b36040406f802b0226257c08184a3021e29444ac4113808a07dc35481010d1a397c06e89bd144e03c425182e116c9040606f8c9712d228fc06ec37f0d5219d418784ef1cbe16541d583b101ba39440ea8b8902023e1206fc04507be397c30080df0c02397c4748c970c02397c4d4817f1342128c022802b02260ddc4c683fb0345044e3008e5f192e26a402283df033e044c2ca83ab076203a42b88b290b2e0ab42dd855b05ae26744d982611396167c5cb9064833f397c0d0417f8c0205fc022802b0d5219cc72f8b55099e1b040ab83ab07161a344de8225069205d20bfc60102fe397c0cf81a38bfe27020cfc04507be397c06fc0df02ad05fe0cf8e5f0c0205fc4de419f8c02067c1a48156833f0b6c022859b079e00ac17f4113992e397c089417f992e397c2ca841b02fd044e065859481e70e041308bcb0761011602283df0c0229a2022d00507be01143008a2c808b183402286a907be325c72f80f307020a8c68a89c7142216541d583b104aa075448882c908362bc451e83490916255a079c601008a00ac1ef8c97148a2504251810f142217fc53a820100cd01161ef80f30c0228b400c804481e70f7c64b80f30c022912079c02b07be128c02284ef0c0217fc0fb8a6914ea18440338a1081bb180472f8c97058a25240c6859504c22ca2033c3d117063212022c3df00cd00ae01586a90cea042458683df008a019e3008980808b01140d3802b02120f7c0d280f2808b03740cf82db034e011401581090d521a341ef8c970c1a3944360855b03c231e403381bb0732180416b85ff04c228b408584a3119a234419488b081bb069c015810907be0374079810f8aca3942079c0f311890376354866f0e1e044a022c02b0d52042433983df192e011450d852714750116354867502122c3464b83df0056259408581a5117500ae08786a90cea04245868c971cbe03740ca81a3034e06c447082fb008205840b38e51174a1b042b28c79008a28f400e802b04260a420d8c10f034e03740d88040834f1aa433981091726134a0d1c19f0d52042433983df1cbe069c29384d10d82068c00082250c02242a0d3c1a70756069c08480dd03760e6464b8e5f02c2059c1d88ba501d218047a48cd28377397c5c78160834f043c3608e51008103761ef8e5f01ba069c087819f0d52042433983df1cbe06ec00082251106149c45141bb821e067c354867502122c3433981bb0a4e221c08486a9033e19d45868349037906ee44a83491105068e2f48fa90751043e08481a3021e06ec30686a90cea2c340dec601113906ee0d1810f037606c6306819f02120f7c64b8e5f02ce05845d281b083771834354867502122c3464b8e5f10fa059c0b08e51174a159451e841b1812130460f410f8346067c1ef8e5f01be180408740df844a037a0d8c2251ca215940f08a3d0bd22c6a0d1c1a30216180408481131191068e354867502122c34081419f8c02397c0d3819f0346042c45241a38346180472f89a0834f04240d2c6010225068e35486730212397c29381a18c0226f20cfce5f0d5219d40848b0d0c02252a089c383192e397c72384ff0762058402282ad01d22e9400e811305ae262c5e840459cbe01141d5419d8eaa393453d41978fbe0eb20c6c949058a0ab45ae4187869e34520c0c5fd15090306060824304a2092c675417b97962dac3a64171844a05c20bcc0570fe105de09089aa82eb0b6c3af41738b362d640ff8e6482e3) (ReplayFast.packedGroup 6 0x25bc5c489da807b00f409983470bfa345404c8f7b024601d40ae409986fe08a40918b56807b0d1c099837f0bfa274c090816d1cea34542d98091028a0064010803d149a02641ca868117562ca42ac82370add00f60b6813306fe0d1c2fe805b13a616cc0908b090122051400c83c3077a030c0768f8d0ade3eac21c845f1d7e31bc01e80d18bee009a01ec5c5044a30d46d68dbb1b5235146da8a2302de00f2061c421088217dc0138a6f044a030a048c12102da17f4099814513a60dfc3458347045a05dc16882cd05aa05ec1d58b29161216cc4b7817d0c5602446db84470792154a048c1330bfa016c4e9817705aa0b441a3814506fe1a2c1168121059a05ec0b683ab16522c244b7817d0c56027c2d9838b080200642aa8a6701223afc2908aeb0bee0fcc01385cf12790246076805b068e31bc611817f01221c54068417f9a460c646d8417d86fe1a2c36188050cf219ec356839119c232e475f8a4d0896302a0bdc82d047207bc1ca4177976204ca0b6c1330bfa05b209fc37f027e0ea20b6c3471a2a0d0c09183471ef61c2a0a2c9d306fe04841a3831f062e278c4a482c50ab607545948b6b12cd04ce06583471a2a04cc29781028267032c0998611020504ce30085fd019625f40a2834711ba040c29f8b27026505160658601028740144bc405b8196045c02d413f82f61c2a065c11705f2035c1a48121019626c449340cb82420be400a827305f20d2409089cf0bfa08544e18347200a14bc29f8611062e278c4d188a7133e058c63c8bdf01960f4420d8c7c826f14b4015413380fa058c10a8293193d03b6076811714aa17f452f400d803a0032076c5b502660d241a3811712e20dfc09b8a5f027e08a4586867b02ce01d44e882d10c5a31e4076413f8b6a0d1c091813f0e160c7c7bd413f822e0dfc09083471892294a09ec6810cea141409f8400826f045c2978a52826704cc09089b28267048430089b4824b297446c89f11eaa292208fc6030b82107a031c2bd00c5046634f88e48227240c09089b5069225c207cc121131e254c1a488f081eb04844ad88f50692267a06bc0d71311039e0bb84e711f9031e1c180c7073605f404481ad035e39245eb40d781ea2462046c12707ce023410482110a560932046c46b0325022e3108c8d004e190403fc9970cb501a603480a080fb256c44f8081124901ee0fd81568007047c00180798a6200aa001c16d00f6000c43a811f158a1fa43f3876d00f220a41c0808d00fe20f442686af026d01e656287e90e8e01e440d407b82da206c0018875158a1fa43a38079105218b443c407980f23202001c0030c4221e2001c0d71052047c001883110360dfc35580791622158c426807f0e8a09fc43c81fd0bfa21b2001c0031012035c414807b00f20be4045807d06ee20f442987690ed606ac3c0872510862b64436884d02262e14053407d81ae20a407386ab0006202408f807b00fa01e43618a5b0ac62164391884c81cf01e434586b70d121aec3438831109a21b403f87451085035e08f838118d2189c426807f0ed60234130883c811b0e0403d885306c60d94418838b05c220dc1a5899905060ea203fc0031012047c03d807d00f21c943cc8ad9157e20c442c868b14b5000e43c807f023e000c43a88690cd2035c41881330716159c1c18d1505a20d1c3668261107a049407c810905662554066400381ae20c403f8133023e159c302814510da2b143f4876d10a620f443c862d05a2000c0468ea70fbe196a06bc07f0266047c2b3838300fa01e434580190c76035c426884510ea050c3c9845907a23a9c43681d500160464735880a80ff047c0738875105204f403f8830828701ec03e8e4d0ef22afc562885910f221b43148a5a827b05b403c884081cf206c414811f18b221b40998567070607f40738547068e21e403d87bf045a20c410a8cc316560dc441e40e7823e3164436882903fa01e415e827b0e821ebc646886f0bee01e441481fd057a09ec39f8f351c9a1d043d78133055a0e2c08f856700f601f416b80e70b723a9c811865d0cbe15c41b38541107a060c42c4133823e159c1c1807d00f2005c15e813d10621a2c00c881b109a04cc414814310ea316437d886d108a07f41e8885d04f5050e40d814302db21b40a2c5fd10f1050e03c81fd158a2c2c13d413d8266050c41e811f13260d1c00b82bd00f601f403c8829103607ec13b813d0e7e198416c8e4d1f7221643ca85408287005c15e807910a61da40d5813304fa20a2099c8b710f104965828852823f219c08bc5330055044e1e7807d00f2210c436889707da2112088cfe1044e07b2079c34b03e102961ce89b680e3079c14c40578a2a220407f84a91cae178405286ff103a204456a8fed00e203cc08880571002081c12e86bd184e0e0414c8c57057d015e35e838107fe03945f0829900ae311a088c515014a1bfc01582d114e103ce2838a37083e05247d54071814a204412f80710b622004566881d05a2186c0994071814a20441c085b115aa1bfc28a880107fe050c03880a7050603cc0a58501075901c60528515102212a40158071029631aa038c0a509523fb45f080a50e22204408b84a91fda01c407f8689014e098412f880105ee1f7430140a5823e044405283db0952178472b85150aba133412f860f005e04ec0af8ef50225)) (q (ReplayFast.packedGroup 6 0x10c7c980a9151a38cc1ff81b900261234554404380aa004435b865b006213e401ac65301510016002805500221adc32d85f7023d001604284d9081a017401c801103be00d43d08f03000a01ba01cc0550bee301201ac01103be1a1c3458035042a09cc0028039008600445db8e13176500e6008804a800b00440028039175a2fbc5c88bed162a11d414e80f116a5012e5d682591721010e12c8b991c262e7201ac04300e6024c025803517722e62049c01103be2fbc5f6847509390216008805508221adc32d86870d0a1a2c0498f9117c201cc823890c806b00440ef807300da1bb43b2804b1c262e7414e803480bb00c402a80110d0e1a1435b868b09f2196c0498f9117c201cc329890c806b036c7d94031806a00c4042805d163a2c8c5908417162a413c376876510e62c0a02ec01100ba004404281df00621ae42c78c0f012e2f4c090815c812f305c23c814b15f612747968af2810b00d40188a8d1562004402ec1531689012e0088bb7153e04e45d94035825e19943358ce10062015400886b70cb618dc34386850d1600d40fb82151f4e0ae4139804b01ce017404280970d0a1a1c521868b12d61a2450e81f7002234dc45e810b074a2a2c5768ae907a6096204bc0110d6e196c32086690cca19b4342866b1d4e3afc08f812a810b1a143438a430d2e292202ec68500222acc5df8ba3049623f2025c01100aa1adc32d868b0d0e00d45f08093042a09cc15c80310d0a1a2402e8c1115662efc6008ba3053a11dc1258c730582171c02585c911f1017602e81c709c60212049c4910fe502160088bf9175e2a9c5ca804108f20a7412580ec806b00c402a80110d6e196c01a8085213a01ca042c6850d1217dc02588f9004e166c2e488f50d0a17dc01380110d0e1adc32d86b90d16024c60b8b7f082e021414940938d2a1a2434288f909461a2c47280110d6e196c31b84e30ae6295c48182dd00c223c2042c11f0c79012e3438685121d00d602a80110d6e196c34280350bb201cc47e40358d0a00d447e403180aa1ae4342850b0b1e17dc4868031006b301403940318a1619943358035025e140c35c858f0d0a0154008890d007a17dc34589790d0e299c35b865b17c2425420f9045079e00c4049859b04410106008804a806b004402080350097077c0718a9e80831ae4285858f00aa004435b865b0d0e1a2c58e8c1100962be404984d909b62fe42fb8491081204345f08b78806b142c01a8ab300822a34042804b1515021604984c109b62a942068aa6809700440a58b44806b015401a87c70f421e8c781872f209e3d1c813866315e600f4042804b15c2052c58140858d0e1a243458bc716ce2b24593821517c2025c8314035964600442fb8b4500222efc35b814b069e2bf45a8803517722e8a020c68903920102039c073010a2a5c1258b5e810b09440b5407380222a7c5b18247170d015635c8685062e29c2021c055154a010c54b4055807200dc5b7404d8d161a1c13986850525004635c86870d0a004418b8a6680230044090834f02821aec1d58c67103e0f64026801102420d3c5a681410d760eac633881f161e06e41ec839f062a01cc35c86870cd21adc33580a5010a0b4406185c50bb2177c11a8bd9179220d418584e317a62f54297841709162a542c08467079a0274503404d8d721a1434486b7003e013402a8c8308e22f1c2fb8bfa802305040088685047e17dc3298a708283050435c83170d0e1a2c06182d1042a1a140b2810d02890596090834f021a2d9a0aec6850d1600520a0c6b9062e1a140da40118d721a1c33486650d0a0b3415582af01862b6c00840e997ca0c8c5e940a58d7604841a78085059e02941d5407380e61a1401e8b371219021634386850d16085404240738d0e1a2c0a0821501d21a14149807316cd050616782c902821a140ae80c9110a29c20aec0e90cd62c0443b407389b219ac1588521029601ca0a0c5f701d31a1434386030d0e1a2c1688215028203a435c8685062e0a4c0a2c10516bd05061ac80e981d214840a240e9855619943358f6f01d208fc0a08e69113202920a2c2ab18b608fa099c3972001026e134826d0052062a038cf8f003e026c038411f856a095c5d04031947601e4013400b8aca00c400540038006230a078c0031eb103b60018e8a8153124c05440e59fc60c42065c3ef0b46085a048c103135e03c202dc3d103fe00f4056865f0cc216f46ca8c84807b0d1c01e809100b60dfc82a8091007a04841a3882d207608e202dc091007a04841a387630e320ba465c403d8196016c01e81171311030e08b860280b7016c076803d068e045c301830d00b229c202dc0ed06fe030c01e805b068e0d5c3018027001a1484186822502661c2c1738b43041217043e883ff01ca1f940a2843d10c201dc08f41458b121f041638db91b5636bc2a684691b7504ce1a380c3026604845c48948826714840e88aeb082a0592076c133018604840768c45129103b62fc80ec82670d1c2fc8b430be604cc1bf80c3073605144b3868b007a2b7431a8a5b01d905161a3870b05062522099c3470be62daa076c03d14e1030e1628091822e024204ccaaf028d024601e80cb13110166297818c807b1804099837f02420d1c01e823d00b208cc0bd403d826600f41a38c1c807b024435e816d02422c2473a803d03a2) (ReplayFast.packedGroup 6 0x159404740e38bfa293206dc565008503561018fda819717f41bf835500b2032c54740cf8bfa0162065c2e70bfa0dfc0068863058a252440783ff164a0ab44a78af1014902de2588004814b146c20f4091814a3182035c09120b2040a032c065007a01ac48c4065868e04844d3402f81b6019401789e9119e03ac515810b01c600140b784a501aa02dc365893a80cb00bc4be837f121e01941aa81f11386018c202852106aa0dfc1628aeb080101964be80651386003c084834b01c62e9c5218005121e00f401789e90032149451588cf13b205bc6a78e430b020d443de8611057e1eac5078c77079611546a6406581c62e9c002897d005e27a41c7801914561c544e988ce80c70c5401e8171004d00be03186af026a270c03282e7001a0d0c1aa890f072a048c01e900103ce00040178225019d0196533897d00c60ddc0328a7d01960eb4074cbdf13c5018e1bb86af00ca24fc0748c671386299c53e805d00be159c50788cf121e06a44be82790bea032c3ac8063075903a603280e90afe233a074c0eb01d225f40718ba706ee1abc515810b14ce29f463380d500be270c0ce8e2481d7401453340e980ca0b9c1a1839501cf048c7bd40e39432299a06ec62b0081036e29f8a6681ab00f448740cf80de009a032c6af14ce29f403288cf019e28ac53e890f18ce22dc18f803d13860e2c4be8693021605d411280d0819f0ddc3578a67168e29f2065c39713860be41bb86af127e299c02f890f05d6283c2fa8759035614fc48e88ce81870d5409f40b7821641c2058c6330aca012a057c205072902a61968e0e814b041c169409d84020c12001c00302f1026e00180ca808f000c0234097800607aa049c00314b5023e00186fa810b000c15b4073800616ba037c0030fb901b60018a9880d7000c3e2406580063c7a030c0030edd017e001822e80bb000c1164055800640f2028c0030c7d01360018e5a8097000c710404380063ac2020c0030d8500e60018682806704dc8028101015e049c802810300821cc41f080af0072239c2108033024e15a429584cf0942042400282eb008614e43de8757060a0d0407c4043a00a1cc44408ebe80834014502403b914e1a6445e403987c215a429584cf0cf20e043c4403780061322019c5290202000c41f402585ca089c7f0834b0856287a009c55f000900460ea8e7504b60332002c117000a14fc5294005822e004452f81870009004652f8935002225c4002812118ce27842fe8a5504023d8c3ac877f0356004c07d8a5c802717f452a89350116240a002c11714be00140098117004a295452981171182288408589b505b600cc49a820106061d643bf803596f60342019c1171182042c4da801105a2044c7f987590eb61dfc3cb80dd140219140588c6d14b900c61e88ad7190900960028013022e26d452a802514aa240c5298c6916662972012c117136a004449a82010226240c6fd87590efe06ac1008e0f01162972009c011022e25c2008c11714a6004415e89488023001452a80110c22280452f85f7004e153c31b8903200a3454510834b07a203544da4011920623040028a55126a297c0088b9f14b9004648181fd0a9240142fb8a011442009c04083d1124100162fe811714bd000e01880030a1600cc00280110d721a1c33486650d0a1adc00981550cb6165c20a86030bda04340128b0680630044002814f1689000e01980110d6e196c0018005083a055c01e814f17a5000e01980110d6e196c0198031183200445dd82a11642001434386690cca1a1420a841b17fa2fc460780e30c06055c2e285ed007a000c0e280e880670014009814f02b6055401a841508362bdc01b80331642303c5f88c1701de00ea01bc013000a056c0aa814f006a105457b866b0cca338435c85910d0a2c5c5204033800a056c0194035800a01dc00886bb032d00c601880128067055457d403182b60012009c0111689001635c80331c1a015400886b70cb600c400981d5000a01542fb86b90cce19ac24980091f2616142208ff7091900ce02a80110d6e196c0188035002700440324005802600c4002854d039e015400886b7016d004e0188005166e212a002c055002600cc0088031039e1adc32d892b000a107c01b84d90ca627d201bc03900e61a1429088fc806700c40e7868b1ce200c402a80110d6e196c075892a80271ae434386890d6e1a2c02080550bee00c400886b70cb6124c2128011002600e4039800500662ebc5ca8b71053a00dc026884e8067004402a86050062073c35b865b12560ad400981df082e1ae4334866b0066010c2cb89050492023c030809a806700e40398031009600cc1dc8050806700cc01b8ac280a311f403683270dc613643ba83510a6a10c2025c03900e600445d98b9916ea2b4c14e803704ea213a021c01100aa181401881cf0d6e196c4958417007201cc00986b90d0e1a2402883f10b2e0ecc4fa8e2309b214d40218c07021e2dd2021c47d17ba3f2a009c031039e001402a86b90cd21adc3458aa7155211f41dc80130c0a187c11580cf155a417c228844f150e2a9473884170b2e01aa009c0550bee00c400886b70026196a020cbe11ce211b4831401389261092002c0550bee301400886bb075a00142088aad15261ae42cb8011153e2a6c14e805f0082015435b865b0bee103455280310012))) (q (q (ReplayFast.packedGroup 6 0x401407580990022273c5e58ece802307dc1c0831505b60c0c048801117960eb204cc57101d6180c00580890a12009c30c8261200200940878589142e298421484a51b6623e411289a28123162401280270eb21e3c048408993c6009c04480250b3e180c0a8800b0ae215ec08082630b12363c50b409199b6285a044c6030c6216944f1848b13d5021e02988da80f30c143ad8053191101de4938081133d01d61008e650139014e4a38081142d00ee494808113ad006e18b853f200a04240a28079013e028c01d80910a5e02240af807713c6006c1bb8611016222e44fb86bd0296124c04383ad057a01d40048052810f0e9c32d80528037278c084852f0112057c308853f147a02c4802814500f2027c01d88b912c223e401e89dd062e03ac6f8816f010e303479b83a703ee04dc00d812e8113278c80280790076022418b853f0a5e024404f80b30162053c084814500f2401401d88b9026e043409d8099052102ce07e8ba5206a406407d859081630244308852f200a01e401d88f9007a14fc45c810902c2059c51e8cd301fa2f0204fc6110a5e401403c803b11f200f429f88b902120d3c633816102ce27fc51e8c8a8123401403c803b017614fc45c8109028a184409f813702b6027c148849b146502260048a3280eb258447c8931026e31542fa403b80f214fc802813f0292046412980b318ce028c03a889f03f617d43ac81ab0076265c044403b8a7e04fc03c9005029202cc6338075113e094c30888b30232028c2fa831701d6129435e87551c9a0b6c4f18571134a2c4c21080250122052c2bd84930076166430f40918a7e01e409f8075021a2c7c46d407580f2401429f81490166184409f8253021602c408f807503a6051c0a68077029501d629f813f029201e480280b30216047c129861101620434297810902be01dc03a8743029a052c0e78e6f01220a4c148414b829603320a6c52f0e8601e424983450c2201e415e894f0bfa04942fb802f05262484013414b86ee0e644fd411f80f2047a0a3c14900f204fc802853f016604346338377023204240e983170276051c5d28029155e2f145ed413b83a614bc08484d909f204ec81a8c091842066c648850f0e721d3a086c6110a5e14fc0848f1b013e165c743815f13c602ec05f80eb083e13e408d40b3a00a14fc03c8149023200f4308852f027e0424059814b069e043478d890701423a1c0af89e30e6a0eb400e841f09f2424a086c53f027e052403c900504a602cc085852f0c22046401e814b069e028c0868953016204240a6815302bd04360ad810d02bb03ac18b415b839e278a0a9c52f021230242608c1f0b2e103c0758c9113c6066c0b7857118c631c438a838d0311053629f9005029201e409f852f0c22046401e80b30296042403c90050a7e27fc2978c090982307c1a780a30216254c1c7811f0ae21c5407585fa829714fc084816102c627fc66940b3a00a14fc03c8149023200f4308852f027e094c44f88b3115607ec05987551c9a052c0d9834f117a236c0b184a30bfa278c18b82150ae236240758c9d08a214e20a5c53f00f204fc80281490232028c129889f115602cc3aa8f351a6105260848144827f01e4084813f012e051600783430a5e25241628355171207440b041419626009209fc0790012401429f8ca2827303ec76441198232223209bc961126207ec47c412f805e07fc04b8292825702747178368824b17f4017900511b9048e017892511ca0a4c045411f812e249444f8e3f12b626242fe802f0b26165407585630a16258446e8f5f0f5a1dfc3c08897084210a42e88649004e3234472411b8a6a162a089c5350b0d043e29a8446821b14d40c741078a6a0642002c5570009040e2208004820315e400240fb8aee001207cc183000903d625b800481e312e400240ef8ac20012076c55d000903ae2ad800481ab1ab400240d3824223aa056c03d015902be17480ae802b048400a403f817e00fa064c03d118d02ce01e8aee816309cc069409780122622049c95b01ea3892043c9a3071e2772038cbf50e9501ae16e82db131d019e3e98ec30b7a1ec432f8d0280130c7c45b8009004a019c68a8347071609842fe806b005d019e004802500ce30dc064826f13c5019e05e80bb001200941308187010d0026004854e806b18e401340098c0a17dc45b800913c60b443eb834f0bfa00bc31b80270fc21f6434781050b9900965428025006a2362012c0250c5a0b4403389f1012600141c0819502de29bc32d85f70ca23bbc0c780710e2602c2033c03514de019c2e880250d5e02c450a8097122e03ac0c0802e812f1abc012838114de2d1c542406794de0094627820d005e081410581f70d5e024c00280b10236285451884a500ce04241a14093950a00941c0862d012629ba01ac53f14dd009607689f1128a00942e88181005e080404b8f630eb21dfc01a8a84812f02cc012c37f01da03c406a818100320d5448b803d1fc2089c00780250d4607c410b814d02921c0c04b84d514dd03560c0802f01de0d5448b837f01da25140138063191a273453787cd01aa0c5c4f18e4d0ab615c409240f197fe29ba077c18113a503b60c080ed05ce29bc1bb80c3818600341ca852f07362f043e040ed83022a142bf8917005e174453783770d5e017c50a900501d728c4618805a811f) (ReplayFast.packedGroup 6 0x39c586401180160d5400885fd0012321c385401186fe2ffc00580090bfa178a005ca710c2229c400a80110016033c53880150022002c1bf800301e62ffa008c01514e20044005c5f300150046010865f0cba251c4c4801514e2006c519891901921d6c3cb84c7079e14fc00880a70be600e4012401199fe0042010c947131201ec4c48a710036008416e82db13e6273c4ca8121194a236c0b480788043285c519894713120054538801b06061d543ad8e4d0e4a00845258003007627cc252870510ca236c3628c590281008625186910db10056538801b1466285c0178bfb002a00844c486c700621f4c59a4021802a29c43018021016e0162010c02f002a285c5198a710036180c0168c850f621c9c02c89470036000c34e89f30e0a236a00aca710c0600bc00d8a17146600b464287ad0f521e3c7268015004200942ce842915ea2c4a010ca710c06285c00d802f1466246402d89890a7e236c0168c850f52393400a803714963cd401089cf04c207044f94037851e15cc012853b02de09844f9402d8946129405b8a4a8043089c172825f00e5007601b803f025100560ae802c8007000c00a803702521af4706400380420114001862b01b5000e01080450bfa00bc09a801d05f2000c00d803b0096267c4fb8093094a1d5442480d08097006c2fe802f0006012c498805b11bd012e00d802f0006080402582db134601361e88066809700bc100801b000600c418188b90eb206ac4ae403187a20c0c3e9875b0f2e00c2022c01d026a0084015c5fd005e021c0684021826a273c5388693000628cc01d84a5003a0b6c65182f90042009406b8e250eaa1b642cf859d004e17cc0174021800628cc538803b094a0ddc09a89cf003a023c50b82db11b628cc65182f901ae055c4b680ad079e00bc05386fd0021007601085f70042012c1bc82e70d5e29c401d80450056313c3e081e70136007480c402b8042012c2028a710036236c35782e700de1a841bc8003011e16ac0348053000e099c2f98061070a0292010c04b06f21abc015891914e2236c301803d0036083c28d805300d2001c0268321004101362c48647189e0c2465d402b80960de41738003009a17f4061802f004e0de4357890d127a232c0158c8d0faa1d1c02b80dd123a282a02bc2e7072a00bc49e88cb14520de41738c672002293414387c11572406400980691416418c04083d1020a32a2026c621004e17f4026863700ae03a432d4057805e1884486893d005632343ea874700fd013631080570cb6000c025802718ce00bc02e8621057a0134074890c809b009c017859b18ce1a3c02687cd0faa1dcc3a385cd0bae041449388a701060e8403b828080af195c02b405d91f2268c4988c2f0bad015e025837918560172026c5b9009a036c015404d9cce16e449681fd11e9012e3578003124a227c4b08377131225e42fe801b00be00ec4ad81251d861eb43bf81ab0f02225c2148123004900ee0758138800700ec2fe80030bee00ea015c90d03fa24f2001c0190056000c01e804a800700ac01d80270006015c0178293028601341bb806b010f24340b989be80d700ac37f8563003601741e787b700490136149802f028601ac17e87590efe2d04025d005121900ee5fb803a80830c14181803d05b623aa01dca710057145c015400395c61954247834f000602340d9803b103a1b04076828d022500ee1f380038076049c001403b817203fc10a803b008203b42b586a5095204d46f8810713fe140c07b84cb102100ee020856901fe15ac01d8e87207e204201dc0410ad6158c46580410ac6012c017803b040225e2025c0ff127900ee020856901fe03b4360804b1936048401d8512809704840b7834f1a7501061a9802f1056042407f8121103a0f3c3e58027200a25e4095893c80071a9407f84a905ca20ac28a88110d66000c07240398b3e009a01bc0050c46005600a86af00da29c200ac5fd000b001401b8005005e022402082f918ce26fc01c80c51852005406f4041800a2d0c4bc403994e2001634e8097000a159c1be805d018e319c30185ab007219d41798bc51d4e07d408d4039807e013404880970ace001406380391d4e159c1be805d0236253c1b8801680730df42b386af00823a9c1be86af007e025c00282670c2639542b381ad06563a542cb80bf02360c942758038800b159c1be80f9010e012c1338615000a03c408e8c7a812f00fc2bf4091807e18942bf4089807e251c0448567007e0df402e857e811300fc49e40878d5e0df40778040809703d40818004807f14fc016c00914e1004627a80108043180c31185a50a8a00845ad80a707ba11cc0ae40218c06188c62c800b0042083c1f180db0512384405e8f208043180c2d286230a8a002c39a804101d611cc01680211cda00fc63380ca807f002c736802d04d20aa44a44011810e001a005c6030c62012c044800b0022054401f85090122029c33883dd08e5024630186310096002c29f801b0c62142450b8381004a043c2c484291a0e09c400f8029015e04b2025c0d5009500fe301863107020044044800b0a7e010c13080eb004a043c284858901220b3c01f8299026628f450b84291b66310448c40918c060e040088089029621840c2825d015619fc72a89e2809703ac02540118c06083404b808900160e0400d831713c6)) (q (ReplayFast.packedGroup 5 0x17c00280090526011c0aa800700fa00444b1400f801617f40008009001a0854149801b001e0e0c2b3801301ba16ec0ac8ae68027003c0058567070617f40008009001a0854149801b068e004c5738ee1035a01b477981690046196475380170182152c02a85dd0109004e007800d02b21832007c00b0bfa0004004800d052600bc308800f0e422cc40ac815513c6107c3a185f707e6123c01384090d1e2f7c6b185ca801f002c00080090bfa0a4c10a8611003633dc00789e30b2e33740758df101c2333c0db81dd0e661d9424f849d0db6108c6798c7f19e9003e0058001001a0d1c00d80090bfa0a4c10a86110a16146c06c85fd005e17dc20b802719e2166c03a8124801b002c2fe800b000200340048214801b00040078979001e00340058009002607ec49e4013801a00f40058b69002a004c1c1856d01b9004e00580150c56003c006803d0002002451488cb1a0233bc00e8c9d002635740cc8d3b10e23ddc0e68d8b0d963612009c0030086004c44d83bf1b15007678d8e81115e41844c28095005208c200ac00f001a00f4000800b0012005449e8a291416232c68080811411005600585fd0016003c5058a29003a0e0c006803d001200bc02d83d102120ec41d58d8705aa04c4038400f801a000400585fd025e003c34e8011001e0034000800b0bfa04bc01e80090a3e16ec0b1807d1939003e006803d0002002c2fe812f16d2006c677802f002a003c012862100da1c8430888dd1662361a007c00f0002003400585fd025e006c00a896b09460024492802f0c0a2ce44ad862b01b602d415e821d075d0056000800b0bfa04bc008c5fd005e00f400d83050eb21dfc5a080d0801f0034000800b0bfa04bc01e801b001200bc4b08931013a1d643bf800f1c1e0092007c5fd005e0024498801b007a02743ac877f0356022a006c00b0bfa243400580090002003447c801b0a36239400188f105ba00bc149803111ea16ec486400d80022394005800911f223f448685fd003600bc149800f001a142c18b85bb01d6013447a400f8bfa002446f8547000a019415e811511e1003625188e5111a131437587b105b61d7406983048003002c1aa8011000224340048fe1197217f401782d9001a14f42fb837f004e018c4d189ab124e120c253400180222434005835500220dfc0078bb5007a00042fb8104801f0024007822701c629cc7bd400d8bfa1484004800306fe04440068395153a0ffc09e400d8012000c0178521001a0dfc0fb8a4d002a1a0433d82d90cea17dc183885500a2009c027906b0d1e2c7c02483f308060eac06685cb0716185c49e890d144602a401240158012) (q (ReplayFast.packedGroup 3 0xa4c00086ab0c4225fc000852b00660484004834f200a058c0028c9c800f009401a802f00060024149869680070064000c00700160004001802b12f1001e1a7800c800b24f446580811415000e00585fd001e00141bb86af00be0024001800d0002004c0038721166205644f1841f0bee2642003c00f06ee002c357805f0bfa00140008009042a0a4c017801b002223e447a896307a2001c7438cf08023002c00480010bfa0a4c00d800f000a0ddc357805f002a001c008807c802b002c2fe80010012003410a801b0026003c1bb86af00be001448380a1075a030400f8ed88027002c00d80010bfa003400783770d5e) (ReplayFast.packedGroup 1 0x8b8001200a29c42fb80030bfa317c00040038c060014001800100120a4c013802f0b3616e43ea875d0286010400d8086800b001c0018009042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32169 : (runProg 6 (evenMask 217) (s32169,get4 s32169 0) p32169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h63 h64 h76 h80 h84 h85 h96 h100 h104 h116 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s32169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,(R Z5730 u60 60),Z882,Z882⟩,⟨(R u100 Z1794 100),Z6642,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u116 (R u100 Z2709 100) 116)⟩,⟨⟨Z267,(R Z4910 u84 84),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5864 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6927 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5169 u56 56) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),Z6172,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2237,Z7149,Z2237,Z2237⟩,Z3386⟩,⟨⟨Z632,(R Z5409 u56 56),Z632,Z632⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6392,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2448 u127 127),Z7512,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4227 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5766 u60 60),Z922,Z922⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z298 u69 69),Z4955,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),Z5992,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z479 76),Z5203,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1370,Z6218,Z1370,Z1370⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7278 u104 104),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3449⟩,⟨⟨Z683,(R Z5470 u56 56),Z683,Z683⟩,⟨Z1591,Z6436,Z1591,Z1591⟩,⟨(R u57 Z2522 57),Z7593,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5800 u48 48) u60 60),Z969,Z969⟩,⟨Z1914,Z6833,Z1914,Z1914⟩,Z2852⟩,⟨⟨(R u71 Z327 71),(R Z5034 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R Z6044 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,Z7021,Z2151,Z2151⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z529 76),(R Z5304 u56 56),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1391,Z6284,Z1391,Z1391⟩,⟨(R Z2321 u61 61),Z7322,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R Z5496 u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6524,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),(R Z7723 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4662 u48 48) u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1058 85),(R Z5838 u48 48),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1960,Z6900,Z1960,Z1960⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),(R Z5078 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z6110 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z7072 u80 80),Z2204,Z2204⟩,Z3328⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5380 u60 60),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6352,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7413 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨Z811,(R Z5564 u60 60),Z811,Z811⟩,⟨(R u100 Z1749 100),Z6580,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2651,(R Z7824 u104 104),Z2651,Z2651⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4115 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R (R Z5735 u48 48) u56 56),Z899,Z899⟩,⟨Z1817,(R Z6656 u104 104),Z1817,Z1817⟩,(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨⟨Z271,(R Z4915 u84 84),Z271,Z271⟩,⟨(R u85 Z1107 85),Z5956,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u71 Z2016 71),(R Z6933 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z440,(R (R Z5174 u48 48) u84 84),Z440,Z440⟩,⟨Z1328,Z6180,Z1328,Z1328⟩,⟨Z2241,(R Z7183 u104 104),Z2241,Z2241⟩,Z3415⟩,⟨⟨Z644,(R (R Z5415 u56 56) u60 60),Z644,Z644⟩,⟨(R u126 Z1546 126),Z6408,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u127 127),(R Z7526 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5772 u48 48) u60 60),Z938,Z938⟩,⟨Z1879,Z6734,Z1879,Z1879⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z306 7),Z4975,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6006,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u121 Z2112 121),Z6963,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3120 u128 128)⟩,⟨⟨Z484,(R Z5233 u60 60),Z484,Z484⟩,⟨Z1376,(R Z6236 u80 80),Z1376,Z1376⟩,⟨(R u76 Z2281 76),(R Z7294 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3469⟩,⟨⟨(R Z699 u80 80),(R Z5478 u56 56),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6496,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2542 121),Z7609,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z975,(R Z5812 u60 60),Z975,Z975⟩,⟨(R Z1922 u69 69),(R Z6886 u80 80),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z5039 u48 48) u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1210 96),Z6062,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7028 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u76 Z574 76),(R Z5320 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1396,(R Z6300 u80 80),Z1396,Z1396⟩,⟨Z2332,(R Z7348 u104 104),Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u7 Z725 7),(R Z5501 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6542,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7743 u104 104),Z2632,Z2632⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4679,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5844 u48 48) u56 56),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z1972 u104 104),Z6910,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5099 u56 56) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z6118,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z7078 u80 80),Z2220,Z2220⟩,Z3355⟩,⟨⟨Z599,(R Z5387 u56 56),Z599,Z599⟩,⟨(R u85 Z1475 85),Z6364,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u126 Z2391 126),(R Z7443 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩,⟨⟨(R u65 Z845 65),(R Z5575 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1753 100),Z6600,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,Z7839,Z2658,Z2658⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4154 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R Z5744 u56 56),Z910,Z910⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6678 u104 104),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u85 Z2749 85)⟩,⟨⟨Z289,Z4931,Z289,Z289⟩,⟨(R u85 Z1112 85),Z5968,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u71 Z2022 71),(R Z6939 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z462 u12 12),(R (R Z5184 u56 56) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1339,Z6196,Z1339,Z1339⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),Z7217,(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60)⟩,Z3425⟩,⟨⟨(R Z650 u69 69),Z5455,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u63 Z1568 63),Z6418,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7561,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R Z4307 u60 60),Z35,Z35⟩,⟨Z943,(R Z5784 u60 60),Z943,Z943⟩,⟨Z1897,Z6793,Z1897,Z1897⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z314 7),Z5007,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6014,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2121 121),Z6986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z514 u12 12),(R Z5275 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z6252,Z1381,Z1381⟩,⟨(R u76 Z2287 76),(R Z7299 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3473⟩,⟨⟨Z703,Z5484,Z703,Z703⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6508,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u121 Z2550 121),Z7620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4614 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5820 u48 48) u56 56),Z982,Z982⟩,⟨Z1928,Z6891,Z1928,Z1928⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z335 7),Z5047,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1223 96),Z6076,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2185,Z7055,Z2185,Z2185⟩,Z3317⟩,⟨⟨(R u76 Z581 76),Z5336,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1427 96),(R Z6316 u80 80),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,Z7370,Z2342,Z2342⟩,Z3550⟩,⟨⟨(R u71 Z748 71),Z5534,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z6552 u104 104),Z1729,Z1729⟩,⟨(R u116 Z2640 116),(R Z7798 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3780⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4703 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z5850 u48 48) u56 56) u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1976 u104 104),(R Z6917 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5113 u60 60) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6134,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z7087,Z2226,Z2226⟩,Z3373⟩,⟨⟨Z612,(R Z5395 u60 60),Z612,Z612⟩,⟨(R u85 Z1487 85),Z6374,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,(R (R Z7469 u80 80) u104 104),Z2401,Z2401⟩,Z3609⟩,⟨⟨(R u65 Z853 65),(R Z5582 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z6614,Z1763,Z1763⟩,(R u116 Z2694 116),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4179 u56 56) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z5754 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1859 100),Z6698,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u85 Z2758 85)⟩,⟨⟨(R Z294 u69 69),Z4946,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1128,Z5976,Z1128,Z1128⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6945 u80 80),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,(R (R (R Z5190 u56 56) u60 60) u84 84),Z472,Z472⟩,⟨Z1349,Z6208,Z1349,Z1349⟩,⟨(R u76 Z2272 76),Z7266,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3441⟩,⟨⟨Z654,Z5459,Z654,Z654⟩,⟨(R u96 Z1581 96),Z6426,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2507,Z7589,Z2507,Z2507⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5796 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z6807,Z1903,Z1903⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z319 71),(R Z5019 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z6030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z522 76),(R Z5294 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1387,Z6268,Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7306 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z710 7),(R Z5489 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z6516 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7629,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨Z87,(R Z4643 u60 60),Z87,Z87⟩,⟨(R u85 Z1051 85),(R Z5830 u60 60),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6895,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z339 7),(R Z5052 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z6092,Z1235,Z1235⟩,⟨Z2189,(R Z7063 u104 104),Z2189,Z2189⟩,Z3321⟩,⟨⟨(R u76 Z588 76),(R Z5370 u56 56),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1436 76),(R (R Z6332 u80 80) u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2347,(R Z7388 u104 104),Z2347,Z2347⟩,Z3568⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5547,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1739 100),Z6566,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 Z2646 116),(R Z7811 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4723 u56 56) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5857 u56 56),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6923,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5155 u60 60) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z6150 u104 104),Z1288,Z1288⟩,⟨Z2233,Z7096,Z2233,Z2233⟩,Z3380⟩,⟨⟨Z621,(R (R Z5401 u48 48) u60 60),Z621,Z621⟩,⟨(R u126 Z1533 126),(R Z6382 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2429,(R (R Z7482 u80 80) u104 104),Z2429,Z2429⟩,Z3633⟩,⟨⟨Z873,Z5717,Z873,Z873⟩,⟨(R Z1790 u36 36),(R Z6634 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 (R u100 Z2700 100) 116),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5732 u48 48),Z887,Z887⟩,⟨(R u100 Z1796 100),Z6644,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 (R Z2714 u84 84) 116)⟩,⟨⟨Z268,(R Z4911 u84 84),Z268,Z268⟩,⟨(R u85 Z1103 85),(R (R Z5866 u56 56) u60 60),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1995 7),Z6928,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5170 u60 60) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6174 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2238,Z7151,Z2238,Z2238⟩,Z3388⟩,⟨⟨Z635,(R Z5410 u60 60),Z635,Z635⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6398,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2449,Z7516,Z2449,Z2449⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5768 u48 48),Z924,Z924⟩,⟨Z1873,(R Z6716 u80 80),Z1873,Z1873⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z302 7),(R Z4959 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6953,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z480 76),(R Z5205 u56 56),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1372,Z6222,Z1372,Z1372⟩,⟨(R u76 Z2278 76),Z7280,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3451⟩,⟨⟨Z685,(R Z5471 u60 60),Z685,Z685⟩,⟨(R Z1605 u127 127),Z6438,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),Z7594,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4543 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5805 u60 60),Z971,Z971⟩,⟨(R Z1919 u69 69),Z6878,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2854⟩,⟨⟨(R u71 Z328 71),(R Z5036 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6046,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7024,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z531,(R Z5305 u60 60),Z531,Z531⟩,⟨Z1392,Z6292,Z1392,Z1392⟩,⟨Z2323,Z7326,Z2323,Z2323⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z5497 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7726 u104 104),Z2611,Z2611⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4663 u48 48) u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1060 85),(R Z5839 u48 48),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1968,Z6901,Z1968,Z1968⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),(R Z5083 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R Z6112 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z7073 u80 80),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u76 Z596 76),(R Z5383 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z6358,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z7417 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R Z5568 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R Z6584 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2652,(R Z7826 u104 104),Z2652,Z2652⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4123 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R (R Z5736 u48 48) u60 60),Z907,Z907⟩,⟨(R u100 Z1846 100),Z6664,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨⟨Z284,(R (R Z4918 u56 56) u84 84),Z284,Z284⟩,⟨(R u85 Z1108 85),Z5958,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u71 Z2018 71),(R Z6936 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z459,(R (R (R Z5175 u48 48) u56 56) u84 84),Z459,Z459⟩,⟨Z1331,Z6184,Z1331,Z1331⟩,⟨Z2242,Z7187,Z2242,Z2242⟩,Z3417⟩,⟨⟨(R Z646 u69 69),Z5427,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R Z2453 u127 127),Z7528,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5777 u60 60),Z940,Z940⟩,⟨Z1888,Z6735,Z1888,Z1888⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z309 7),(R Z4977 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z6008,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6965,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z486,(R Z5261 u48 48),Z486,Z486⟩,⟨Z1377,Z6238,Z1377,Z1377⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7296 u80 80),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3470⟩,⟨⟨(R Z700 u80 80),(R Z5479 u60 60),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6500,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u121 Z2544 121),Z7611,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4579 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5814 u56 56) u60 60),Z976,Z976⟩,⟨(R Z1923 u69 69),Z6887,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2874⟩,⟨⟨(R u71 Z332 71),(R (R Z5040 u48 48) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z6064,Z1212,Z1212⟩,⟨Z2173,(R Z7030 u104 104),Z2173,Z2173⟩,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u76 Z575 76),(R Z5324 u56 56),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1421 96),(R Z6308 u80 80),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2334,Z7349,Z2334,Z2334⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R Z5503 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z6544,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),Z7751,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4683 u56 56),Z141,Z141⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5845 u48 48) u60 60),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1973 u104 104),Z6911,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5100 u60 60) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1271 121),Z6120,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z7082,Z2221,Z2221⟩,Z3357⟩,⟨⟨Z603,(R Z5388 u60 60),Z603,Z603⟩,⟨(R u85 Z1481 85),Z6366,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u126 Z2393 126),(R Z7462 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩,⟨⟨(R u65 Z847 65),(R Z5578 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z6602,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,(R Z7845 u104 104),Z2659,Z2659⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4162 u48 48) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R Z5745 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1853 100),(R Z6680 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u85 Z2752 85)⟩,⟨⟨Z290,(R Z4935 u60 60),Z290,Z290⟩,⟨Z1113,(R Z5970 u80 80),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R Z6940 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z467 76),(R (R Z5185 u60 60) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1340,Z6200,Z1340,Z1340⟩,⟨Z2269,(R Z7243 u104 104),Z2269,Z2269⟩,Z3427⟩,⟨⟨(R Z651 u69 69),Z5456,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u63 Z1571 63),Z6420,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7578,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,(R (R Z5786 u56 56) u60 60),Z956,Z956⟩,⟨Z1899,Z6795,Z1899,Z1899⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z315 7),(R Z5010 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6018,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2123 121),Z6993,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z515 u12 12),(R Z5283 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z6256,Z1384,Z1384⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7300 u80 80),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3475⟩,⟨⟨(R Z704 u80 80),(R Z5485 u56 56),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1659,Z6510,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z7622,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4623 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,(R (R Z5821 u48 48) u60 60),Z984,Z984⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z336 7),(R Z5048 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z6078,Z1224,Z1224⟩,⟨Z2186,Z7058,Z2186,Z2186⟩,Z3318⟩,⟨⟨(R u76 Z582 76),(R Z5338 u60 60),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1430 76),(R Z6318 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,Z7376,Z2344,Z2344⟩,Z3551⟩,⟨⟨(R u71 Z749 71),Z5537,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z6554,Z1732,Z1732⟩,⟨(R u116 Z2643 116),Z7802,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4711 u56 56),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,Z5853,Z1076,Z1076⟩,⟨Z1977,Z6918,Z1977,Z1977⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5145 u56 56) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6136,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z7088,Z2228,Z2228⟩,Z3375⟩,⟨⟨Z615,(R Z5397 u48 48),Z615,Z615⟩,⟨(R u85 Z1490 85),Z6376,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u63 Z2413 63),(R (R Z7474 u80 80) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5584 u56 56) u60 60),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,(R u116 (R u100 Z2695 100) 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4183 u60 60) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,Z5756,Z915,Z915⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6700,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u85 Z2761 85)⟩,⟨⟨(R Z295 u69 69),Z4947,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1129,Z5978,Z1129,Z1129⟩,⟨(R (R Z2054 u48 48) u56 56),Z6946,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u121 Z3046 121)⟩,⟨⟨Z476,Z5197,Z476,Z476⟩,⟨Z1358,Z6212,Z1358,Z1358⟩,⟨(R u100 Z2273 100),(R Z7267 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3443⟩,⟨⟨Z657,Z5460,Z657,Z657⟩,⟨(R u96 Z1582 96),Z6428,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2509 57),Z7590,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4411 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5797 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z6808,Z1905,Z1905⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z320 71),Z5024,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z6032,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z7000,Z2131,Z2131⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z523 76),(R (R Z5295 u48 48) u56 56),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1388,Z6272,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z7310,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u7 Z713 7),(R Z5490 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6518,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7631,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4650 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1053 85),(R Z5832 u56 56),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1955,(R Z6896 u104 104),Z1955,Z1955⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5054 u56 56) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z6100,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z7064,Z2194,Z2194⟩,Z3322⟩,⟨⟨(R u76 Z592 76),(R Z5371 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z6340 u80 80),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2377 126),(R Z7391 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5548 u56 56),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u100 Z1740 100),Z6568,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2647 116),Z7814,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1099 u21 21) u54 54),(R Z5858 u60 60),(R (R Z1099 u21 21) u54 54),(R (R Z1099 u21 21) u54 54)⟩,⟨(R u7 Z1987 7),Z6924,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5162 u56 56) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z6154,Z1302,Z1302⟩,⟨Z2234,Z7097,Z2234,Z2234⟩,Z3382⟩,⟨⟨Z625,(R Z5405 u56 56),Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z6384 u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,Z7490,Z2432,Z2432⟩,Z3635⟩,⟨⟨Z875,Z5719,Z875,Z875⟩,⟨Z1791,(R Z6636 u104 104),Z1791,Z1791⟩,(R u116 Z2703 116),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5733 u48 48),Z895,Z895⟩,⟨(R u100 Z1799 100),Z6652,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2719⟩,⟨⟨Z269,(R Z4913 u84 84),Z269,Z269⟩,⟨(R u85 Z1105 85),(R (R Z5869 u56 56) u60 60),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1996 7),Z6931,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5172 u48 48) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6176 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2239,(R Z7158 u104 104),Z2239,Z2239⟩,Z3390⟩,⟨⟨Z637,(R Z5412 u56 56),Z637,Z637⟩,⟨(R u126 Z1544 126),Z6400,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2450 u127 127),Z7522,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z5770 u48 48),Z926,Z926⟩,⟨Z1876,Z6732,Z1876,Z1876⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z304 7),(R Z4963 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z481 76),(R Z5206 u60 60),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z6224,Z1373,Z1373⟩,⟨(R u100 Z2279 100),(R Z7286 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3456⟩,⟨⟨Z686,Z5473,Z686,Z686⟩,⟨(R u96 Z1634 96),Z6440,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2538 121),Z7596,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4547 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R Z5808 u56 56),Z972,Z972⟩,⟨(R Z1920 u69 69),Z6884,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2855⟩,⟨⟨(R u71 Z329 71),(R Z5037 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6048,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7026,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u63 Z3217 63) 64)⟩,⟨⟨Z535,(R Z5308 u60 60),Z535,Z535⟩,⟨Z1393,(R Z6294 u80 80),Z1393,Z1393⟩,⟨Z2325,Z7329,Z2325,Z2325⟩,Z3533⟩,⟨⟨(R u7 Z722 7),Z5499,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6536,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7729,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4666 u48 48) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1064 85),(R (R Z5840 u48 48) u56 56),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1969,(R Z6902 u80 80),Z1969,Z1969⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5086 u60 60) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z6114,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2209,(R Z7074 u80 80),Z2209,Z2209⟩,Z3352⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5385,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z6360,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R (R Z7418 u80 80) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R Z5569 u48 48) u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1751 100),Z6586,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2655,Z7829,Z2655,Z2655⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4127 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z5738,Z908,Z908⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6672,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨⟨Z287,(R (R Z4919 u60 60) u84 84),Z287,Z287⟩,⟨(R u85 Z1109 85),Z5962,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u71 Z2019 71),(R Z6937 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3018⟩,⟨⟨Z460,(R (R (R Z5176 u48 48) u60 60) u84 84),Z460,Z460⟩,⟨Z1336,Z6192,Z1336,Z1336⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z7197 u80 80) u104 104),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3422⟩,⟨⟨(R Z647 u69 69),(R Z5428 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1564,Z6412,Z1564,Z1564⟩,⟨Z2481,Z7533,Z2481,Z2481⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4299,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5780 u56 56),Z941,Z941⟩,⟨Z1893,Z6737,Z1893,Z1893⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z310 7),Z5004,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R Z6010 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z491,(R Z5266 u60 60),Z491,Z491⟩,⟨Z1378,Z6240,Z1378,Z1378⟩,⟨(R u76 Z2284 76),(R Z7297 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3471⟩,⟨⟨(R Z701 u80 80),(R Z5481 u48 48),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6502,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 Z2547 121),Z7615,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4583 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,(R Z5817 u48 48),Z978,Z978⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5042,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u96 Z1217 96),Z6068,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2180,Z7033,Z2180,Z2180⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z576 76),(R Z5325 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1423 76),(R Z6310 u80 80),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2336,(R Z7357 u104 104),Z2336,Z2336⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R Z5504 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z6548,Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R Z7754 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4687 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5847 u48 48) u56 56),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1974 u104 104),(R Z6912 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2953 121)⟩,⟨⟨Z387,(R (R Z5108 u48 48) u84 84),Z387,Z387⟩,⟨(R u121 Z1274 121),Z6126,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z7084,Z2222,Z2222⟩,Z3359⟩,⟨⟨Z606,(R Z5390 u48 48),Z606,Z606⟩,⟨(R u85 Z1484 85),Z6368,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 Z2394 126),(R (R Z7463 u80 80) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5579 u60 60),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1755,Z6606,Z1755,Z1755⟩,⟨Z2665,(R Z7847 u104 104),Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4167 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R Z5748 u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6688 u104 104),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u85 Z2755 85)⟩,⟨⟨Z291,Z4942,Z291,Z291⟩,⟨Z1114,(R Z5972 u80 80),Z1114,Z1114⟩,⟨(R Z2024 u104 104),(R (R Z6941 u80 80) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5187 u56 56) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,⟨(R u100 Z2270 100),Z7254,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3428⟩,⟨⟨Z652,(R Z5457 u48 48),Z652,Z652⟩,⟨(R Z1574 u32 32),Z6422,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7582,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5789 u48 48),Z958,Z958⟩,⟨Z1900,Z6796,Z1900,Z1900⟩,Z2821⟩,⟨⟨(R u7 Z316 7),(R Z5014 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6020,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2125 121),Z6995,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z518 u12 12),(R Z5290 u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1385,Z6260,Z1385,Z1385⟩,⟨Z2295,(R (R Z7302 u80 80) u104 104),Z2295,Z2295⟩,Z3495⟩,⟨⟨Z705,(R Z5486 u60 60),Z705,Z705⟩,⟨(R u1 Z1663 1),Z6512,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7624 u104 104),Z2560,Z2560⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z987,(R Z5826 u60 60),Z987,Z987⟩,⟨Z1937,Z6893,Z1937,Z1937⟩,Z2908⟩,⟨⟨(R u7 Z337 7),(R Z5049 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1228 96),Z6080,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2187,Z7059,Z2187,Z2187⟩,Z3319⟩,⟨⟨(R u76 Z586 76),(R Z5366 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z6324 u80 80),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2345,Z7377,Z2345,Z2345⟩,Z3563⟩,⟨⟨(R u71 Z751 71),Z5538,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u36 36),Z6558,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2644 116),Z7804,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4715 u60 60),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1088,(R Z5854 u56 56),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5146 u60 60) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z7089,Z2230,Z2230⟩,Z3376⟩,⟨⟨Z618,(R Z5399 u48 48),Z618,Z618⟩,⟨Z1496,Z6378,Z1496,Z1496⟩,⟨(R Z2423 u48 48),(R Z7478 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3620⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5710 u48 48),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1787 u36 36),Z6628,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u116 Z2697 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R Z5759 u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6708,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u85 Z2764 85)⟩,⟨⟨(R Z296 u69 69),(R Z4949 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),Z5980,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z6949,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z477 76),(R Z5201 u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1363,(R Z6214 u104 104),Z1363,Z1363⟩,⟨Z2274,Z7272,Z2274,Z2274⟩,Z3445⟩,⟨⟨Z663,(R Z5461 u56 56),Z663,Z663⟩,⟨(R u96 Z1584 96),(R Z6430 u104 104),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2512 57),Z7591,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4415 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5798 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1909,Z6812,Z1909,Z1909⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z321 71),(R Z5027 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z6036,Z1182,Z1182⟩,⟨Z2136,Z7003,Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z5296 u48 48) u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1389,(R Z6276 u104 104),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),Z7312,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u7 Z714 7),(R (R Z5491 u48 48) u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7713 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4651 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1054 85),(R Z5833 u60 60),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5066 u48 48) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z6104,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z7068 u80 80),Z2196,Z2196⟩,Z3324⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5375 u48 48),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1447,(R Z6348 u80 80),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z7401 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R Z5549 u60 60),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R u100 Z1741 100),Z6572,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2648 116),(R Z7818 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4905 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R Z5860 u56 56) u60 60),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6925,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5163 u60 60) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6158,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2235,Z7101,Z2235,Z2235⟩,Z3384⟩,⟨⟨Z628,(R Z5406 u60 60),Z628,Z628⟩,⟨(R u126 Z1536 126),Z6386,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2434,Z7491,Z2434,Z2434⟩,Z3637⟩,⟨⟨Z877,(R Z5723 u60 60),Z877,Z877⟩,⟨(R u100 Z1792 100),Z6638,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 (R u100 Z2704 100) 116),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5734 u48 48),Z897,Z897⟩,⟨Z1805,(R Z6654 u104 104),Z1805,Z1805⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z270,(R (R Z4914 u48 48) u84 84),Z270,Z270⟩,⟨(R u85 Z1106 85),Z5954,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u7 Z1997 7),(R Z6932 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z436,(R (R Z5173 u48 48) u84 84),Z436,Z436⟩,⟨Z1322,Z6178,Z1322,Z1322⟩,⟨Z2240,Z7162,Z2240,Z2240⟩,Z3413⟩,⟨⟨Z641,(R Z5413 u60 60),Z641,Z641⟩,⟨(R u126 Z1545 126),Z6406,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2451 u127 127),Z7523,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4243 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z5771 u48 48) u56 56),Z935,Z935⟩,⟨Z1877,(R Z6733 u80 80),Z1877,Z1877⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z305 7),(R Z4964 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z6002,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6961,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u76 Z482 76),(R Z5220 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨Z2280,(R Z7293 u80 80),Z2280,Z2280⟩,Z3458⟩,⟨⟨Z695,Z5477,Z695,Z695⟩,⟨(R u96 Z1637 96),Z6448,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2541 121),Z7599,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4563 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5809 u60 60),Z973,Z973⟩,⟨(R Z1921 u69 69),Z6885,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z5038 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6052,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7027 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z545,(R (R Z5310 u56 56) u60 60),Z545,Z545⟩,⟨Z1394,(R Z6296 u80 80),Z1394,Z1394⟩,⟨Z2330,Z7346,Z2330,Z2330⟩,Z3534⟩,⟨⟨(R u7 Z723 7),(R Z5500 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6538,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z7742,Z2629,Z2629⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4667 u48 48) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1067 85),(R (R Z5841 u48 48) u60 60),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1971 u104 104),Z6909,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5095 u48 48) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z6116,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R (R Z7077 u80 80) u104 104),Z2216,Z2216⟩,Z3353⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5386,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1473 u21 21) u61 61),Z6362,(R (R Z1473 u21 21) u61 61),(R (R Z1473 u21 21) u61 61)⟩,⟨(R u126 Z2390 126),(R Z7437 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3593⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5570 u48 48) u60 60),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u100 Z1752 100),Z6592,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2656,(R Z7836 u104 104),Z2656,Z2656⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4131 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5741 u60 60),Z909,Z909⟩,⟨(R u100 Z1848 100),(R Z6674 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2745 u21 21) u61 61)⟩,⟨⟨Z288,Z4921,Z288,Z288⟩,⟨(R u85 Z1110 85),Z5964,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u71 Z2021 71),(R Z6938 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z461 u12 12),(R (R Z5181 u60 60) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1337,Z6194,Z1337,Z1337⟩,⟨(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R Z7201 u80 80),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60)⟩,Z3424⟩,⟨⟨(R Z649 u69 69),(R Z5429 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u63 Z1566 63),Z6416,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7556,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4303 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,(R Z5781 u60 60),Z942,Z942⟩,⟨Z1894,(R Z6764 u80 80),Z1894,Z1894⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z312 7),(R Z5005 u48 48),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z6012 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6985,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z493,(R Z5270 u48 48),Z493,Z493⟩,⟨Z1379,Z6244,Z1379,Z1379⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7298 u80 80),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3472⟩,⟨⟨(R Z702 u80 80),Z5483,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6506,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 Z2548 121),Z7617,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R Z5819 u48 48),Z981,Z981⟩,⟨Z1925,Z6890,Z1925,Z1925⟩,(R Z2876 u127 127)⟩,⟨⟨Z334,(R Z5045 u60 60),Z334,Z334⟩,⟨(R u96 Z1222 96),Z6070,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2183,Z7054,Z2183,Z2183⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u76 Z580 76),(R Z5333 u48 48),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z6312 u80 80),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2339,Z7359,Z2339,Z2339⟩,Z3548⟩,⟨⟨(R u71 Z746 71),(R (R Z5506 u56 56) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z6550 u104 104),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z7763,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4699 u56 56),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5848 u48 48) u60 60),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1975,Z6914,Z1975,Z1975⟩,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5112 u56 56) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6128,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z7085,Z2224,Z2224⟩,Z3372⟩,⟨⟨Z609,Z5393,Z609,Z609⟩,⟨Z1485,Z6370,Z1485,Z1485⟩,⟨Z2396,(R Z7467 u80 80),Z2396,Z2396⟩,Z3606⟩,⟨⟨(R u65 Z851 65),(R Z5581 u56 56),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z6610 u104 104),Z1758,Z1758⟩,(R u116 Z2693 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4171 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5750 u56 56) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6690,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2757⟩,⟨⟨Z293,(R Z4945 u48 48),Z293,Z293⟩,⟨Z1121,Z5974,Z1121,Z1121⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6942 u80 80),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z470 76),(R (R Z5188 u60 60) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1346,Z6206,Z1346,Z1346⟩,⟨Z2271,Z7265,Z2271,Z2271⟩,Z3430⟩,⟨⟨Z653,Z5458,Z653,Z653⟩,⟨(R u96 Z1580 96),Z6424,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7588,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4363 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5794 u60 60),Z961,Z961⟩,⟨Z1902,Z6800,Z1902,Z1902⟩,Z2825⟩,⟨⟨(R u7 Z317 7),(R Z5018 u56 56),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z6028,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6996 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z519,(R Z5292 u48 48),Z519,Z519⟩,⟨Z1386,Z6262,Z1386,Z1386⟩,⟨Z2310,(R Z7303 u80 80),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u7 Z707 7),(R Z5488 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z6514 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7627,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4639 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1050 85),(R Z5829 u56 56),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6894,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z338 7),(R Z5051 u56 56),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1231 u84 84),(R Z6084 u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2188,Z7060,Z2188,Z2188⟩,Z3320⟩,⟨⟨(R u76 Z587 76),Z5368,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1433 96),(R Z6328 u80 80),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2346,Z7382,Z2346,Z2346⟩,Z3566⟩,⟨⟨(R Z754 u80 80),(R Z5540 u60 60),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1735 u36 36),Z6560,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2645 116),(R Z7808 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4722 u56 56) u60 60),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5855 u60 60),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u7 Z1984 7),Z6922,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5154 u56 56) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,Z6142,Z1282,Z1282⟩,⟨Z2232,(R Z7090 u104 104),Z2232,Z2232⟩,Z3378⟩,⟨⟨Z620,(R (R Z5400 u48 48) u56 56),Z620,Z620⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6380,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2428,(R (R Z7480 u80 80) u104 104),Z2428,Z2428⟩,Z3632⟩,⟨⟨Z864,(R Z5715 u60 60),Z864,Z864⟩,⟨(R Z1788 u36 36),Z6632,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 (R u100 Z2698 100) 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z5765 u56 56),Z919,Z919⟩,⟨(R (R u100 Z1866 100) u104 104),Z6713,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2766⟩,⟨⟨(R Z297 u69 69),(R Z4950 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),Z5986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),Z6951,(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z478 76),Z5202,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1369,(R Z6216 u104 104),Z1369,Z1369⟩,⟨(R u76 Z2275 76),(R Z7273 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5462 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1585 96),(R Z6432 u104 104),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2518 57),(R Z7592 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5799 u48 48) u56 56),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,Z6829,Z1911,Z1911⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z322 71),Z5031,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),Z6040,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R Z7017 u104 104),Z2145,Z2145⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z526 76),(R Z5301 u60 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1390,Z6280,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z7314,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3527⟩,⟨⟨(R u7 Z716 7),(R (R Z5492 u48 48) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7717,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4659 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1056 85),(R (R Z5835 u56 56) u60 60),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1959,Z6898,Z1959,Z1959⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5071 u60 60) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),Z6108,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z7069 u80 80),Z2198,Z2198⟩,Z3326⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5379 u56 56),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z6350,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z7405 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z5551,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1746,Z6576,Z1746,Z1746⟩,⟨(R u116 Z2649 116),Z7822,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3801⟩⟩,⟨⟨⟨Z247,(R Z4907 u84 84),Z247,Z247⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5863 u56 56),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6926,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5165 u48 48) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6168,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2236,Z7137,Z2236,Z2236⟩,Z3385⟩,⟨⟨Z629,Z5408,Z629,Z629⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6390,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2438,Z7495,Z2438,Z2438⟩,Z3641⟩,⟨⟨Z879,(R Z5725 u48 48),Z879,Z879⟩,⟨(R u100 Z1793 100),Z6640,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 (R u100 Z2706 100) 116),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32169 ok32169)
