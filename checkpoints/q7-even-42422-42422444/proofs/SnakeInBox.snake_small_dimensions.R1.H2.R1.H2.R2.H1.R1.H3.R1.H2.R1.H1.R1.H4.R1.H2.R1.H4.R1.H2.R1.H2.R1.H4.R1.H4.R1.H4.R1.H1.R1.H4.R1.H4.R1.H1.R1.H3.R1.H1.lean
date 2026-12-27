import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s33236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 954863184614424630) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 1103483073842315286) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 828750302298963988) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017446539126980612) (lf 7896125281440327368728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 109957605818432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 1103503965503078436) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783959) (lf 909815095994433562) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777027746147745798) (lf 963856090218020892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957927) (lf 8486529206778466173004) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1130512371275055172) (lf 16577650887) (lf 16577650887)) (node (lf 3244303) (lf 999890383721447462) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 8043618184630142189620) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325179) (lf 137999447818248) (lf 17114325179) (lf 17114325179)) (node (lf 15504007363) (lf 7674737322161552801800) (lf 15504007363) (lf 15504007363)) (lf 3178821))) (node (node (node (lf 106663500726404) (lf 3539321) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416491657) (lf 8634112154473037873206) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 137999447965722) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 936836693490270230) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957261) (lf 981868289704280088) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 116556286296128) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731143) (lf 1130534359494672422) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 882806692772347960) (lf 2007261) (lf 2007261))) (node (node (lf 31337759301641) (lf 8633886968994110799916) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1053958869091172436) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297154224275530) (lf 1130525565817438282) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 7674755362948341383224) (lf 3277083) (lf 3277083))) (node (node (lf 1269911) (lf 8633995059783214399540) (lf 1269911) (lf 1269911)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 702645112806801432) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 7896107285733515526202) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 134701315784742) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 8781415873493153955862) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 810733701276532764) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 139646433230912) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1103490772168654896) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443547838) (lf 6789149506826970382372) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6789122479188201341064) (lf 94564442964012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 8634103167064992415834) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 720657313366704136) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 936857581124190278) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 1035926878395613236) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 1130493675819008012) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 738678309214519308) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135))) (node (node (node (lf 9740205138888510980100) (lf 9371765728147973521432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8486484160886587736122) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 138002669240400) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 918820090991345692) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 9371927884122838220872) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1103503966845255736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 936838889426518052) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1144008871808598060) (lf 14698111123) (lf 14698111123)) (node (lf 12685058205) (lf 139646433427552) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 6789149491433807593480) (lf 14967070935) (lf 14967070935)) (lf 3522869)) (node (node (lf 15369281699) (lf 963870381587300406) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 134700913033236) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 6789149493632830849036) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 963870383869182006) (lf 12282290339) (lf 12282290339)) (node (lf 126458200129735) (lf 1130511268676403222) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676941) (lf 936836693356052500) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 8633995044390051610648) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 954875276826345536) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1130496976098770982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 7231889373497756303386) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 85769960816668) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 9371999943915899535436) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 1130525565414785092) (lf 14430150857) (lf 14430150857)) (node (lf 3195157) (lf 7453367404769078444074) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 918833285130879028) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592305) (lf 1130494775062216712) (lf 4362592305) (lf 4362592305)) (node (lf 8634112179769926238370) (lf 1071931485487693832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 9371999931821271629878) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512069) (lf 1130500273828397082) (lf 13490512069) (lf 13490512069)) (node (lf 16040960209) (lf 7674584207470803320854) (lf 16040960209) (lf 16040960209))) (node (node (lf 1204243) (lf 1026904285978066968) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1035945568885194816) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 1130507971483648042) (lf 44535388905489) (lf 44535388905489)) (node (lf 1810621) (lf 101165808025656) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462613) (lf 8043600165833586163756) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 9371927891819419615318) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350219) (lf 1130534361910591562) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 1071957873766760504) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 8634031088580233429044) (lf 1826967) (lf 1826967)) (node (lf 15235375299) (lf 1130525561388253192) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 8781316788803793485836) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 6715425574329711493144) (lf 13221666949) (lf 13221666949)) (node (lf 128654404575394) (lf 9371846811632964010042) (lf 128654404575394) (lf 128654404575394)) (node (lf 99740291179273090748661770) (lf 138000521756720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 7674638250666331865110) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 819740898383806492) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 1144039658134208576) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1103503966308384816) (lf 14430134467) (lf 14430134467)) (node (lf 1040481) (lf 7231889378995314442276) (lf 1040481) (lf 1040481))) (node (node (lf 50031738707987) (lf 1144008871808335916) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 1035947769116541018) (lf 103916399648923) (lf 103916399648923)) (node (lf 995415378645057692) (lf 7231817306008113594376) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3440941) (lf 936859780147445834) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 837769590544482358) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 828750301762093068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755))) (node (node (node (lf 110511187370117) (lf 9371783742546483036184) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 1053944574500405306) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 16845635688) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007269) (lf 909809595080851478) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 1026906483658850332) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1026930674257133640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1103489673596534846) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 7231952430489609371686) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 9371999926323713490988) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 9371999957110039068772) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 6494019600652427411464) (lf 6510338129) (lf 6510338129)) (lf 3391803)) (node (node (lf 11611185285) (lf 1035927976698970166) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 1103483073708097556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245323) (lf 7231952416195958210572) (lf 131407546245323) (lf 131407546245323)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 981884782378696758) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 1130514567211335702) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 7674674278363839266836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112161730035853) (lf 9371900836136794882072) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449468971) (lf 112158239719488) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1103486373450989606) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 909811794104107034) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 8634112140179386712092) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 981901275053113428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14363033800) (lf 1130514570432561222) (lf 14363033800) (lf 14363033800)) (node (lf 3277079) (lf 855785091249979448) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939732) (lf 98962489475124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1103483072902791176) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 6051198665889813790732) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 6442975239) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 963872580610555962) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1130512368456482842) (lf 13490512009) (lf 13490512009)) (node (lf 15973843152) (lf 7674593214670058078230) (lf 15973843152) (lf 15973843152))) (node (node (lf 10134659219) (lf 774704902110019612) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1026940568519524416) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 1130517867088445482) (lf 14027432137) (lf 14027432137)) (node (lf 8523735103) (lf 936856485370658884) (lf 8523735103) (lf 8523735103))) (node (node (lf 12416393367) (lf 7379535393577343860780) (lf 12416393367) (lf 12416393367)) (node (lf 66524816023577) (lf 117655798022230) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 1103512764549021776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941))) (node (node (lf 10805805208) (lf 981883682867068980) (lf 10805805208) (lf 10805805208)) (node (lf 46734412161093) (lf 1103463281961631756) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 7453160222693544607756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829))) (node (node (node (lf 188423) (lf 810731502253277208) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 954865382027067450) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 138001461280830) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007219) (lf 828744801788035094) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 819740902141902876) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387139475112755220) (lf 1144042956669141056) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 1130534360165761072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 794689) (lf 7010555471708161441828) (lf 794689) (lf 794689))) (node (node (lf 10404369013426299748362) (lf 954857685445673004) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227824150620029082) (lf 1144034160576233562) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 828750301493657608) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 1351717) (lf 837769592691966006) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1130512367516958732) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 909815095054909452) (lf 66527500738633) (lf 66527500738633)) (lf 3277151))) (node (node (node (lf 106507) (lf 83569326686232) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 9371972912422530613306) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1130496975964553252) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 1071939182069088278) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822122132367603810436) (lf 900805695434719260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638441930775) (lf 8634031101774372962380) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248672326) (lf 1130514569895690302) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 8191183122324250886182) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 7822239241346715402292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1103458883646619656) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 7674674271766769500168) (lf 6778806339) (lf 6778806339)) (lf 3522875)) (node (node (lf 15369281669) (lf 900819987475267638) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 1130488178931875862) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 7674737324360576057356) (lf 129207851638955) (lf 129207851638955)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 100063611977782) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 134700241584150) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 7453178242589612261398) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 8486466127796380549144) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 116554675683392) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1130514568285077542) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 891803996422455334) (lf 2056429) (lf 2056429))) (node (node (lf 963870386017198226) (lf 9371999917527620468764) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 1144030862041153620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14228717720) (lf 138001997692998) (lf 14228717720) (lf 14228717720)) (node (lf 3522841) (lf 882806689014251576) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 1144013269854847028) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 1103489669972656136) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 6789068428839538032652) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 112158239719431) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1035930175722225722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399305) (lf 137999044902938) (lf 14027399305) (lf 14027399305)) (node (lf 15839396016) (lf 7305676347593705472022) (lf 15839396016) (lf 15839396016))) (node (node (lf 10403111059) (lf 774704905868115996) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 125351037239360) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1103483075587145776) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 108862389420102) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349897) (lf 837764096744439852) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 1053959968602800214) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 138004682096744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 7674755370644922777670) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 1144013269855109172) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128261) (lf 1130488178260787212) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941383) (lf 720660612170072076) (lf 135805726941383) (lf 135805726941383)) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 6863008534118911098904) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055082509) (lf 963872582892437562) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491853515) (lf 138001998151750) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 8043618171436002656284) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995749) (lf 954873080219074632) (lf 103915996995749) (lf 103915996995749)) (node (lf 186922681647124) (lf 1103490772705525816) (lf 186922681647124) (lf 186922681647124)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 8412697176895033917484) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 1053968763756265568) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 936836692550746120) (lf 69825364451407) (lf 69825364451407)) (lf 3391797)) (node (node (lf 10773348923200854310916) (lf 837769594302578742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 1130525561656688652) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843598295112) (lf 6272631652368769122316) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391845))) (node (node (node (lf 1155085) (lf 83570937298968) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1053944575440011322) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1130504672546062372) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 828750302701617178) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309060) (lf 8412670146501176623132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65425170161687) (lf 9371927886321861476428) (lf 65425170161687) (lf 65425170161687)) (node (lf 14430134471) (lf 134702925938750) (lf 14430134471) (lf 14430134471)) (node (lf 3293453) (lf 7453376409769309945894) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 8412535051706494795828) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923899950) (lf 1130485978969063432) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15772459235) (lf 855758702970912776) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 125906229436549) (lf 918834387595395126) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1130494776001740822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224435015574619766954) (lf 693635713455046676) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 8043744286519220420662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117661167575234) (lf 1130504671606538262) (lf 117661167575234) (lf 117661167575234)) (node (lf 1941733) (lf 855771900063236116) (lf 1941733) (lf 1941733))) (node (node (lf 95118293049477) (lf 8043699234030272217112) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1026930672914726976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1130525563267301412) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783927) (lf 87971265839130) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044238889312262) (lf 981870488727535644) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107957911) (lf 1026932873280389196) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 1130514570298343492) (lf 14430036119) (lf 14430036119)) (node (lf 3260687) (lf 7305739408983605051434) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 837768493180338228) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325175) (lf 1103472077786349576) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 891787499989942280) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 1035927977907241014) (lf 12416589961) (lf 12416589961)) (node (lf 12101532530700077023300) (lf 1130493676758532122) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718439) (lf 1071944682311630870) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473609) (lf 9371927857734559154200) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381414416) (lf 1144030862041055296) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7449862223) (lf 1103478677137915946) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 891813892027105336) (lf 2007229) (lf 2007229))) (node (node (lf 31337759285257) (lf 810742498980167724) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 8412697199984778100822) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275482) (lf 134703731245130) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 8781560007372927746104) (lf 3293467) (lf 3293467))) (node (node (lf 1564827) (lf 918833288083767348) (lf 1564827) (lf 1564827)) (node (lf 14161600707) (lf 1130514566271811592) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482311) (lf 7674512144379207122956) (lf 57731273482311) (lf 57731273482311)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 774702703086764056) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 8043681238323460374586) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979639883) (lf 137999850668070) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7231916392896497319958) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1035953265466703936) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 1148555359906676926) (lf 6494019616045590200356) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269787) (lf 1035922479140831276) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1026940569861783642) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 6789068426640514777096) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 8781587036667273412678) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 1053941276905127988) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 1103475376589717516) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071983720075411622) (lf 747685508469276684) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359067))) (node (node (node (lf 9740205143286557491204) (lf 837753097870065688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915728511147) (lf 8634058113476532584506) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 134705073881182) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 8781541974282720559126) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 954848888547180572) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 1026930672914923592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 1130525564609478712) (lf 14832804037) (lf 14832804037)) (node (lf 3449251) (lf 6789167522324991524902) (lf 3449251) (lf 3449251))) (node (node (lf 14698373275) (lf 1026915281094344748) (lf 14698373275) (lf 14698373275)) (node (lf 12684992669) (lf 1035953266674679908) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 7305658325498614562824) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 125905692565667) (lf 981884780365217846) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 137999447916564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545428901930) (lf 747674510937079820) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 9371909859828724056118) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121538) (lf 1103490770423824406) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676909) (lf 6789149498030877360148) (lf 15906676909) (lf 15906676909))) (node (node (lf 94568470126724) (lf 918817894920978456) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 112156629106752) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 1130500274633703462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144050110474928310) (lf 765696606027989018) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12282175639) (lf 1144000075715575836) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 1144026463994839116) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150809) (lf 134703328591940) (lf 14430150809) (lf 14430150809)) (node (lf 3162391) (lf 7453376411968333201450) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 954862082686713908) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047669808) (lf 1130496974085505032) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 837764092583575559) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 1144014369366933558) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 1130504671874973722) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 8781388851895389683734) (lf 16040960177) (lf 16040960177))) (node (node (lf 1543675923) (lf 1035911485232824344) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1053959967663112256) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1130511270018580522) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1126034063100707004) (lf 891817190561988670) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10268893333) (lf 819749698234925100) (lf 10268893333) (lf 10268893333)) (node (lf 35737953542169) (lf 1026938369496318038) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 1130525566220091472) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 7305793463174249873470) (lf 3522845) (lf 3522845))) (node (node (lf 1827007) (lf 954862085102796852) (lf 1827007) (lf 1827007)) (node (lf 8338874188302428700867) (lf 134699302060040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 720658413146783756) (lf 56631493189671) (lf 56631493189671)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 6862999526919656341528) (lf 13221798021) (lf 13221798021)) (node (lf 128655344107691) (lf 8043699252721969889338) (lf 128655344107691) (lf 128655344107691)) (node (lf 99740291233317385788735498) (lf 134702523744312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 792716004769005590) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 7822239228152575868956) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387139475112869924) (lf 1053968763756265536) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 1130525564072607792) (lf 14430134419) (lf 14430134419)) (node (lf 1040449) (lf 7305676355290286866468) (lf 1040449) (lf 1040449))) (node (node (lf 10404224881745549475850) (lf 8043699245025388494892) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 103916399583387) (lf 9371981937213971415130) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 738678308946083848) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 8781587038866296668234) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 7527109351664846848054) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1103483073171226636) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 855771899526365196) (lf 66527500755045) (lf 66527500755045)) (lf 3490139))) (node (node (node (lf 13490004101) (lf 900803493190172696) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059277) (lf 102262635233338) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495239061920104460) (lf 134706147623022) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007253) (lf 8781559988681230073878) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 1053928081825726492) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 9371972920119112007752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1130511271360757822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7305739406784581795878) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1144008871808794668) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 1144039658134372452) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 6789167505832317108232) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 15369347237) (lf 1053942375476887606) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1130504671472320532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962059) (lf 7305739392490930634764) (lf 131407411962059) (lf 131407411962059)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 9371927874227233570870) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1103496267982045206) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 7231979442191768993812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828892453707908) (lf 8043744270026546003992) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243495) (lf 1144026463994478656) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (node (lf 2056427) (lf 828752502127525924) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 1035913684256079900) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 1026937269984690260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14363033752) (lf 1130517868967493702) (lf 14363033752) (lf 14363033752)) (node (lf 3293463) (lf 7305793459875714990136) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615939724) (lf 1026919677798383668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1130504670667014152) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 6124985642184786214924) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 6442975243) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 981886979388473402) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027399365) (lf 1130514567479771162) (lf 14027399365) (lf 14027399365)) (node (lf 15973843120) (lf 747680008495218710) (lf 15973843120) (lf 15973843120))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 1053962166686400576) (lf 12550840499) (lf 12550840499)) (node (lf 14027423944) (lf 1130525563669954602) (lf 14027423944) (lf 14027423944)) (node (lf 8523604031) (lf 107762877792324) (lf 8523604031) (lf 8523604031))) (node (node (lf 10805780629) (lf 7527109346167288709164) (lf 10805780629) (lf 10805780629)) (node (lf 12416639157) (lf 1026938370838528086) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1130534362313244752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 891820485338775620) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1026919677798645812) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1130484879725854732) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 7674521151578461880332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597))) (node (node (node (lf 319495) (lf 8412526029114077249560) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 954865383637680186) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 134703329050692) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 8781478923887937257494) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190675) (lf 9371765730346996776988) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447603) (lf 139646433427520) (lf 103916265447603) (lf 103916265447603)) (node (lf 1744981) (lf 1103486374658949176) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7305703376888051138596) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 8634031084182186917932) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1053967664244621408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 882793497022201864) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 55528894341157) (lf 8412553067204515938358) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 1130514566540247052) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 936836692819181580) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3318163))) (node (node (node (lf 221195) (lf 1026904284635594776) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 8634112156672061128762) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1103478676735262756) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147479) (lf 738678310154043418) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822230220957885309074) (lf 8633995046589074866204) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 954875279242330188) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 1130517868430622782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 828753597881057318) (lf 3178765) (lf 3178765))) (node (node (lf 156132597465100) (lf 7896026217641687826484) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705591) (lf 1130480481410842632) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806307) (lf 828737105206640648) (lf 6778806307) (lf 6778806307)) (lf 3211583)) (node (node (lf 99517413499013) (lf 9371846809433940754486) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 134700913049622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498250) (lf 891789699013197836) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 1144014369366736950) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 137998776467478) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 828750302433181718) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105863934033926) (lf 963853891194765336) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11215908654132681342992) (lf 1026937269984591936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 1130525563401519142) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 891806195445710890) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 810742495222071340) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8634103163766457532500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1130534361642156102) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7674737348549831868472) (lf 3162395) (lf 3162395))) (node (node (lf 1319063) (lf 900818887963639860) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 1130511267736879112) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 8053850123) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 1053944574500143162) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936859236700815496) (lf 1130534358689366042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 9371720694350722990108) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 126450683084864) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1130504673351368752) (lf 6107619411) (lf 6107619411)) (node (lf 140204310257855) (lf 1071965573703647302) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780617) (lf 918828887084367916) (lf 10805780617) (lf 10805780617)) (node (lf 101717040857240) (lf 1144031961552978006) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956382669815962) (lf 5460866824533992112136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 8191264204709729747014) (lf 3260711) (lf 3260711))) (node (node (lf 87650737709102135901454371) (lf 8634103146174271488052) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926090784102505085681668) (lf 134700912967692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 6272586616372495335436) (lf 131407143297191) (lf 131407143297191)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 819738699360550936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351106279510458404) (lf 9371909862027747311674) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173263995074) (lf 134703731703882) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056419) (lf 8781532967083465801750) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 837755299040804892) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 963880277863219272) (lf 103915996995733) (lf 103915996995733)) (node (lf 1531270608053633044) (lf 1130512370469748792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 8191237164420267802660) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 981879284820557868) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 126451891093600) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932669026382) (lf 87970057879560) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3424565)) (node (node (lf 10773348927598900822020) (lf 9371783759039157452854) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 134699570495500) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 7305649320498383061004) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 1143997876692058136) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 9371999934020294885434) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 1130507971080994852) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 855771900465889306) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1053954470105055308) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 138001460822078) (lf 14430134423) (lf 14430134423)) (node (lf 3326221) (lf 909818391173873702) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 819754096281436212) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719070832541742) (lf 1103466580228128776) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 9371864823832450269238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 1130496975025029142) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941739) (lf 738678309751390228) (lf 1941739) (lf 1941739)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 963870382258569270) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457260597442) (lf 1130507970141470742) (lf 126457260597442) (lf 126457260597442)) (node (lf 1941709) (lf 891800697082265620) (lf 1941709) (lf 1941709))) (node (node (lf 112710479093893) (lf 918817893310365720) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1053952271081603136) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 134701181108260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 7231862351899992031258) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238822162438) (lf 1026906483659112476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 1035940072535146572) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1103496271069052996) (lf 16577650839) (lf 16577650839)) (node (lf 3293455) (lf 7674674290458467172394) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 8486340042399976734772) (lf 103914654638221) (lf 103914654638221)) (node (lf 139650796044470) (lf 1130493675550572552) (lf 139650796044470) (lf 139650796044470)) (node (lf 15772442819) (lf 8781541966586139164680) (lf 15772442819) (lf 15772442819)) (lf 3227973))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 9371981917422762115126) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532526851584983048) (lf 1130494776270176282) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 140203773485287) (lf 7305649325995941199894) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957257) (lf 83570937561112) (lf 5435957257) (lf 5435957257)) (node (lf 1450157) (lf 981902372551442496) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 1130500274902138922) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 909828290536620088) (lf 1941725) (lf 1941725))) (node (node (lf 1261038683667218452) (lf 6863008545114027376684) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35737953558553) (lf 8634058128869695373398) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297154224209946) (lf 138002266128458) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 936849884542795832) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 954862083492184116) (lf 1826971) (lf 1826971)) (node (lf 15235342531) (lf 1130517864806744072) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 8191020978444014092300) (lf 61029942616135) (lf 61029942616135)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 7527046284777389129752) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 8633977048683239768122) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 138000119103530) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 7305703369191469744150) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 810733702887145500) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 1053967664244621376) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 1130514568956166192) (lf 14295916691) (lf 14295916691)) (node (lf 9408965512754617893054) (lf 6789167521225479897124) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 32437539397651) (lf 1053936877918748716) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629402) (lf 9371972930014716657754) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 720658412878348296) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 8781650087062056714310) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 9371999930721760002100) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1130496974353940492) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 765699906978791436) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391835))) (node (node (node (lf 9740205143287027277830) (lf 7527109335172172431384) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 981886981401952314) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 138003608764510) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 963856087936139292) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1053952271081799752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 134702523285560) (lf 14832803989) (lf 14832803989)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 1035922480349102124) (lf 120409073868947) (lf 120409073868947)) (node (lf 851282596235411612) (lf 9371981942711529554020) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 17114587351) (lf 747672311913824264) (lf 17114587351) (lf 17114587351)) (lf 3408183)) (node (node (lf 125906229436579) (lf 100062001102902) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 1130496974890811412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 7231889365801174908940) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 981884780768084022) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 7231952420594004721684) (lf 15906480301) (lf 15906480301))) (node (node (lf 112160656171140) (lf 8412670144302153367576) (lf 112160656171140) (lf 112160656171140)) (node (lf 3154468903) (lf 1026932871938015296) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1103483074916057126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147449) (lf 855768598575562778) (lf 8121147449) (lf 8121147449))) (node (node (lf 14429659287) (lf 8634103132980131954716) (lf 14429659287) (lf 14429659287)) (node (lf 105015642841239) (lf 963886876543598676) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430052505) (lf 1103512763743715396) (lf 14430052505) (lf 14430052505)) (node (lf 3211543) (lf 7674737340853250474026) (lf 3211543) (lf 3211543))) (node (node (lf 6936696433977169445004) (lf 963869282075672628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1103478674856214536) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 94562295316487) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 918836583665762362) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399367) (lf 1130507970409906202) (lf 14027399367) (lf 14027399367)) (node (lf 16040730801) (lf 6494001593950499291158) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812111379) (lf 1053925883742339096) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 117655797940288) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502292496) (lf 1130512369530224682) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089087) (lf 891820489096872004) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 9371765739143089799212) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023605) (lf 1035945568885276758) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245066955) (lf 134704133898320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522851) (lf 882809987549134910) (lf 3522851) (lf 3522851))) (node (node (lf 999903581619568790) (lf 8486466143189543338036) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1613893) (lf 137997836943368) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 810731500105793560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578930204834) (lf 8633995063081749282874) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410282221763) (lf 138001058627640) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 8781442895090918227990) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 8486322014807327686684) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112869908) (lf 126451891093568) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 134701986414640) (lf 14698569923) (lf 14698569923)) (node (lf 991329) (lf 7453250307880231714852) (lf 991329) (lf 991329))) (node (node (lf 10404368996933625331722) (lf 918828888426643500) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105015911211163) (lf 1053962167626055770) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 765699906710355976) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 1071967769371410506) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 7896044233139708969014) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1130507969470382092) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 882793497290637324) (lf 57731273498697) (lf 57731273498697)) (lf 3539291))) (node (node (node (lf 13490135177) (lf 918817891968090136) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511141) (lf 1144016568389992506) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495237412451287052) (lf 138004682506350) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007221) (lf 936831192845123606) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 85769960554524) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9371981927318366765128) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1103490773108179006) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 7453313359374526644262) (lf 3260681) (lf 3260681))) (node (node (lf 156132597514260) (lf 819754092523339828) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356211759) (lf 1053968764695822438) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 7231952413996934955016) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 12148056197) (lf 100063611715638) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 1130507970007253012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962027) (lf 7453313345080875483148) (lf 131407411962027) (lf 131407411962027)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 1035927976699232310) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 1130517865746268182) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833839) (lf 7674728321559367811092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 963853889584152600) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 963886874261880896) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 765703206855852070) (lf 2056411) (lf 2056411))) (node (node (lf 118209782145171) (lf 9371981903129110954012) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1053958868151566420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117661972889752) (lf 1130525565549002822) (lf 117661972889752) (lf 117661972889752)) (node (lf 3326231) (lf 7453367412465659838520) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 1053941275965259828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 1103486371437723656) (lf 5570650179) (lf 5570650179)) (node (lf 1603338648727093284) (lf 6272559594774731063308) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 8053587975) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270563) (lf 102261024358458) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455598217) (lf 1130517866014703642) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723101360) (lf 6494019608349008805910) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12013707411) (lf 774704904257503260) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 119854821228608) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 138000118644778) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 909835987118014534) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 8043618180232095678508) (lf 10268876937) (lf 10268876937)) (node (lf 101717107974297) (lf 9371972927815693402198) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675162) (lf 138003608305758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 7674755369545411149892) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1053941275965521972) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1103464381473275916) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 675616916899020812) (lf 131407143526599) (lf 131407143526599)) (lf 3473749))) (node (node (node (lf 581639) (lf 810731503863889944) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8043744288718243676218) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860459299010) (lf 138001863934020) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 855766399552307222) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 837755296893321244) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 8043699260418551283784) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 1130507972423172152) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7453277329477995986980) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 954857687056285740) (lf 12550643867) (lf 12550643867)) (node (lf 9224218816401005428890) (lf 125352379449440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 891800696276959240) (lf 52232909938767) (lf 52232909938767)) (lf 3326257)) (node (node (lf 55528357404677) (lf 8486340043499488362550) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377215173) (lf 1130517865075179532) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 999887087602483212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3514795))) (node (node (node (lf 352267) (lf 1035911484024553496) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 1035930176930496570) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1130500274499485732) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 747685509408800794) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230218758660702340) (lf 918820093944234012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 963882478497087564) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 1103503967247908926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 8781478932684030279718) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 8043600170231632674868) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 1103463281693196296) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 7231979435594699227144) (lf 7181492323) (lf 7181492323)) (lf 3244351)) (node (node (lf 125906229502117) (lf 8043699250522946633782) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 137999447932950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234498218) (lf 1071933684510949388) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441003)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 1026920778652483638) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 1103512760656707606) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 882793497961725974) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 9371909843336049639448) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430828) (lf 1035944469373550656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731147) (lf 134701315325990) (lf 7449731147) (lf 7449731147)) (node (lf 2056381) (lf 882802294725836848) (lf 2056381) (lf 2056381))) (node (node (lf 13745439023113) (lf 8043591158634331406380) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1026937271326900308) (lf 1515577) (lf 1515577)) (node (lf 52232909905947) (lf 1103496271471706186) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 891813888269008952) (lf 3195163) (lf 3195163))) (node (node (lf 1564833) (lf 900818889574252596) (lf 1564833) (lf 1564833)) (node (lf 14161584323) (lf 1103490769484300296) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 702645111196188696) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 102262634971194) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 134701181567012) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7674611229068567592982) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 810733699129049116) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 128649974775872) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1130507971886301232) (lf 6107586579) (lf 6107586579)) (node (lf 1148555360443678942) (lf 936859783905542218) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416458905) (lf 954857684640202796) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 1026940568519573594) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 720652915320127496) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 909835983359918150) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1026919679140855860) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 137999447851020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 7231817308207136849932) (lf 135805189808295) (lf 135805189808295)) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 819738701508034584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351104630041640972) (lf 981886979791339578) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128657491845314) (lf 138002266587210) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056403) (lf 7453376400973216923670) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 8633913981795782049820) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 8634058121173113978952) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681532436) (lf 1130514569493037112) (lf 186922681532436) (lf 186922681532436)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 1053936877919010860) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 128650914381920) (lf 12685107357) (lf 12685107357)) (node (lf 12913288357382577635406) (lf 6272631650169745866760) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473717)) (node (node (lf 11611185315) (lf 918834384642506806) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 1130534357749841932) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 7453223273088327909388) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 80999653353768227677749252) (lf 7527172385566955733016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1144016568390189114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1103490771363348516) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 882793498230161434) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 8634031075386093895708) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 112158239883340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 1130534361105285182) (lf 14967038151) (lf 14967038151)) (node (lf 3162383) (lf 8781559997477323096102) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 9371765743541136310324) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 1130488177992351752) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 1368103) (lf 954863183003811894) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1103478675795738646) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726117) (lf 747685509006147604) (lf 15906726117) (lf 15906726117)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 8486466144289054965814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 1103489670912180246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941677) (lf 909815095591780372) (lf 1941677) (lf 1941677))) (node (node (lf 112711552835717) (lf 8412634115505134338072) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 109959216431168) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1130534359360454692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 6789149501329412243482) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 1053928081825988636) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1053954471044661324) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1103503967650562116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 828755796904312874) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 837768494790950964) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356228145) (lf 1103473177297993736) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442787) (lf 936823496263729160) (lf 15772442787) (lf 15772442787)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 1053942376416755766) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614661) (lf 1130496975293464602) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017663206) (lf 7453223278585886048278) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5436219409) (lf 1143997876692320280) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 117654187327552) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1130504672948715562) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 936849888300892216) (lf 1941693) (lf 1941693))) (node (node (lf 88520954929301) (lf 819749694476828716) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023607) (lf 981902374564741206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558295504352788506) (lf 1103512764146368586) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 8781587028970692018232) (lf 3440925) (lf 3440925))) (node (node (lf 1564823) (lf 8412670159695316156468) (lf 1564823) (lf 1564823)) (node (lf 14161633475) (lf 1103503963624030216) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 666609717644263436) (lf 61029942616103) (lf 61029942616103)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 774702706844860440) (lf 11074183301) (lf 11074183301)) (node (lf 102266125508770) (lf 900822188109135930) (lf 102266125508770) (lf 102266125508770)) (node (lf 99739700883462732043010058) (lf 134701986873392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 7453277321781414592534) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004497941) (lf 9371756723147742019612) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 125352379449408) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 1130517867491098672) (lf 14698602707) (lf 14698602707)) (node (lf 1040505) (lf 7010528450110397169700) (lf 1040505) (lf 1040505))) (node (node (lf 50031738724379) (lf 94566053576748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 8634112174264247173210) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 720660611901636616) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 8191291228506517274698) (lf 3375405) (lf 3375405))) (node (node (lf 12013854883) (lf 1144013269855305780) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1103478675124649996) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 792721504743063564) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987))) (node (node (node (lf 10268778629) (lf 837753101628162072) (lf 10268778629) (lf 10268778629)) (node (lf 103915460059301) (lf 9371927876426256826426) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 16442982504) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 8191264178321450680342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 85768349941788) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 109959216627784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 138001058168888) (lf 14295802005) (lf 14295802005)) (node (lf 3178761) (lf 7010591501604692099110) (lf 3178761) (lf 3178761))) (node (node (lf 981886983818403986) (lf 1053936878858616876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 1053967665184194660) (lf 1564735) (lf 1564735)) (node (lf 139652943790294) (lf 8781397851398063046664) (lf 139652943790294) (lf 139652943790294)) (lf 3359035)) (node (node (lf 12148121765) (lf 1026920777310011446) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 1103478675661520916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355938164155175485482) (lf 7453250294686092181516) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (node (lf 126456052375714) (lf 8486484158687564480566) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453701) (lf 1103492969447112726) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7453313349478921994260) (lf 1957999) (lf 1957999))) (node (node (lf 112161729912964) (lf 954846691940007960) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 1053954470104891456) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1130504672680280102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264484920) (lf 7674728324857902694426) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 118209782161559) (lf 1026906485001322524) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 9371909876321398472788) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295834777) (lf 1130534361507938372) (lf 14295834777) (lf 14295834777)) (node (lf 3227927) (lf 7305739412282139934768) (lf 3227927) (lf 3227927))) (node (node (lf 8117288054694580748428) (lf 981883680853590068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1130500272620437512) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 720657313635139596) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1144014369366392843) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 954865381221597242) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614601) (lf 1130511268944838682) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906513073) (lf 6789149499130388987926) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812127763) (lf 1143997876692516888) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 119853210615872) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632502259728) (lf 1130514568553513002) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735135) (lf 909834887606386756) (lf 8523735135) (lf 8523735135))) (node (node (lf 10268893321) (lf 837764092986343468) (lf 10268893321) (lf 10268893321)) (node (lf 66524279119897) (lf 1053959967663194198) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 138002668781648) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 891817186803892286) (lf 3195173) (lf 3195173))) (node (node (lf 10805813401) (lf 963869284357554228) (lf 10805813401) (lf 10805813401)) (node (lf 55530236715075) (lf 1130534357481406472) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798918) (lf 7305586270103599759372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375445))) (node (node (node (lf 73735) (lf 7527082313574408159256) (lf 73735) (lf 73735)) (node (lf 128655344099490) (lf 918836586618650682) (lf 128655344099490) (lf 128655344099490)) (node (lf 129206375243971) (lf 134702926397502) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007251) (lf 7674674279463350894614) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 8633895967397272535068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 128650914381888) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 138000521297968) (lf 14698569875) (lf 14698569875)) (node (lf 991297) (lf 765702103586127908) (lf 991297) (lf 991297))) (node (node (lf 10404369013426366930954) (lf 918828890037256236) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9224227824150620029098) (lf 9371999951612480929882) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034767) (lf 792721504474628104) (lf 53332690034767) (lf 53332690034767)) (lf 3178801)) (node (node (lf 8338730055520019054755) (lf 8043618185729653817398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1103490769752735756) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 891800696545394700) (lf 66527500755017) (lf 66527500755017)) (lf 3244383))) (node (node (node (lf 109961364447364) (lf 963853888912883736) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318390243469) (lf 1026922977675739194) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 1103475378200330276) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 8781587010278994346006) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 1144000075715313692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 1053952272021405768) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1130512370872401982) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7674674288259443916838) (lf 3293449) (lf 3293449))) (node (node (lf 156132597514252) (lf 7527091336166825705524) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823350956087) (lf 1144042956669255786) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 7305739390291907379208) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 15369412773) (lf 1144014369366474806) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1130525562193559572) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7674674273965792755724) (lf 131407411765419) (lf 131407411765419)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 1053942375477149750) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 1130525562327777302) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 7674755343157132083220) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 8412679151501408124952) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 981901273039798336) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130512369261789222) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 828753601639153702) (lf 2056379) (lf 2056379))) (node (node (lf 14429905047) (lf 1053928082765594652) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 116556286394452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14362935448) (lf 134703462809670) (lf 14362935448) (lf 14362935448)) (node (lf 3408153) (lf 7674728341350577111096) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615890572) (lf 98964100087860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6644392003) (lf 1130507969201946632) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260036) (lf 6493920523659648335884) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490121))) (node (node (node (lf 4630814725) (lf 8053587979) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 1026922976333267002) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 1130525562596212762) (lf 13490495625) (lf 13490495625)) (node (lf 15973613744) (lf 7231889371298733047830) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161191059) (lf 8633850931400998748188) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1144034160575987776) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130534359763107882) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388959) (lf 936857584882286662) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416393365) (lf 8633913990591875072044) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 1035945570093285462) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 1130534363252768862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 936856481612562500) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 98964100350004) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1130485979237498892) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 8781325796003048243212) (lf 127008828350631) (lf 127008828350631)) (lf 3490133))) (node (node (node (lf 1122313) (lf 9371756720948718764056) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 963872581281824826) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656552321218) (lf 134703463268422) (lf 128656552321218) (lf 128656552321218)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 7527109337371195686940) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 918844283200045128) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647172) (lf 1103489673193881656) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195139) (lf 7453313358275015016484) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 963864886311043116) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1144039658134208608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 909815094786473992) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 55528894275589) (lf 8633913996089433210934) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853765) (lf 1103503963892465676) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598311496) (lf 87970326315020) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375461))) (node (node (node (lf 614411) (lf 1053925882802470936) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 9371981919621785370682) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1103483074781839396) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800663) (lf 792721505682587674) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 9371864809538799108124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 981896877006602316) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248573974) (lf 1130525565012131902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244301) (lf 855775195645329446) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 819754094670823476) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935570990) (lf 1103464381204840456) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504023779) (lf 7305766411889671651336) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 125905692565637) (lf 8412634131997808754742) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1103473178237517846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234301610) (lf 720658413683654676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 9371972910223507357750) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 1130534358420930582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943847) (lf 909815095725998102) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 981868288093667352) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 1053958868151468096) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 137999850209318) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 891809493980594224) (lf 2007277) (lf 2007277))) (node (node (lf 31337759301653) (lf 810742497369554988) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 1035944470581657684) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909840411) (lf 1130517869235929162) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 8781541992974418231352) (lf 3244315) (lf 3244315))) (node (node (lf 1826977) (lf 918833286473154612) (lf 1826977) (lf 1826977)) (node (lf 15235326147) (lf 1130512367248523272) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 7305577262904345001996) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 8412417942723020161048) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 1144016568389730362) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 137999716450340) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 765694407004733462) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 8053850176) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1103489672657010736) (lf 14430150867) (lf 14430150867)) (node (lf 1148555360443678910) (lf 114359947558992) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393353) (lf 981879282807078956) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 119854821277786) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 6789032397843495747592) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 8781560015069509140550) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 8634112153373526245428) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 1103472078054785036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 693631315408535564) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 819738703118647320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510409228) (lf 8412697184591615311930) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 134704134357072) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 7674737329858134196246) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 837755300651417628) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 981894677983346760) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 1103496270263746616) (lf 14295916693) (lf 14295916693)) (node (lf 3326211) (lf 891802893152731172) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 94566053838892) (lf 12550627475) (lf 12550627475)) (node (lf 12685058221) (lf 1144042956669141088) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 6789140484234552836104) (lf 140202699612375) (lf 140202699612375)) (lf 3506485)) (node (node (lf 12148056227) (lf 954863182198341686) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 1130488178797658132) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 738667311682322444) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533))) (node (node (node (lf 81000833945388945089052676) (lf 900803494800850968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 963880277192015936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1130514568150859812) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783975) (lf 891800697484918810) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632912558071889926) (lf 954848890963263516) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 1144026463994642508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1103490773510832196) (lf 14967038103) (lf 14967038103)) (node (lf 3211535) (lf 936839988938145830) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 837768491032854580) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866551) (lf 134700912934920) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772475619) (lf 882780300735184904) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 10846928735012479320070) (lf 8634031089679745056822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 1130500273559961622) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726093) (lf 792721505279934484) (lf 15906726093) (lf 15906726093)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p33236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0a550bd809e027485e50bf813a312461f90ad177942f603e805f217741f437b50b9815e03fa85bc4bb0a9a148a85ac54d16ad42ce0cc8196a1071b2c4ca46f98e0a1be404d84950936127c8418c5c8ed3209c3b450b18f5a1dec37d50af8fa61be2856c26f20ad42ae3a2801321531f4c36d50a7802a00e40cb81668dcb1b943db47c5904e1f12852c70501351ec641387b0a1470aac16650a185560d127bcc24f195128a63498697145242847bc49698d221a4c34b893712d20dac4a2509f80a61a4c34b8fe303fe410461350978e7207fa514c6910d26425c348869314520dac4f5508fa11e427a850c36f13ad427e7bc86930d2e1b2c51d509585560b2a847d095211d4276678849d19f9426e0df824ca123068c84846d58daa1cd284cc5cb1385425e1b9836915a1425684a836b212a1a4c3638acea12b1a443498ad116df1b3c5b75093833a0642847d08f185a42460cc8c5082f31a5434b817897db1a5434b8025004e2f345f68179816605e40b3508f834642360ce8c20a11711fc0474fd7984e17746194f779eee2df27c8c6910d2e0e147c88fd70cbe194c844c1a7062d421e32d86530d221a4c834c5c50c4d3f5e14c90030d221a5c1c2820d1fad3e4614c86910d261a5c7c89003033a189c621820d070941565f18c2102d62ef27c8d0692112421c0ce81fd1fde196c32986910d263e4404f80a70c4e2ef463090550b894226843819d1fde41b47c8c28703fa014c32d86530d221a4c0d586270346171480f83ef1f2240dc842849b19653e4614380530d221a4c31385a11f2240fa843c29920052f7e07f80af01562f7a802c09b200a1d0283fc6cf12912f0683f8bc11789421634a8693195e3e4c65650838d2a1a4c22c8bd108be009403f5081902a1ce283fc25904aa31c283ec8150dd541ee34a869317463e4c5cf507980a2026c8158104a0ef026c37e86d58daa41d63a782a0a0e70a2c150476790521d9a838c5a70b5a3462837c2f314412f4634a86931f2611645e884751a2541b60518b80a0d72b3c3638ad0a0d31a5c34883370709419e0b4814c9783094c5e0506592d21b2c4a25063993216b46885061904a1bd282fc6950d26309461985ad1f2630c282ecc970b4a327a82dc6fd013541662c88ff18c8e3fc43eb4b4f8d5e2d3a82bc0430115415601c842f00dd40a68148738a0a7014c81f5051813601fc827c6fd10461bca826c0390115412e34e869b007200ec0ca5049893a128468846e18f26026c3708706a0471c0404d46d981361bf438086d50db21b9c3c6902300c1411e40a878ca08b1cf43e98790a087014c02a8c96a08306cc127503f837208027f6c6950d263fb281ec39309de0fe281dc6950d2612742508cc51f26330a81cc5dd0726147c225503781361bf436a874f053d40d67c98d14a06730c47c98c32a063017400180fea05f40ac04d5027a04e026a816c8150e1d40ae3879029902a1c02813c7031f1603fa812c4ef16491b7636e8752a047001c1fa50218bba304280fc07300ea309a80ec17f1fb91c2e411870a9fbf017404d8fdf0dcd1c864008720a0371a5c3499016a03309ec80bc1c5049d40562d083f8a0271a5c348830507093fd67fa87349fcb3f847ed8fe4a023208c39a500f904a1c72806c69d0d321a5c349827f20170a0c804c1bf049d401e4118788a00b209437f50038d3218ca800c6970d220e127ffc19d18d93ff63888ffb90021cea7fcc0ff00ba3fde3858ff590461b9a384c8250e113fce01c8f869fe320a44044fef8d2e1a4c1254fed88ea11627f5c6dd0e793fa67c985068fe7209c3f94fe78e7a026c36e87049fcb067c69b4fe3837207fa7f0c29b01361d3c7efc8230df93f76020808a9fb71a54349849f09363f6668d8f931a513f5e34986910c4d3f5631186be9f933f243b3481f838e072433346e58dca207a7e9c10f062d3f460a3816c8eb3209c3ac4fcd8cda3f327e7c67907e213c27e6c2b105c93f2e0e080208ec720a43b14fc990521d5a7e3c66b056603941724fc5897213627e1c53f0d550bfe07e82fe901b20343234fc18e4e1ece40d87b29f7f148c1a28fbd8f961f543b74fbb8f5e1f0e41487c29f73051c1a346e38f7e148437187c69f6f148c7dac6470f8e206c4064fb389e21ebc3ddc8290f753ec606684d886a71a5c1a88353057e09227d7c2cd0ebe1b943db84d89f5b1c9c3adc81b0eb53eae33e84f29f5312ec2914fa7803600742c44fa5839a09227d1c67d1f4303f42794f9f896e135a7cec015003a0f927cdcf8f1f3306fc1244f9785ba02d40774f95874211527c9c3a108b93e4614f873510461d3a1aac69706b60d527c7c69706a93e36202868508053e2e400871083870d6415982e2838307040e186669f1304f428c4f8782763e1621c806e9f072d843408b309f0304ec21b806e9eff067c7bb4f7d82661462093c127016203c27bdc94706b628f27bcc6910d261a5c53d4f779746147c5d44f758cda07bc2cf4f6d87363db27b9c4271ee30e642024f6f885e101221ac43500dd3db623884549ed710bc20141e583f207940104f698c1a19743278f678a8e0d8c3554f658a8e1aaa7b1c1c5048d3d8640c87d9904e1f627afc4410a4d3d762dd8f569eb7130c26280209eb30ab41b483429eaf07141074f558a9a3d4e25d85209ea3129c7a7c3f10845) (ReplayFast.packedGroup 6 0x202e413880b0c8d28367bc80af009e1a54348869321ce07fc39e87d30e2604142778cef1f2633c428f8a130aa62832873c6930d2e42fe143828d197a42be6548ffb854a092a7f4c9cd0d221a5c0ce838505da0164143828d18923114514c2a51fdd016602780af1452317428f849b00e6015c876873d0fa61c1436d87130e46026c85c8105029a41b4052805909da13bc0b48c6118b242fc21681b508060e340094a298d2a1a4c34b8f9308ba316400f84ef049e04146228711051a3fec7f148d399ee0674632454f939a03ec119804f0d3a197c32986910d321a4c34b836705260bdc18d90e71452153c417807313e606b47f48ccb014643ac08e8bef212e276c19f81471966234c127824b02fe06fc14150978d2a1a4c84b82050e7a1f4c382809b0886185c6908d371f26421a84bc6910d26425a7f4c36701f608cc0d682f70526013c34886930d2e282c4ed8fe90fa61cf410290978b4218443138d369fd302bc039804f0e261c8c85c814b023605a40d84a0b80e60a4c02786930d2e0cfc0a38cb3049e092c86481b304a22f640ff809d004a01f4857873c93e70bdc149819f015e013c34a86910ace13b4082871110021cec876482f986e067c610454f94520bdc87382930d2e153c417836b1fd120be119804f0d2220bc50584ef0aaa30c44f9809b0e02205439c909e94171a44417854b01f608cc02786950ca61a4c32e8a0b0a0e3e4c619849b13e6026c83c8701001a205484b49f38d261a547c98233014602740528c29177230d48648fd70c5a30ea2a7c36701f608cc2a581ad21ce1a5432986910d26197403980af0a3e440c1b5814711a606bc4308a1b0a9a153c50590790a0e029402d8f9313e610b468f51038d221a5c4ed8fe98aa227424e6c0fb04661a5432f86530d221a4c34b865d184a310c0ce819f0636324c64d8fe921f2147c64c8f9308ba325c283801f09de093c644833f139a0dbc52d50f98d2a1a4434b90e706d20dbc5334fe99886067c64d80fb033a324c32f8653063608cc61286950d261a5c7f48c89049e007c22e8c990a3e43de34a86910d2e278c55b837314653fa6621819f193603ec0ce8c930466309434a86530d221a4c34b865d067e28fc519851f0aae32647f48a3097db013c5f650df8852100a86bc023004a00ac5e690c319d53de63498697036606e47bc50c388fe0232848c39908053fe623f84b29fb7013c0324bed8052017237cc5a10c4d1bd63138cd08467066437c8c4303321a44349901b22061bd47ed82328deb01d46224233a036066462290df0332068c0d0804f0d2a1a5c37a82330242430c6268c51220a2f8c14780250166026c0b386fd02d2208c379807d04aa43e2119c6f521ae437c0d1804f0466000c5f680ff051e40ba119c6f521ae437c02786950d2e08cc0b380a91ff11bd60cc805720da027487b8c488467066402b82332122068c119910902d20664027809b220e1bd412a8c48a2130a3c1428cbc846706640d1804f046643dc883809b051e3142883d0d721be06640278701102a1c3c07f80ab220b2ef40bc8be2a1ef050c8478199014a31845de8fed21ee3172119c1690286423c027809d0dea08cc7ef46f5813a440c86b90df0346013c03e90bd0dee1bd42068815104a1c3c37f8103013613b4277828f052233bc67e85bb0811440e0cc81a518c9435e0cc81a521ae3192880c6910d26126424e8d151a6e43fe2dd8626a1fb34dc87dc5dd1a41435e37c819921ae310a877c04f0056107c02f50d783321a4434990ef1fb7128c24f8fdb21ae189a877c1990346314480d819921de311287ac297196d43be877878d102a1c0486f8199009e015c03a828f21ea026c83690f9842e312287bc5dd0c5a31b287ac2f1189943ce67882f119b9405634a869319e23e4c22e8cef003e0e342779015041d43be87790df0332013c34a869318ba3e4c22e8c6918b20e34277841907e543c62778a5aa1df406c0a1908f033243bc2ee8c44a1df437c0cc86910d2631b4313804f0b4240f486bc5bb18b124b620983f48df306640d08bf50332015c49686f9212341b462446f9a1ae06640d281a1009e1a5434b9091052643ac8618be318ca05e40598bbd02ce01c40b490ed0e7a1f4c37c50ed8d261a5c7f181ff2083410462250eb809e40c43e9873d03fe00340028ff8925b06640d2892d18c940c602786ef0e2640c2874cffd01fd27c62518fda925b424486b81a10346197c32981fd0636050c847819921d227c4152892ca05340a4102492d8d221a5c4ed8fef125a08dc62249f1a1ae06840d1865f0ca607f418d81990cb61a4434986b50aae154463686270c5a31a42e28c61084228141ff89f0a1d3424486b81a10346197c32981fd06361a544f190e78d2a1a4434b8a1306d6273a872cc5d1f263162871c09b06f21c0c4008776a1c331148628c3ea1af435c86fc19921bb06845fa50dba1922eda86cc6950d26126c24f8c111f26303286bc19903460bdc62850d5997a0bdc5ff50d3815e01d419f82f7029642e4816871e8e8b1c1411c87d30e8943468688c3aa18b06fc86250d1867e32da867c45d19891e1640a8784a19b06fc13f50cb8e0e0fdc3c9c77b0f254326349869704ca092a827d04f01352f7e34a869717be03fc0548166a18f329419f8cbca18b1a4c34b82610499430e08e8bf4a183)) (q (ReplayFast.packedGroup 6 0x31a462c8c65050a069c20c849f17ea026c27790ca8dc30bec80180590d221a4c31385bb0b4208cc80d901f009e066c0ce8c05071633ec6778cf7083213bc24f86e107ed1c8e24e8722925b013c34a86931a423e4c22e8d15071a0e6c49647238d2a1a4c39184a30942067c5a750159f2634825f8cbf101361c0440a878d0d2a1a4c67890151f260bb467784ef20f13fa68248d1b093234a27f3ccf70352301236acfed19e10e2e88482891951016602c819b188601640cd86d518ca01640cd8233071630827f2d01f184e06e44f94a0d8d2a1a4c24d849f20650e2e50686910d260e2c31385a100b2066c027869500e6153c61c89f30936127c8724c3981460294624862d18c1153e3498697036606e42a74bf18d2a1a4c24d849f19e23e4c6774a0d8d2601640d38697141a0a4c85f4a0d8d2601640d3869719260a3c1448c891ff6322a1c5c059034e0e2c505ca0b052a0a5c6494a0b99420a4c67e438b80b2066c1c58c6c872b43e487b438b872a01640d386d504661a543498a0b193633dc61b838b19660cfc506849d09422d3e81a8d20941b0e2c65981b9046630dc039804f0d2a1a4c04d86ff0e02209440a87410f1a08f42ee8d211f26117468a838d073616b4496c92d1a110e2e1198c3700e6013c34a86930d2e093c00f81b3037e11746418d21005212744f9809b0b4216b437e8d1510460e2a505c39500b2066c02784a3169e28345f8807301361c0440a878d1416310c61c819b0d261a5c8204c398946013c039809b0e02205439c86fd10461d3c0d3819b03fe0bb47f286b51872317428f90f89fcb1a4c34b8ca9197a092c128829e987301cc25186950d222adc7f48bff8a3e33125f8c059033608cc6104a0d80b2066c1198a0d18412d3e25183950466013c34a8693169e423c6128bf1203e309c7eb809b0bba3e4c22e870120be30c41c6839b102a30bc3c6892c97e308cc02786930d2e093c864801f03662ee40388025013627cc37e85a10b5a208c618838b8dce0e2a5a7c4a3072a01640cd81a7009e1a4c34b807301361bf438087031046205440086e70f1a1ce43e88a0d1416310c6288c5d188a438435a851f049e2fb42ae801b21da046c27682ed0231282e02786950d261a5c21e845d003e0e341cd824f195632245059084941b128c1ca804f00e6026c38088150f1a01640cd81a70d2a1a4c17a8f9308ba0e341cd804f1886316462a8a0b8b5a24b217ac6950d261a5c17a8c50904f1774531439580b2066c0d386d504661a543498697014602740528c2118a231946368c49177a31848648fed188a0bd662e833f0bba147c53140598daa0164119804f17e22fe460b807305ea43644138bfb1416307c14a839513e6028c04e90db17fd282e02c823317e21b5460b86930d2e209c5fd8bf90496436417a8073009e1a4431385a1139a27cc14382a517fd27ce7f38200904f016436a8c1721b22fe417a823317e201cc02786910d260a344138c1f0c4e1684100873d0fa61c1404d89cd814602945ff862d1829209e02c8bf9051a1b5460b90d904662fc434a86910d26209c608851f139317745a7482785ea013c34a86931f261174606838d073616b4604841307ea1e443e9873d04011b5602c81a9033e2fd21cac5a718350bd63498697036606e41278bfa80b3197c32980fb139a0bd41ca83670636016436a47358e7a1ce43e988150e261dd408283790aae43da36ac2f70e6a27cc41386d48e471a54349849d0942439236ac697199643dc50589c880b3273417a839505ee03ec32f865306ce0c6c39a8293009e028c36a805913e61c8c69b49f385ee27cc39a472380e60a4c34a86910d261a5c3918cb3067e273c4ed909713ad1c8e34a86930d2e093c125801f04a211747f0849d1a410166027829305ee028c36a873500e608cc02c8723141a1ad425190e2941b1a4c34b8fe521a2094412546d58d221a4c31385a10daa081239ac293046620bc84f873d0e6a1ce43e98823102a1c14377874f0eea0de435a8c3b141a30a405182a0941b08cc027862d186a30e405284950842026c0008060904f1a4487b877d93de15444f247238d2a1a5c88189ce872b08cc3be8c2d139a3de407d865f0ca60c6c17d88d305ea013c506839519fa1c8c86a80a3104d1c8e34986910c4e1a5432d86530d2e17147c98cf10a3e28cc55982a5049624fc11b8ca8872b08cc61680731ef203ec02786950d260a542518fe921aa0e54100873d0fa61c143c8809b0e4602746788bcd0a3e432455985dd19513fa614a804f014641da413c2870d221a4c31385a10daa08023bec2fb11a608cc0ce8fe91841153e1278c4485eb08cc2a782fb05ea0e5e8468c2c85f7067c0d58c5085eb03ec2a788d3139a197c32986930d2e3fa418d8a0d05ea0a1c14690af21a90bd67bc80af00e6013c34a86910d260bd467980a5092a026c37e86ff0e02208c41288150dce1b5c38e879b0e7208042d0862719fa16b46778f9319e2147c0a6816905f60e34003838b880a103403042fb809e004c2238023004a117c0468bcc85eb283417982fb05ea3de4057804f072e080439e87d30f221c8c678849b0a3e0e2a391c6950d263e4c22e8cef071a13bc24f83f8872f1a4434985a10c4e33f41cac5a719f50e2e039804f0e0a1b6c391809b029a028c0b490d70716004c3be8395072e) (ReplayFast.packedGroup 6 0x1a4c32e85071fae18661488bfb196613bc592861916513f5e66781a700b2404c1ba83970466406c80f804f01361c0440a870f1a1f013c4698c4d17ea13bc0908100999f0dd46284c878d361a5434c86930116024400c804508ba1212617c6b506f50dd6032837518371a643184bef81361bf441186e700c12d3e03282330d2a1a4c680845d0f120e6c61743f788be11621bac23300b2406c80f8397009e019453d809b0e0620043e883f71a020dd45a78cb686eb0dd45f7841918d12fbe11980592036407c1cb804f00ca29ec04d86fd10461b9c1fc821100c200a461f437580ca0fdc680833f0466016480d901f072e013c53d809b0e0220543c686ff104a1e6c3a0871d0336067c1ba8bef1a12305c69b8d21072202bc2ee814b047611240b4825108be01ec0488bd897df013c52d86b51a1e34a460f8413072213bc1f94375833e066c03283f71a020cfc11980592036407c1cb804f14f6026c37f88250e3a1b5c1ba80230092012c0228bef14b61ad46948c1f190e0e4c05781b700252fbe60b8bef17b202bc0b5814a86eb067c03283f71a020cfc11980592036407c1cb804f14f6026c37f88250e820dd40d9823d199e43f21bac19f033601941fb8d01067e306c11980592036407c1cb804f14f6026c37f88250e3a0084054815106ea296c28f86b51a510dd603283f71a020cfc11980592036407c1cb804f14f6026c37f88250e3a306c01080a9029605a4861879b0e820dd46908bd907263f5a60dc06507ee340402c901b072e29ec1f7865b0d221a4c34b865d00320e341d58c1b067e333c1ba9033033e40d2819c33f0d221a4c34b9033035240d64988d20a0670cfc34886930d2e40cc4988c10a0670cfc11980592036407c027809b0dfe20943cd87410e3a02bc0a5816921862ef462e8fd78bba08ec03d8448999f0cfc1f786950ca61a5c32e854b199e066c2838a5b0d6a307c69484ef0a3e295252dc65d0a96194c1f785070d2a1a4434b8a6714b6147c2778c109a03016480d823319a3423c7eb8c3a999f0d9c17a8c6c889717742254c1b87ee08cc02c901b203e0e5c027806514f6026c38188010fa232dc6138b4f995e31140cd819f17f632cc27786b50a3e157253dc28f21e90fde1cb80650466016480d901f009e1a54349845908ba11c47f6845f07ee32dc65582970f12026a1fbc38d003200741cb80650466016480d901f009e0a3c04d83f70f12343c61786b5067e29ec0cd8c5494f7152c1f786530d221a5c32e850721e230223c4c6fd10461b9c027878887ef08cc02c901b203e0e5c027828f01361bf441186e707ee067c68487898056104c03043f78466016480d901f072e013c147809b0dfa208c3c086e70de61a7434d819318aa2ef40158413077601fc02f84d320aa046c078439780ca128424f83759a6e067c636406587f218b4032849f092634ac0cf8c6080cb0fe434986910c5a189c2d080590466406c80f804f0d2a01941ba8cb51a5e0a3c20b809b072e1c04255881508be1e3422c83f5072634921bac06507f21a4c348862d0c4e168411980592036407c027869508320e5c3c4837507ee0fd4277838d07261174608892d833631721bad01f0d2a1a4434986970f1a1e3c40a88010e021c4404d828f188a309c658819b09562fec22f80af09de11640828caf06ea0dc428f8a668f13013c02c901b0466407c34886930c4e16840328419125a067c3c48cb2925b013c02c901b0466407c34886930c4e16840328419188a1e26147809b0e0e1e4c02786950d220fdc1fa84ed0726159c49643978d2a1a4c3d587ad102a1dec3c6870707ea026c1c68393051e1174657406584660e5c0328cfb033a31a2032c3f90d261a4431686270b4208cc02c901b203e013c34a841911a601946288cf30336301405784ef07ee1e243c5878f1046209440087a70e3a1c44255810108be046c22c8cf10a3e419c0d84065883201640279013033a069c6268bf5024202bc27780651fee0402469c2fb11a51b8683e87aa87f30fe43708cbd033a3122370c05907f21b8481d8cd1105e330c24f8ccb033e3122370c05920360fe4652823318520cfc34a86910d261a5c3708cc31f2633144178cd1126317743588a7a905f1a4434990fe8deb0a3c19f800f00220544222823c8dc308cc02c901b203e0fe4652828f009e026c38088150f1a1a543498ccf08321b841fa838d0726433a370c6910d2616842d286f48db313bc35a8a5a87f308cc02c901b203e013c34a86910d321a4c80186270b4216ec31c84a50dc20a24819819b033e20bc04d8701102a1e3449886d91a6a306c81e84ef1a4a0fe41c6845c8db3106436c49318466016480d901f0512013c04d86ff104a1c746188d15195a303419f80af02a240dc28f825517a23442417c6990c72129402c901b04661a7434a86930d2e20bc6188d15195a346424d833f1a2211645e88fed1eda12c412a827f1a02107c498482f8d3218e402c901b04661a7434a86930d2e127c24c882f196634d4690833f083211647f684b117b209fc5a750338dc20a24349869120061a6402c86390c4e16ec2d082332036407c34e86950d2e30846228c6918b20cfc20c86d90932317422c8fed096209fc5de8b4f84aa24c236cc04f0db11b8680180590d221a4c31385bb0b4208cc80d901f009e0bec3708c4518a2))) (q (q (ReplayFast.packedGroup 6 0x156c30c8bd91fda34aa30cc6910d2e1b622adcbdd1fda34ca148cd291a421ad452d409580b2406c032809d014a08ec0cf8375033a112c19f819b087e02bc17a80950466407c1c9851f1a6e177414882111905112e67b8cf3179a147c36a443f8f122edc7f68c1486eb32cc5e28cb10a3e3fb465742f58cba08ec0cf865303360fbc283819d00ca0294051805920361a5434b89cd05ea0dd4225862d218e10fc665444b8d2a1a5c6798d2b067e10fe2778a5486eb016480d80650146029417a823b033e067404e83f919e60cfc1ba43f98c5a2f246658fed17fd0dd611d819b00ca1a4c4e6865d033e194c1f78507014a027402b86950d2e34ac5ea8d2f0a3e13bc20c8d1f1482116423c843a85eb32943168cb084770194052809d0146016480d864b0d2a196c34c8693189231145de8c611fda317411d8c6d0bba0dd462c82f506ce234c28f842d15ba08446348599169a17445a042f580ca02745de80a518c23fb462e80592036311411d8c6d0bba1a54349869718a20bd419f839114c6315421f847f14990dd6032809d177a02946308fed18ba016480d8c45047631b42ee86950ca61a4c32e83ef07260bd41b381a70356234c5fa85070a3e409217ac065013a2ef40528c611fda317402c901b188a08ec63685dd0146312404a8233203e314417a833f18ca06a45fa80af0522084461f4291809e00a40db90ab047908ee61c806580b208cc34a869300ca08ec6188f93105e340211dc06507f208cc02c901b203e013c11d8375033606740cf82910c32026c37f8703104a200438e87410f361f4437a882f0d261a5437a8f930d22156c30b844b015e054419f8cf7139233c230bcc1f0c2e33f22adc6950d2232a46598cb70d6a156c3688ab68deb30346568cef0c2f02bc19f815086eb0dd438381ab0476019434a86910d261a5c5a786f518b23e4c84e833f14ce298c30b8c6c8deb2d3c1ba805900ca1c1c0d58291035208ec119901b203e013c34a869301361bfc412871d0e821e6c6368c591f26112c0578c0902a1112e6028c110dea112a383c06500b2406c1ba87071a1e0a42383c37500b20fe403286190476406c3839013034e3ffc11980592036407c027809b0dfe20943cd823b0d2a1a4c5a789f11f261ddc00780af089630423bbc6930d2a27c47c98b4f0466016480d901f009e026c38088150e1e1bfc412879b0dfa208c373823b17ea313462e812108960404276804f071a001c201840d00bd1c8e21684b28e0f31146368c510d2a1a443498697067e31645338a631f261ad487d43f78e0e026a11dc06507f208cc02c901b203e013c34a86930476066c0ce819f02920a440a2861901361c0c400877707ee1c8c7c983970f120cfc4988d210d6a0dec10b90f292630cfc34886930d2e24c23c4cc170a3e30421cbcd370a3e0e5a391d01b028a0cfc68d8d15181a1ad41bd82f1042e336a1fbc23300b2406c80f806504760674148804f07f2067c30c809b0dfa208c3d386950d2620bc3168d191a2a344c210851f09560fdc688423b80ca01643c481ab052208ec4f8882f0e450a4653d828f052233bc4178cfc94f7406c6548cad105e29ea11dc23b0f1206a40d580650466016480d901f009e1a54349809b0dfe209438e874117e23e4c4178b4f1876052c00680af047a408460f4c3b8f122d3c0d58c09867e31425f8cc0d195a33bc05790c0847708ec1ba87238e4631b217dc4ed080508ee3c481ab00b2406c1ba823b14f63f9a11dc78906ea051c0b480650466016480d901f009e1a54349809b0dfe209438e87410f362d3c62c8f9318da0bec62e86f50bba112411d845f00f609440488bbc969f016480d8c4493e3019462c478998ca019434a86930a3e439230cc6950d2618644f88d152202405230cc82f0c5a345424a8d12872f1a543498fd886eb019402c882f18b1052634a869319de33dc7c9851f19e10516842851f1965019611980592036407c0278065072e051461d8c27169e0a4404d414586ea019402c901b0d2a1a4c34b8149028a18645318789035632a467e8bf114c3177467847898d2a05240a286930d2e1864531869114ce333c03283ef0466196c32981ad1ffe18442df8a608c330dd417d8149199e0e5c032823300b2406c80f804f0c323f5c04d46198292302405787888293333c1ba806507de016480d86950ca61a4c32e819d033e234c6548cfd17e2301428384ef19e2177428f8b24828b05146678375072e019411980592036407c0278149206a026c81983ef0d2a194c34886930cba141c0d686191ffd40d6667823300b2406c80f86ff104a1c740a680af17e905266678375072e019411980592036407c02781491812026c7eb903383563f9e654829119f93f5e02c901b046606b4687cfff05223112604c37505f61c0440a870f199e0dd402c8233035a404c6874789999e1a543498c170a3e304422e878907363022667c375072e019411980592036407c02780fb034e3f9c6548cfd0522026c37f88250f362fc481c8cf097e308cc02c901b203e0e5c027837500ca33f4654829101361a54349845d0f120e6c675414586ea01941f7823300b2406c80f804f0d2a194c349865d028e0514667819b033a067c4698c050a0e32a467e84ef05222c942ee8bf0999f333c0d58065199e3ffc0d383ef00b2406c34a86530d22) (ReplayFast.packedGroup 6 0x112c2428399008a299c215806f043e100c285859907d115760cf8c448ab71a6c34c848b188a0cfc381844a828b197c329843f063618b40c983ef00b21a6c34c81ad0ab60e547bb814514ee00e419f844b1f0212122adc69b0d321e24245855b067e2b74225455b8d2a32c46448bc5028a118c17b89f4887f1a4c34b8ffb087e298c0d4819b18c9112e34a86930d2e275c4e78441139510fe0d4865f0ca6045c189822300b23ddc5d48b8b067e10fa0c9c0732086421c7f4819319e2324c1fc8cef1ef20e4c2d68291180a02bc22585dd19521c7c8628c7b005e004c36b88250f1640f4469444b8522301432f86530636324c84383f919de16b402c8b970cb617243498a208523066c62841938ca6421c32d85c90cbe1a4434b844b193234a48318a25210e34a483186530cb6172434e869b0d2a1a440cd81a91a421ad41488b4b067e051c65789152192064a225d0870ca6196c2e4869d0d36197c358831b0896067c3e8855b2192064c2ae870398860bdc5fa455d8aba4174838855d8d2a1a5c4ea8a0f028e23322adc6530cb6172434986970e06156c64b8c89193e0cfc2ee855c8fa3194c32d85c90d3a1a6c34a86971942307c68d82f71a7216a44ea8a0f21a2051c86481931199112e32f86530d620c6c843844a8d63194c843865b0b92197c0d487d104460c4c1ca851f1936338c17786b0944b0c6c60882f713aa28941b589e88ab70bdc2ad833f17f51c0e349869714920cfc381470780b22e2c19f8706940701645d7849d1712014c594444b95ba194c32d85c90d2a112c6508c971936327c28f85a5141d112e32e86530a0e1a543588a0f140641c42258d1a8d631a4428f8d3720e21ac23e8c6530cb6172402c86950d222e245d78b9f1eee1f445d447898d321a6c24586950d221a5c3c48c15176e118c5258af906e627d2594c05917122e945c28b73052600bc23180a1164b413c0404ae18fa61c4c0824add872a29de28f878905ee326a510ca771441156e349869705ee303460f8a4d0ab51c1e02c86930d2e2e245bc8707175d2ade63881b503fd29ee34a869119660514509c6b51425292665b865b0ca61a4465685c914921ac63588a2494ef0bcc1118cd494e72fe41778c029393197c329831b00b21a5434b8b8916f22e5c7bb89c894cf01645c04a4394860a3c1468c929487290c6544a638a3e0e52530c04f1fbd29365268c1e94bb10b431c438ba2120e2c6524a5b8e763f8a522c6530cb60fbc2e48cb31492291252ac4a50c6129362ee8bfa949332dc2d68c88948b1a4465b8c8917f61ad417b8a2494870a4c64446fda00e1b9a11dc09b04761bf2520c313072927c612a8934939b0e1c15049c9867e0bdc4e74931849632a2413c80b0fc91f4635a85ad16951f3e34c8638887f1a543488697087e299a3cdd02901351e361468fe28eef1e2c3a9c8250f350016027809b0dfa208c3738061000a27ca3a0c45f09551c7e5e690c919511c7604d902b02011b6604d86fd0e02208c40a86e70f1a1b641f9470f8d2a1a4c22e470785ee1c0e2ee89d68dff129431c46f5833e316230bc0730c2d1b6600380608dab13b483c461985120a4c6454617815e0bdc83c455d8b4a29ca2adc5ad14e50fe67ff8cfc86eb009404042f581361c143e988030c390a46694865b0ca61a4434b85c920c629da11dc8230f4e12aa119d0310fa61d4c1504095861e1712032c6970d26093c00f869508b9016e32d86530d221a4c80d906880b308cc03280a3013a029402c8c29177230d47f6862d1a01016603280a5013a028c02c86950d261a5c11d819d033e02545e8829105ea0dd402d8cf71a4234dc19f882680b70dd41488065013a029404a8bd10476067434a86910d261a5c1fc8a6314ce016c35a8a6080b71a4414886970d2a0fe4533805b087f29542a98a5c80b708cc02c901b203e0a4411d819b033a0dd403280a3014a025417a86170e3e20543878c1f015e34cc68d804f0d2a1a5c2768101085a016c52143f98476067402c80650146029404a82f506ea0cfc67e809d17a233c42ee8bcd19e633bc14886950d2610b456e84b308fe33ac20f8cfa86eb016403280a3014a025417a82910476067c0ce901b0d2a1a446548cad196632dc65886b506ea10b45708403073232ac20f8cb486eb016403280a3014a025417a901b196e08ec0ce8ca9033e32cc35a819b17f602bc6588cad0522025c02786950d2213b42ae842d0f9e2b8440a805b0e1e040217ac82f198618b46894291812a08ec0cf805900ca028c04e80a505220e5c0ce814917a20bd469086b517a6347c688901b028a0cfc3488697085a2924259847f1a06107c69242f5812a08ec0cf805900ca028c04e80a505220e5c80d8145033a052419f851f0bba345403280a5033e34ac04e8bd90d261a5c2168a45096611fc684841f1a690a4641783f91a25025611d819f033a066c03280a5013a016480d86950ca61a4434986970cba0fbc28382f5012a0dd421f833f14c62954533844b0bba1ad4148855b182d112e69b84ef183d10fe32e865307de141c34a869319ee301467e8cf3179a13bc7f68a6116490dd632e865307de141c34a869119522fec6598cb709de1ad4594409585ea197411d819f0ca6066c1f78507033a0194052809d0146016480d8375087e112c19f855b0522147c04a8cca8ab7)) (q (ReplayFast.packedGroup 6 0x16c80d805904322e2a096cc5118ba04b4801805b025a1a74533901b0716407c34c882f047208f4622833f0522085413d8435087e0ff41cb8c49013e2ef21fec08f09620ff4037443f89321bd221ac05518b10ff634e869b209a04d40c8439798922f0481b42918d361a5434c86930d2e00ec01c904b007e415424688d911ba110446b423d8d261a44313820d0d620e5211cc12d0f9d051610c8b968273401411e412d80b60864533405b825a067c096805b186601dc0a29003186e30a46128c2d0cbe194c34887cf02720c4c6158291070e0bbc3be4139984a30a461b8a0d00b22df430c81390442308c11c809f177200e4037842f210d08e60da8238825b308402dc145025a33c41cb9003033e016a11cc0530d221a4c37c89f280b732f464986930d2e33dc28f805b19aa0ff411c8ca9049e06fc1134239992601645cb8239013e3fcc5e6423999aa147c24d828700a601cc34e864b0d2a197c04d8239206e1c041288255102a2f3439c901d1fc60b9418f832713610ff667b828700a601cc67983fd0e02205439c819b180a0bcc7bc81fe80b701645cb864b0cb61a643498697027208843e783f919d6167421a805b049e10bc00b806e886b31ec65e869d0d2a1a64654827b04a625642c68cfa87f300fc21a4397825a314211cc0730d2a1a4c34b849b0a3e3f845198ab304a208dc49842018d22112c1b589fa835b094c49a412d828a04b4801419380a608020a4c6c911dd04b634c81450d2604b434b824f029206cc00b86190cbe194c348819b0c4e0c6c2d08239033e066c02c8b891eee2ea45bc805321f2080405782f70e6905260a286990d2604b434b824f003e196c32986910c4e052453386390b8a13f47b54149803e005c32d86530d3206b453386390b8a10bc7b5810d00dd04b632f86530d221a4c31385a1025a32646578c5d0336067c18d8c110ab63482096c6930d22189c0a2865f0ca61a64096819b033e0c6c0a48193139200e411ccf870c71064e0cf819b0b4218646448cb317f6014c28f80af05ee43e439a8204829305140c9839713920fe40a441938d3a1a6413f865f0ca60c6c02c8695171632946448cb317f6147c17b8291125208845e0412d8d261a4431385a1028a186432d86530d3204b40d48193188a299c01c86390b8a10bc037811b18860cfc0398053037240fc39c88150e8608e4128904d02d2434c5fa4193828a1a4434986270b4218640398c45067e31246218053207e06e439c88150e86064c11c412d828a1a64096863887fb029c24a809a872f0cfc0a2861900e61a7434a86990d261a5c13f83fd072e095404f8935105624dc28f84431936026c0dc874487fb016434a86971eee27c45b943f9867e1a540cf80590d3a1a6434b8b8f1996147c148822104f631d449a82571fe62f22096c14514ce0fe4622833f0d6200e432586950cbe196c32986990d2e0a441ca831b025a10d4110859d18aa30fc634858d14bd0fe634e869904fe311419f8c490d621a5434b8935032709545de41498d3a1a6c34a86990d2e09fc2458149067e0e5c0c98cc71a56095428f8934872f1a7434c827f0d2a1a5c5e48bd90a3e24d45e082210523197c3298a4083271a5434b84631266292c12a851f1995052634e869904fe1a5432f86530d221a5c6528bc5196632c428f84631296292c57c8bc106e6088418989f4828b1a4c34b8145185a05247fd8cd0829330941498053186601dc34886930d2e18b43138c350b4212440a490c9049e2ee40d98396829330cc3168c3509221a4434986270b42421c612805916fa197c32d865d029202845dc8c21007215740cd83fc82930a4c0298fe4828b016432d86530d261a5c0398193028a2e5c64980531ef20a4450583f9213a0524654871f049e007c2e08cfb1ede169c1cb8cf28293051414883f9192633c402c8b970326197c32d86530d2617740a4831b180a170467d82230b4e41bc66a414987f2324c1f786950cb6194c34981a90292170467d85a7168d0a4634986971ff60514148819f18a10a46521814505221a4434986270b4218b46798c9319e201645cb81930cbe196c32e81ad087e2f3401c855d07fb06bc0bf806f043e030c1fe81cf0041157631685c8887f12447bc805300e60e5e05089f285230a440a2c65f0ca605141cb8c99087e0c6c60882f70aba34a432d86530d221a4c34b833f13b6275c30885c113a910fe4968397828a064c32d86530d261a5c1cb819f087e093c00f87070f12299a383c6970d2610fc127801f0496094486490c50ca605140c980730cb6280c2e08431080910fe1cb865f0ca610fc18d81450326196c3838c1b085e1704381c4fd08110e5e32f8653087e0c6c0a2819307de196c3498697072e093c00f8c1b0e061e262e08f6e8e07016434a869117122de45d78f7717520bdc50943978e060cfc56e83968e0732dc6448bfb05ee29ea358c51f18c90e5e34a86930d2e275c4e785dd072d051632f86530d221a4c31385a1028a3264496831b182215742ad8d21033e31722aec6930d2e3fec657455b85ee02bc14980530d2a1a4434b833f0372273c4ed82070aae2b8439e442b8a06100a0a2c6930d2e3fec32f8653087e0c6c3168193028a067c2ad855d067e10ac62145c9854a321a215c19f00b210ac17b82ef16f2088c601442b8c5a1a6c325865b0d32) (q (ReplayFast.packedGroup 6 0x9e23f8c4b10c711fbe17987111ffa1c1a3f6c7a10e3d1fae83e8fda872f0e5c02e47e987320fa21cec60104fd0a7e37786dd053d09de1cf839d0ccd09d613b82748fcf01747fb87068fc71d8c3ab43198af60082188c3110cb20c623eec205208a0fd23edc07116491f5602989f28f37014c3cd414580a6051230bc2930c2d1f4e03890bc8fa3151c0d8437580e20dd2030c04f00c10176027805c80c7013c031405f809e017a0a5c073029507fe02981fe810301c4040414d80e605320a8c07302a10fd602a83f480fb01c403e444980ee11221f9c05507e5053e039814e8407014c101420780a6081a102c05304090416028810482030144080410380a2040a223c077088d01fe038807e84731a4411c47cf903620323e5c81b0fcd1efe40d87be8f83206c3ed47b7902a1faa398c8150e611eb6411905a8da7208c369479990461ff23bfc8230f3106ee3bf81ba8ee31dfc3b847618efe1d823a6c77f0e991cae3bf872a8e331dfc38c47a38faa1f2a3d0c7d50f811e5e3ea87b68f2b1f543d1478d8faa1e5a394c7d50e511e2640387f68f0f201c3f44783900e1e823bec8070f291dee40387dc8dbf20a436f477990521fc23a5c8290fc51d163bd88048e871dec3f7473d8ef61eb239dc77b0f0d1ce63e988028e6b1f4c3f647338fa61cca36bc8250dad1cbe41287828e5b209439746479026191a38fc8110c8d1c6e40786468dbf202432341bb8e5a06ea009c6df00251b6e36d80128daf1b5c00946d38da6004a388c0530f191c1e05780ff80a203fa382c04521851c063488fd48df30d647e346f5808e3e5a2ccc6690b310b9e33682e685d319b417445f58d2617d2362c6910d891b0e34886c28d7f1a4435f43518d2e0d4235ec6910d791b0634886c08a6b1a5429a45f98d2617e229bc6950a6d14e634a85388a671a5429945978cd2165a2cfc6690b3d166e334859a8b3b19a42ce44eb8cd613aa2fbc6930bed17ce34985f285cb19b417242eb8cda0baa171c66d05c50d5e34b8356869f1a5c1a7453b8d2a14ea02dc43d00b51bae02c907a838719b40e146b38742100a358c03f1f01194e02c8ba88c9701645d1461980b22e6a2eec0591725172602c8b8e8abb01645c5455b80b22e222a7c0591709112e02c8b78888b01645b9443f80b22df221ac059175909d613a86aa87fb161401043978dd620543a882a0872b1d740c7c8070e9506360c786a903190e2e6e8816b1c0d0b2602982f721710a4608d81b08473188436141ad8fa61de20cbc2870146048417990ea828b0a4c19f8fe306f61ce440a877480b700cc80080330ca6197c02d9088825b12c4242409b90461c6a02dc033033a088c533403380b600cc0cc8c5c8067016c0cc8c5100b6051401982390cbe194c0d083150d3a1a6404d901b042a09ec86e8c49189a30fc622838705e2094c493409b80b6050c32f8653034200cc18a908f028a08e409681ad0c32065c86e809b189a310c5f190ed0156047c874409b80b61a6c34c81790916123409a83f88067016c0cc805b028a317411c821b0442066462881a1025a197c329831b00ee050c8478619072a110c22290dd1892310c61f82f70a9e43b439e87d30e0a1b6c04d809f220a02ac019423d802642a439e414580b6051410c82398332299a019c0330025051602d8199028908063498697049d06b60d68a72828b31445148144832f08041ca414580b6068432f86530636299c111865b047a170410f8a0b04720b241c5811b00da31740d0812d0286423c34e869b0c9619745268145035a310c148819708fe13ac28884ed02061c44400873b1fc62ada164c2c9026a3e12148c1a1025a1a5434b816717be069400e87111ede200452d829087173e14164c03b0d3a1a6c34a8697214d0a465228cac828b0e545268441028a0bdc64485dd194108f6533862d0446087c1528fef0473016c0d0865f0ca60c6c5218c5d0cb6197c0e78395034204b40a1908f0d361a6403b8445088231145fa81ad028a122c24281790072310c0dc8fe30e7a1f4c36d8239023601bc1e180210152004c5f18033187d08e638980ff01562f8a100c44117ea05140d6c2f105ee323a0a2c20113b904b6028805317f1016e02c869d0d221a6402d901b025a30b45be8c27028a30a4610821b042a067c6158c2304f630dc1c382530d6625220a2c12d00b6016410c8b7c825b016c80d80590d3a192c34a865f0d3204b40d68b9719e232a40a28cbd0436085466a8c7b04f60b8c12982390a3e067c67b4239923a256c196893e828b01640a241ad825a016c80d869d0d3208e411e833f035a086c10a827b0592067c14842c98d2e331466e838b18fd0a4632f869d0c960b8c19f86950d2e0b241cb851f126a0a441298c78872f1a5c6718c8307170e1c129892e8593332c65d851f052106b611e833f047204b402d901b00b21a5434b8b8f059206b41098b93070e28ca0d6c059171e1a7434a86990d2e2e1413d81ac859301647bf423d80b6406c11c838b025a407c02c869d0c96197c32d869917163294657821b042a32d42cc8ca704f631c41718387047a00e480e8be50592264c2c68f81195508f634a8bc51782027c4b4893f105a110c7f0423980b604b411c8219067e016434e864b0cbe084410b8b9305c608f4148c6950d2e28cc532832d130108f60cf8f768473) (ReplayFast.packedGroup 6 0x3f6675684171d613f5e3ac8c889fab1b7c40b46e58dca1a3a6bec4111af934e62bb85988b8f19b469c45c38b8e19542e14fc7804a3f7a787c4131e2d3c0e78182551e1d3ede73f816b1b9d3ebe322863f09e13e5e3348c9a9f0f11442f9410385ee0a4c0814f858c1a02242474f81826e139c28c4f7f8726111a7bccd411a8f34f40b58d469eef39ec6b74f658ada34ca7a3c6030b2d3ce6015805f077a3c4e39786e89d1715b42c74e7b882e10747894e1b8c161aaa703c7fd059537de5e08be28247048c70081211bed048e08e81231c35380e27286aa9ba31d641664dcb86b21aaa69cc3611ec934de2a086aa9a6b31948514bbd8c1607d45de82e29a6719e43f68fce9a5f032c5ef45d5836a1e2c3c8872d1fd61cd40ed820306461752003c6ed0f1e105c1f9800700bd17c62f785f10b7d34ae1ad83509007200c3d54d29807201ba692c4791a430e6c22a4d1f815a05ac0a64d1b8d061afa68cc08b011e34561ae8f64985f0a5c6174105815e0412689c05121493446055811f141d343e2648d098752199a681c04909ce0faa680c1c50491269e1f080470b39230e3c487c8911b1de43ab4853887a177a41fc853111a20fc06588f8911b031c066888c90a7214c46180c9134d33f615681471f6d2c062b78575160132ee03d8cba99f7188c67bc67f0d7933ce25f8cf18d12199a677c3b519d715bc2c74ce38c7a18fc7d74cdd866a2fc266dc4c70a662f4c2834cd5876617442c74cd18aee165a667c5cd0ada163c2348ccb8f2a1f7a5e2c5990b2e012c5e24bb98eb61f045dc82cc97a315bc5e885de998f0adc06d82e8998b15bc3eb87790bbd330e1b1860d011209fa65ec3c707b2008265dc1731f82136a65bcd611dd2104c7754cb58ade32ce2c88bc197821f82658c9d500c132be036822e995b03245ef47018cfe1c02655c3670d7d32a66548db308c236b2654c46308ca3962653c3b7194b1c7c650c79709ad327e3cb871e9937180c3554c998a8e122a64bc59119271dec3ae4c8b8552031c1664c8985520b3252dca5b20e9321e2b78590990711042ef4c7f8c1e31ee2b782370bc131e6220852085ff19f417f4c758f2e2f7a638c56f046e11042f24c6d8972032c7d74c69859a31963b087b898c3152c3604c5d846e0d1c2f08c598f121db262ac77b0b1d314611b81471d15313625c8b790ed53126263855f0a75310e6218e7a988b119426d4c439c0605ac6e54c3f898e14e261dc6810d8103fe8778ff701fd30e6022808e8397072c0e68666986f199c0e68f8e986b023c1b1808c9863115c22e853f01f130b61499022985709940474c2984c230960df8246984700f40374c21898e2e0260fc56f0b25306e23184611b39305e27e83a50d7a16d42024c15804a118c03f4c118a3e111a606c04701e930262dd820e980b02bc0a546e18dc212aa601c0ab015e3632241c4830c0e023a38ec0510e392ffe025802097f704ec0374bf98b021a1c3334bf5894216941fa4103a05e040a5f8c2b106c20b925f2c34d048d09ce139808e97c715b42c84bdf896e13625eec74b0fad2f662b6905897ab037417240f9898e14d2079c0f9002a03ca5e9c3a108092f462c78bcd8f821fd21f6c6030c710f8e1f1801907d92f260228479178b0e6c1f24bc18ec20b2a5dec6630b392ee6321858e8c831ec43ec858f0c82135a5dbc4c109d52ebe0fa82e8975b05740ca4ba983de0b9a5d2c6890a0d2e8e3448314973f1ecc26e4b9b85620b9a3a3c7790e8d2e5e1ed859c97273f248514b8f8d12043c18a4b8b8af217ca5c4c53f08a214ca5c2c5411703057429a4b7d8afa00825bcc7b309b12dce07484ea863315f418c4b4f898214ca5a6c35b0d552d2e0ab8534968f1a045a0c1a30d812ca607582e8964b03340b84af98ece1c92570c2430be92b763b38346956f090c1a74a7b8f061f2253bc2ab068d29ce2b785e494c712e42934a5f80a61e448238feb204600240c94a5b80ee12743d64a4d8a7e14e2525c39921bd209e41385b094930114046437b867e0dea522c70b0de5290e01580a31483107c0304a338afe17ca514cd57013a3742512c03901192886263853294271834246461b8b4a186a507c2f101fd09be137808e941b00a403043fd8b0e0ff2505ca0b092a127c79c4a0b9e8e124c79d4a03803a02d405b840b0b6a16e433349fb8b12199a4fac62b0d5527ce2a286aa93e3140c216811908060c26181830913b70e941d18666827301d4147813907ee00443c983f28e670d84171413980ea0a3c19f81388db71ccc36d49d7883216a403189d59fea064a164c2f705923ff40ff49cf901e0d0a4e5c27707c92726216840884e309c40c4904c93031f3c3e3852092d3140c08c4959836a2fb44a5cff503fd24fe15882e2926f10c40374935804a1074233805f126742ec03f49318bfe17e2496c5fb0d5524a62bc8596924f17ec31085f6923b18bc35549158ada164a46ec09d004a017246cc51b02a1235e19f814a91a703c407c80b505c523361c783f2905b1814355482b8bf617e2414c2ab06852096233807e90470624355481b83161204046481587320f92409c01f07cd20462778104901f1dc4323480d8d4e18e2404c3990815201e2a186aa900b07040fd4803a0fa0182400c66d06751ff636f87568fef0e3c1fa427d8d021af213cc27d0d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a142df50cb8742115a709c54102ba384a23dc6270c61055e0ab847b21930e04857447b86b60d3c3288b4d08f6431a833d0670d81431e152827e969b1a5c5a650c58d221a0433350c39eaa2ab2855c0d900412c8e2a98b2296e7150c1ee8b7282af055c85550c19f7a0d1a855cb79215642fe3ed909ca15741a485590afa15e42f636686cf21731b1c56050afa15e1b2c3688b60a15f2b4c3648abea15708c421e8cfb214e19bc340868321561b3436789e5154e2af455d82a9096e15d44cd50aba1062cb43688b3f16b6286425c85750552266a596cab5159a2afc55689ed09722cb2853c3810d81420e56786d116b941a6834906b8d9a1b3c4c85069936e1b444cb504f865a0c8c4f3500b818a0b327ddc4c900413ec63cb87de9ed30ea41cd859697c3093c0e681bf0b312de6127801f08b92dbe1e88cd096b30eb42cb4b2f83420c52596cf55055215d47da4b1990321d643d882cd0c8a136258ac1eb0b3d295e5bc87f494a30df418a4a3180420b044e7c4cb0ccd09ae25c8a631f76135a133c69707021b0432486aa82af099c0ab853f04d526e64dc86cb0da22d5a4dccac90d922ae2298ca771f924252135cf690a69099e29f85310a6a195c8278267087a09ac2f1c5e30d961b4458c45e395321b24551426b84621b0435e83670c1e09ac4d285e30ff61dc441489b594a21b4451749a593161b444d2426b962a1b4454f42678a62413c29f85350cc2195c32780f9139e099c135499b8f9e1fd42f2426b8a7e1a54135824f037e1aac1318b2e84d71a5429f9017089a1aac131826b136a12c420190690c65236e80589b884cf413c133843d0a7e03e429a84b50cae08c436086bd06ce183c2f187f50ff61ecc3b88829130a266c3688fb111b5266e46a80cd17bd261651886d114ad099e21e86950a7e03e429a84b50c9e195c330904f04cd179e1da8f9e84cf08c467d86ab0d821af4131826706ce183c4cd859d075a135c3da87af0f121d9c2f386430aea0d0c4c2499b8462178c3fa87c10f662d6436889b3165a1fc44cd4b598ff61dc41b3823112fe0d0c156838312d9273e298904f0a7e14d407c89cf14d329a48354b2f8c7211c42ce4a698d962dba4e7c9950cc2195c32784b50a7e1a5411886ab0d821af413383670c4616645f086d1165e29a45ac89cf16a52f8651d8aab158a2b2c4e7c2ab0cf215b44e749c5a10627124dac48f0fe22f841f44995932a1b444da504f8a7e384e29a864f0d2a2d325ddc31f19112d7e025848e95cb0c8c644498387be07dc2ce49078f9e1fd2298c531209e14fc34a8163120e19a4355826304ce18e4238859e920f068c29f844d087a429c85584710462050c0d0901713062f845dd84b1120e2b945ab86c716a92b962b785e50ff61dc453b8a6d0d8e29aa483cb15120e2d7c5a98a6915ca2af406683b506d6384a855cbe1091e0fa4854c2a50fe1429e0d1853f0d2a1b0432486810d56098c31c909f8962144284ecb170d9e2a62596c3b519de3e7c2e68b2ca12f2b9c3678a80a11f1b3c55e4983930626cc4da856f0bca1fec3b88347054e0ab44bb831b0d0626e2829c3b5183d3f9e7f384dc8fb71b443668aa08a63058c5f087db209e14fc25885310a221a0436886c90d9a2b4a805c6d10d922662298c1a10a621a5480586a318bd402e28886950d56193480b8cdb201618b42e04c5f8396093a5f0c017049d1f6e29f86950fb619a435582630c712eee05980f68fb7413c29f848f02c61a5422f87db04c611343f883e88fb71aac12881a30342093c00d81c501ee06645f08bbb005a317c6318c4f17e63104050849500a20a4c3ed504f88ea413a4dcc9b70d8e26e2827c2650c71346634b8d18982f140460b49f1826227c2003c0a5000d273614489cc999f0ecc66742a1814e0a82616c05318590dee147837a8c37128430d42c985260b227fdc67320a53e16252904e805f00bc7fd4d69883235a2679c66b19e5209605088248fe318143f84935814224d23e9c0250fa5111e248844697ab0d845ea4c338a8e3e12610c54118410dd604e8374984f01cc03b8c3300ea01946134b8b8bfa2e2a66ec0dd19b9206e020881a9f4b17b47d2508d808607ea843c45908ae13041cd84ea9703116422b801f074e2e0412650858492007c22b507b811e006422b50778d4e1a9483ac15d0a6a19947c750718086023a837c4fd1495419e32c834e84bb074c12e506386ce346a82fc5790bfa166282ec2b306b20d4282dc55f01f1416602380f690970cc4196884aa0ab0edc60f5053896e13d2827c4171e65412e0da829303fd41262608534888f0e442308446a08b00dc20d858d07792ef61af8bbca08717fc2c2844f0be541060de820ea07f0114045503d8032100a81dc66b0a3140e62a184eaa06b193c3248506a06705dc04650318972135a817c1d10b2940ae30f85c2a053141c2884f3788263cda812c4d10ccd408648e822ca03f13bc0804fff8a2e15147ff4f339e66107420f8f40a02b107c67f50138d120c6a802c66109d5400e2a183db09d619842cb50018a863ffe25f84ea9afb354c6ac840f1aa90a36143828c9ad310546be428d851a35a27fdc25901013cce79884211e653fde3018cd09fdb06d40ff4fe9846e3d627f3c7b90ec20b427f2c1d305a23f8e64985949fc30a34829464b8c0e1aaa02dc05b0c95) (ReplayFast.packedGroup 6 0x26a42b785df0ff21e8c4dc86ad120224247aa89028d5b0334356890d12222b324dcd0f30fc526a64d089a916c619ec50e42678c0a0d742a3826682af18140ab49a993422d543688b2c93431b343678ab8933f0edc135479f8f061e2482a879f08d9251625c83b509ad22fe34b8d148d5f012c1f44641876e1902235cf6908b9097e22c8149887a1abc30386030c0a05242358cfb21ae25144cf825f117e254c47f499f9352254c590425f99f626944a98b1f14022bcc4aa8b1d154215d40e9807b119e097c3ae49538d9e24f454d8a9d13be074c2e582a9064637da235c1490bc5097e0c787830f12097c23585df053212943078636917713bc6d247a59926233a0a4c1490d5e1a9449046cb846229ca0a4c6af0c0a181c21e8945029222ec30286a5138a1b2c4a987a51611254e3018b690d922d4a365c60720c9052635786070c0a251446d89530d96267c0e983b712ba05224cfc6af0c0626e24b0c6cf15911b2e35789610d961b243028a8a92c3181457f495d819a43c460f49538d5e254c36486cb0c0e25024a9c6af0c0e252430386d112c1254687287de928b1a945c090768d5f1abc29f90af1243058c1c085350cae1b0248dc56f03a6177c5e688c892230aa406685750cf6177c3fa875b0f9e2b9425b8aac921b27a44f08575096e243247ec57511f9243652b85de921715d4482c2a911fb19ec36f48fb8b3e16641ef8b7c91f30aa416548f38cc63e6a470c687062d0526470814911cd2386365890a91972864460895e919315bc60f83ad091e18c431c80790c1e0a642ef874704bd22de6348d2e916b19941ab48b38ba233ba3cfc25714e51bfe25886308d5f2e7c3578cfb21ae246c87b879f0dfe22cc47e88fb1196238c47c88bf03a615d4467875d0ef616442e588fe8dff2e7c35790f70f3e435c21e88b5116e254c57889ff16362a7c0e9807b119e1d740c7878304be1bfc23548b7a1ae10f445b8a9b127a2a244ef81d300f60aa4464875d05960c8c55048b7a1ae10f436788b715e61b444a881d300f623243ae89fd119f0aa418f82ca919315bc3c18789134211aa460c2a9063e074c16548b78da22c4a45ad0f7134a1e7e5cf86af1236435c67d879f118222d447988b71222233c48688eb076e074c2b682a9063e2f042c948b59236435c46488ed087a435c48d88c90da223842b788f5076e26ec45a81d320aa1f5c3bc85df0c1e1af4337868111a2240415484b70e35238648d890491931b3c47488b111c241d446448c1923622f436888c0923715045c08a688f3f1abc67d8b9f087a246c490879f151e25145628acb076e074c03d856d08da332c2c9479f887a435c06686d116a62bec1db895d00f611b43cf8a170eb62eea3d2c3b700f61e92490cb9f0d5e246c06690d7087a24844cf843d21c60edc4dd87b509b926ee2b787830f1211a44d0ca550bbd267e21e8b9f0d5e435c48d8921158e10f43578cfb21ae2e7c48d86ad124333ec879491b99f610f448d89a1124226ec4df83b700f615b4236879f0f8242642c7491b887a3b6c2b7899f076e246c03d846d0f3a1de42ef860f123f0e04361491b92361b4448f499f93121b444cf4edb93261b444d9496b8d7a183c2ef491988da332c67548f7894a183c31a48c78086024a357c5e3210a29a44b586af1177246436588ea8d5f43dc5cf908514d225ac46388bb087a23dc83f86cb11d215bc0e983b720aa115c3eb801f00320e6c3bc81fb1db61abc2ef507f91de242e368890a91ef23dc36588e0917722ec36588b0a0eb074c154832317824152684c2a906460b2a463c8c70d9622f2534c54106ba41d24b5c96b14d12c2e1d38d0892d743dc5cf88db12d610f483f8b0b00f6436c4dc4aff95261b4457f496b887a2e7c46d907f12d61b2c3648940a1f743ec16647a5819a11b43cf87a50f661cac26d8b25096a050c29a507f8d9e1b1c83f8a9300f62b2486dc1d3076e436a83fc6c720fd43ee872875ea1f3287418f8ac6a1ef3da422b50c78c9e1aaa37fc2990dfd2c2657d86c916112dae5b586c916a942165cf90849c27010c0464b9f86b6055c7098b9f08ae006404690c6a1eb439c3f1c6cd0d9e239a17ec2fd0fc632227c1cc93059d1ab606686ad0da22d6c50c85750cf60aa418f8c890eba1d5c3c486df0bbe12dc3078f830d7943ce06686cd0d9e279455d82a90cea2b942ba875d0eae1e2436f85df096e183c13e8aa6a1e31f7c3f087610f2e43a687482cea1db0a9413d50eb854a07ac13d50e98c8a136a52ac60f14a943963cb84dca1b74154665846c973f2e7c85f508f875216225cfd083173e055c86d8e13087a08c4857906921ae3d5c84790e7019a43a43688b5b143215d4154831f21ca1792874cacd13da15d415485e50fea1d6c64482cf063a07441528226a11f1b343678abb11ce27942ba80cd15ca22342f24b9f8462055c709843d215e33ec86b8b9f2107420c5dcc6cd211d2e7e8348bb921c62e7c06690e792121b444764b9f973e2afc50c8b5505520c7c53990e5911a0b325cfc6d1173d438e54890e18da22bf25dcc6cf0d9a41a455c88e713ca2aec5458a73076e033419185cb17721fd25cfcb9f158d2c2e54886cb16152e7e53983b7173e1fd286fc22f21bb289414150db8aee165c86cc39b08ad435e1bf90d58d061b02869c2a50c7143461db8f9ea19f)) (q (ReplayFast.packedGroup 6 0x19440ae912386ba0e041a8426b86ba19b4159912322ae420c45f911d213a4504367826b167d2f5619c8bd4a283450455e51378fb21ec4643913709b1455e89182b30cda0d743ed86cd22ab1b4445f8ab5159e09ac54848bf8c0a22fa8a9c43d14e545467d18756a29f19f4154871ea29b11048a4514b9926307a53dcfb1183d11a653d8468a29319f489cc4bb227144ae220912aa10b0d7400d9084a28f074c15484bb0cfa1ff446751458cfa450e15487fca2832abc1358a8a98431584610513f81960b3289ec2a90cfa1f3a89dc78d0fbd44e67da8f54a26f03140e882e8a26b0eb42464893875a164a2a8c5510aa6224a61bc56f0bc12da634b8c3716d144ce322880aa263074c65a512f8bc22b0e2b7857515851c5e3ac8716a25b2c2c22e512b94c644a646185de89a3007c2684c6d85520c8463651278b9a2f8a892c44108d11b2e0e988f884d711041db903104d61ed40a187890d963e3a3dfc4bb0f7d448e0ae838120b91efe2a687bf216d44863e187d6a23f18e4881c21f0875436e4ed840a8f070edc4dd417b86ba1e0c15986971f2e440c0bd90daa23b438c3678a8aa23712cc31c51198cf2445e25b8ca4a207180c8815115817a0462889c4c921892bc65788f54a21313241fd83aaa20f13243334fa38f86148a659c0e703f20ba2650d107008a065264dc4bb0a9a3e8a634ccbd0b2d22de06588b6979b0d740ae8c6917091e0e3c1854119352bfe1d88f9e8f071e0c834496b8a9625aa47ec60f0d791e0e3c188f3923e1b343678aae8f072f3447e8783215e41fc57f86d119660d743ed90e3210627b425c88f308820aa40a18ca1075a09aa650c6031fee444c33d8acc95ff42bc83f8a19055232cc1ae8edb0c0623cc0a1815922121f1c3ad82cb03a22bfc2cc857d197923ce301910311e60afc1608cbc8f0742bc841907f179a445425c86cf0d9a0d744f28ca11516180c154867508821e0a88ac6cf0d9a32cc54c4783a2260eb43c1511391e6165c0a1856b1f6a3d7a888c5770b35433e1ff90cea217180c69c50f18c06167a47ed069179a444447e86cd123e43c425c86d10d9a420c220910b150d43c636690e291fb44445e69077196643c450c8afd15ce439459f8b5d05520ec4857903115fa11043d787c30a42152c67d88fd16b543c63678aaf0d9e2a2c4f282a906461b3c84184410f060ec4540478386ba40c413587b50f72050c3c1876121e211b416682cb00f203140e881950d4a1662888ccb30fb632cc84e510f90321a3a886c4b92219442e1d884a7221544361d884a70882442e26b84690f061ed2884cafd21ca2cfc7af8b5ca20f023c0ca5105802e007c1f2507786ba41dc8575103a1e23e6c2cc510183e2167a87fc55f184143f61e5859c93bf0cb44ef497793220c9c4bb50f78afa07842ce50f387a2165a878c6630afa2da2872cb3f09722c5a805c4db162d21267b08849109a0c9c42a49719356262c19389709ed3328476d4f619ec2402c7b450db83de0ba25e0cbc109d5424e1ae909306a1430e83a8350a13312fc862508582b22da283fc35d20ef05545cf5075857e0b0401050658cea19cc4f0500b865a0c7c195885e9ed327b419088789ec30c8c197832d10b5381e22e848c90bb381c42e832b13c93b6e50c831f157d381e18f832110e12816339867514092df615c837f0d062df418d4d158cd21a5c15f857d0ccd32ce2a28c9b86ba19a434b8c9a8c8b12d4322900b09d523ce2cb88f30b3d3286191832d13c931a60d5835296df18245b74bcd8cd2182445f4bbb8286149a5cfc2b906fe0d425b1c23105720dfc1a74b23a09a10ea3dfc7c70f7e3e8a58dc39b08b52bc63df87c6829305248414a898c1e18ca48dc6071699232e2a88b228ff303f46d5414995e2052422c47a591962afa235c57516c505268348af1029211ac261845c88d72bc458d8149215e181433586970a861aac5a6846b123e10f486b86ad0ade0cf43fc87a50da227b47bd82a903a6246c544860f0f8e1af47aa868115591e963028abf12be28640e987a4923f2cfc3688ab48ff32bc458d8149215e181433588bf0a8611ac21e90d70d5a15bc7b6845d123e13ac00e80190c1e031407785df0a161fd43fc875b0f462e7c5dd86d121852f0606f851697772afc5dd8a18973f28445dd8ab49703155c2a88b3096372c6c8344b7d9a020d3a5b4c2491f1d2d4e036843a96372bc422c81490a86181458d856f0cd642bc67d90d7169a1b3c3668abb128227942e581d305520c8c6594b1b95e22c6a595c55716552cb6331834e963711ac4d04a898eb61f041678a890b252c4e7b0868e96131b444844aff8c0607442cf4afb8afa07842cc4af18292130429e81630a692b96342866695130eb406284ea94ab14f426089a58096254e02384ea9193180c7b4425f8d9e2a7a0abc6030c61052612f8149134a29544648aa108d6097c86b8cfb029211640ab89529193097c54447a58f4a2322544c6cf14af1b4458b4a5584be178a50bc2b906ad27fe1528282934b097c4d249fd8552381a12fc25f210527a625c89be937726ec67549c5896e26fe1da8cef137732843ef49b9876e25724d4c4b9122312dc593425f8292097c235c60308d5243630190f684bf42bc12f8681214d1ab65aa82678da22b1a12fd069029242bc12f90d719f610f448f860f04ce) (ReplayFast.packedGroup 6 0x46062be81e30b31455602480f497032e048aa8b3ea2ff196c3554a7d94fa2b4a8bec57d22ed05660108159218545ee08480c2a20f1a248834ad1849e0a020fcc1f915a145e611b825a9f23048c6a8488d911a1782222c5c91f221112410c76110421a3a76ac3cd098613aa766c61f0be937766ee8ed504aa3b328bbc6030b3145d60d281ab06a145ce0ad8fe299e3131c6784fef846e0d0a7c8cfef1f2209542ae4825806220928b8c2b305c945be1cd8020a2db02ac0804a0b8936282a4e1c9c312451c3e3878032874f0e9c22a4fa18cca198c7d0516b89723292568c36115a145a608b831694fb29f41b48a2aa2cf17e40df9160a2af1504267815b216d24460bd89111621424e06c815921252b460f2915b15a145168a2915695a3035c1724a3f947e08dc56851658c06458412649c3930e08dc4e14d6f882a10846b749cf8d12273a8b1c5990cc60b8a8b0c2470bf1457e2cc86630af615f4174915d81ae00828adc2b5056e00828acc2bb22b1422e022908aa247131c8915159857a00828abca3d06e627b28aac553164d42268448312a29b06740d18190a29703ac175501382a603440d7818c9fa71a2426582bd0ccd22be0d585670352404a451c6891fa5227e0878310912b03741754857912a215c45789c6912b21ec569832f1331215e196885690d30da443445518aa2227c2ab8894913b228c2a6889ca28b0dbc1b589d8974b045c5d240b5816a02dc33351438c021a4c355512f833e0642895c5471425448e2a08532a1ff0aac15489d09fc7133c29a49df93be0c8c4b849fd9fc60b2a371c67d097611042ab86e313f933564f5887701fa2aaa4b6c56f19a9215e4cc833110ad21264248331065225b284bc231212d42de22b8538a12f10f42f250858ada224a7d0c3ab20e93d7e1cc840698db3d846364edb8ade177a76bc22d1846089a636c849132e0c944bd49fd8aae27f25e6c2a922612a965be82e294f712e425b8aa493fb12ec7d048c3876e230a4b5ca7b2061230e1da8ad6912719f48a188c08f3f0554891417b897212ec586415d82ba05ec3cf89a116a91e964618f5e8f3f1b343cf815d82ba420a2c1d14b059505762c186cf12d62f340ae856f18da224c15c8651054e3da44a088bf03a6447416589fd0eba1dec66a8509212d160e6368bcd167e224c15989b712be074c0ae854505720afc328866502f63b6c3d285830eba22fc285877b15fa116419d8c1f08823b5c1d6895303f52f365e6815c98db31b4841507f83a63e0c60f4c6d8d9a31b2292c5df11861492636c15d18da142c44982b90ca20a9c4b58f6122560b2c3ae877b183e14243688a87117e41de1d990e298db05742b788930572194415386d1155a27b445f90e3179a453448f496b91260acc8344893a10605745e68c6d12d61514335835d0ade421436790af12822abc45f81d3223a11044fe84bf0d0241fc5b48f69112527f63678aaf20ee2a9c25d89fca10b15bc0ae8bcd18da25ac2a2866b06ba257c0e98b3f215e22fc57e84410b0612fc340907f16d23b6c449c1431125160e59f856f166241dc25d90b6825b18141e7812c8417160c10585c498db05746369068a0170f24275496b8d9a057487f84bf0cd60d744b5868902aa2da2457cad3065622ba4b5c15d21fe12fc28590850a8a19ac805835d20d23d8484190af0da215bc34088bf128e2da487181d302861104449c8930f8e1fd44b5852491fb152c47e48938f821d6c16882cb018a190c44984eaa1ff41dc805908521fe420a895c1d3228143fe834815d0cd615bc36888bf155a27b487182a92299427655a831f142142160ae891f179b13045e6500b82ba31b61ae80eb05d20b942a290850d2e42bc19c81ed03be19b45be8f5b09d609dc1e286810a2d2df60ef81ed004105760ae90ae96c7181424747db876e254482a415d82ba05ec4d0815d0f3f05ec356426b9fe22f8a0aec79f0fb631b43ed826b16c61e7c0ae90ff06ba420c36790690ade2abc0e984b913fa2df427f90d693fb27947b4867513f931b6367894096c71f6c84e479f82ba43fc3ed8681162e2cfc872879f16ba15bc1ae8c6d136e1afc360860f0a960d4c0a185230f8e1f243ad87890f4a2d8c2f04c6d8cda41740a186bf117e183c895911c8f3f1f6c5ae856f02ba43fc872837f14321e7c4db87a505521d5c36f867b22922d6a3cfc7db16ba15bc58b815d21fe2cfc4af835d0cda22fc88e8441076e31b40a18a630f8e1f243e0879e98db0acc8728b5d1f1e3e6c11882e90bca03143fa87b320151f6e36687da940b18148ab47db940a05743ed86d118da12e487f868102f60d7456786bf0d821c04307854b06a6050c29191450f9219443c4834f046244ba636d0ff123d28160ae90ff0fb6281448f86d109720dfc4cb8acf13da31b443c9159137e45528acd149159a17348aac50d150d45260d58cfa940b1b3450251458ade2ad445f86bf1522183c89551418da2251a502c2b30cda43fc1ae915482bb09ac0ae9083213a41a42b7907f1ed245043678a0512822a9c4f281d3096e27f28a0cb31096e42de50c91450f49057613587db21061b3436890690ade2ab425b815d156a41fc4f682a9227a45243e38441216e438c0a1915882bb12dc1ae815d22822e7c54889ed076e0aa433e8ca4a2b322fc3289122a2af188c37f5141917e))) (q (q (ReplayFast.packedGroup 6 0x2224580886511063d644224d43a3e6350c7088e0d1c1e00ac401483d907a1b3442043018b76102c00f820f0c4e1a0c2048809074a3d1c00c882f0d3e181c31590db06020ac40fd8431045d3b4690086269d8f3b4476182891d8d3b46142828f1da1200e05288032161485690090aea39f007c0e4917707d501f6050846309223fdc03e518180321012894c503023a3002858c461239d41be14a8004859306d41644ff7a16212aa7dfc04524293e4630f91809a8b003c1f9485b86aa068c1a7485990b2216a6a0c2a5048d27461b5836f13a1048e0a38fbe823f048c7c88d41023e35127dbc419082a35626bfc417081e35fa781c01f07d1320e2ba8c8282af183c25281568b7f15dc3118cfb0cfe3c0c2df4ae5897e2b927b3c31d04593d660a38c5c9e6712e406484d88a43110489485209e0741bc7fb46ff8c0a1bfa73bc60d1ecd1d0e3a186f09ce708dc3b38f589bff10647994dc79bfe371c0b58e769bf73704739816b1bf50e561ca91789b0b16a46c24dc382d6370a6f5cf031bd538167db8e04a49336442c68d9ca48f139c1f45245898e14ea47dc60911f5490e35390d2a48312c435486a707a2123c2cf90ad0fe148fe3048596a47b12ec220913d0fea177a802c54307b640145cb520d899a483291dc1a31f1d48e6121835b246f023414041e38afa078c5cb523586be079c13d52338abe09f2918c6cd154d48be36689e4a4530edc67550bb975648a46964375a1760dd2916c8a50da221e2911d223135548ae34f8638a453105c68b52278dce4896385916c93c30c8c19689e0a4470edc4d152218b2a2cc2665c1b5040516563688aac88df11bc665859494571b24515521f8c860b2a437c6cf10dd48767f8858ea4371bf403151a58ada24124efc0a5234925c64ef897114020c7c5505219819a242290bc03f0fd14856334866b0fd123fe47f80cb1189484e3688b5a914f286444ec6d113d915462a8889d114d149622085249e23141c28484049ca33bcc72882f71e2148462bf86250be927ce335836313e5483e27e86b2a41b2934905c1a50a6532ae3078caa9027005c40952098082024a903c6cf10e148160f592038c1616624c7c98f0041480634085650d8147fe113822900da0cea51cc67f0c4a17024a1c943159608dc51c51fd8cd61a5429e86aaa3f71a94354827ea3f300e40474fb39f3e12dc7d951f786e60ab41a151f5897631e2766c57f1d9947ce6e4816b1cf147c6304859ea3df1514275493f866624fa519c61f1465064635186a1032147b633682e50d3a199a7a6c6c710f51f762d482930fb9082e342820b0b02008279ec5ef04913bf612b846512993bee1d9858e9df33be477d8f3d0b5a3d3277cd1ed1df2169477e51ed8b52169c79f4e7d9cfa05ac6e651eb803a100a8f4c0af0201479e05a80eea3cb146c69050918396091a213c4272121478e012805ea3bf00548ef51e1855a0d126ddc07500e636ea8efc01d07cd47760cd819094bf0e8420545d58b5217541fa47d594be0fd400580110fa946d62fe91b4a3b7172c2d951d99a5208928ebc451149904a60948dd1816204624c4c0cb1ba125be4c489dd065a25ba4c4c327064626228eac0cd1911474e29e905a916f0aa419188b6a3a316048ac88a2a39f124425551cd809607ea4a6c94d0da224ea8e3c339238d472e8ad802101a60b928e4c35905d116062c084010b89471e30181ef15f63dd42cc82e7073e01240698020a38b03ac5f851c38a86123a8e0c687230315fc2e0477b8ade1dec3c491810b2105be156816f06d21c943b38344a247012c8b74fc38abe448a7decfbd0a453d2e24d849509463d2a5f7c5ad0b4e3c725bcc0a70955098e0278bee80cb01942f791c116f2098c32786a10a69098e31585ef16f2093c125801f04c63f0c22b51c1a0ba05228dfc461208946f624c839307e546ee1258247039a17ca8dcc439096546de23a808d003211528dac5790be946ce3108632a36318842fa50498a7a41228d7c1d1045131861b38c60a35b246c0ae51ab87aa3d1a8d4c2ab0dbd469e15386dea30330dc0e8823104f52e2e3108b8aa2e702341414ab786b62ada570c60115c133461ea8cd0847b06d411e904a800f124c00342a185160a82505c54b14153b362fd8ecca2570224895489586c22252096c543025932ce1b08cb29f2f1a447cb49838c1a260a5bcc5ef16f145c63058b14972f18245cb402f813e00ba852c54122e5409e305918082070d648b8405380a6040a244c051204d121e24486a5090d273614490a50dba27328d2c41d0056017a8d1c2a503ce08ba7cec0491f3a03c28d0c5810805467e01d806ea33b0d7c0f382e2a2934524380519b8b2e2bec65e5199819a428a8cbc35f0d5546567e88fad21453f060ce86c093df12e406484d91f823f424f5c6cf13d5278e1b081ef0b32198c659915e939f0c54109831a931f45644e7497d92fa27bc191899892eb25d44f1898ea327041c18b49e38646278a4bac32d064e25d21efc60307be4402785c2371e15271e5158ad3063e271a8c8c57b079a165a8c7c6c710ad25de7b489769ec3167c2cc857b07c931b663688499ec221224bec327065a25f24efc9df12e1463630183e12201462e33186550629462610481cea30f01bc115485986d621628c2c1a50a71460e34385c4a12741d42a290930041) (ReplayFast.packedGroup 6 0x1cfc373477580ba018c052841f0832368c6ce87459ee6367a39fc2ed0e161c1c6c747398c5a36a2383c19b0332362c3838d8c8e271084052861d892a098a250c1a50d8112260cf8d8e86ef07146d384891b260a542d383771b16363c0cf819d1b4a366c35a82f7040a1cfc3a2861c891306b41bdcd8b06ef066c6c741c58942128c24b849d1b3e36946d18da1085a483a0d6c72d054206b40398376835b34ec6cd8297035a04846cc8d8f042e084c0cf8d971b4e36446d280a30052128c35a8d1304c61ce420c841f084218746cf8d9d1b4616847b941ad9a76366c14b8d8f0332067c6c68da5094606b40148d91042212240518d96835b067c6d286b5094606646018d8d052e01447ef80a31b2e085c6cc82f1141e1c4c0d6837b185e365419e81c51a81122605780730912298417880290ffd1d3e6cd872d833a363a2e9c72d0b76174a396c4ed003e102c2e9c5d31b3d14ae2dd840a87eb12441c884488543080c6c7429d85e2362a101c6b107ea008c10a8d911b3a00dc1018d9f071e369c20892490542368c0cf8da5093e13bc1f984390f161cbc1de823388be12ca101c19b1b16008c0ce8d9b043608646cc8d9705e208ca011cda71b2604ec358819f1b4a080c6cf8431053a2fec6118d950032008c6c892490372101420185a10a063f846c587370e5a07641298d9704463664179874e8407080c1fac19b1b15080e6c98da70b521ac46ce8411071e067c6d2849f07ea1e447f5878f1f16080c17b87748407080c006881085430a84295474f8d62087c888874f0eeb06746cd474f8d62087c6d392491b3a0c7407d83670eea367c218874f17f613b400c82190d663dac1888487110627da3bacda70d62367424f838f08221f743cc474f843e36443a7871304323fac8258d9284670a241c387751a76028c09082328eeb0e1c1448299063a10c409d819f0d62308c0378da51b3a364400c88bb0eea0de435a84051b5216ec11348bb886240b43c2874f09da1acc7b58da11b46369c1c891be8e9f04141bbc74f1b190a760ce8d9b03360a4c0cc8d8b1b1a0bdc45d8713035a1b747f58fed1b2208840df8d99043e365c1c38377067a091c128829c917704142768431207a2fea103c2071ffa0412415cff500c11ffe6cc82131b211d5620c83f50dfa3f6a2eac27717fd174e0d588ba85430e3c3aa849305420fcc0cd8d8b033e22ea150c58d006e0e3c3c5872f208a117c3c986f10f221cd43aa87b71a7617546cb82a10ba51ede05280608543411c2498055014e0a840ce90230512366a2eac6b11b3a0e3c3aa8493043e36449248037044636642ea87998432364a3aac417081e34ec295c6b11b390a860398d8d00ee368403a8d9517620a842d48da91b2617bc80b84591a0214ac48d474f8332363a30dc10b06290e4e23890d8801314bc7c940018b4e41bc000800919610a861c982a10516029c2d284150926186c3d587ff095e1b2430e461b8b4a10543db86cf0bad0e4e20a828b09261d443a78755208e1e6439e8bf50c362de41c683930bb6117c22b8da083232e4c850407d8b7601f40c8840b14be20aa0c8c19100fa16ec5e984051057007c1d2820f10560e0c313419180fa06441c190ae83230fec03e81ab034e16ec4f38681032220be25f8f10832330240e481c7105e0644336887a94531b349034a1f8c0e0a9491a41918a1a064250bc9a10d5921868a0895e907b1b444af41918862302400d801701ea01f419d81a30b7607240e381a7033a20bc43082a5107a064443d483d867631b404587e71079279e03e81a31812071c0e4882f070a3e3c351887a907b047c41e49d3943e2b241b48a70911322244f38373146d22261b7836b13a521ee28084f90ccd21a642c886910f52186820822e90b321644304887a28a29f2436c9e506e628d242dc56d23b501f62dd807d242a297a427c35b10b5211655088ed019a265a180c541169501f62dd921508160e9441592150b76102c00f820f081220241d28f470032183c31386830d82152c0d4819f0ac60c0403e806d066e0c540a082b1018a10b42878639054a2114243884f2105219625d8520909f41a485f884f10ca1b3c4d08a8b0fb62502432d0e30d5a257c3edc1d30fb5213e36886cd14f62b348718ac7156a15b4290407da42a16ec205830100321024404807d14ba211631682a5011e022c401c547090901f690a85bb0602102403e821114b91f9e8f98e0080fb48542dd86270816007c10786830d820c042048a5d0b764854205801f041e069450b86270ac6067c0d4868305da102440483a51e8e006400e840d0c1e18b410b82a50432121c18a82a70562219406280ef02d201f43f388450056213c0908e211006387a427c02b14523a92422c19f1aae352c69e8efd1a991f9e6a98ea10242387203ec487034a067c0d4840d0fce2114757807d195202bc383870d201e05342209082908b2224443884f20fe211203ece891d0a35247478dbd0052095c03e47e7890e06940cf81a9081a1f9c580886d08c211946e9486d9116213c196886c96032c046af8d6b1dfa34fa580c19f005628a64018ea68fcf3a045148d5700561f9c70f4865890e063408f883d1886350c4328b011cfa351c01a80630dce1c2c6888ca907163862580c8831d5e306c70a48839106385c2328da29107119c2308da090cb)) (q (ReplayFast.packedGroup 6 0x46447a386610afa47bc5b990aa85ff0d9c17f4c5598aa3e7a6abc2a710152e7e15682fe86270ae41bf8313062a06840054b2f8d062e7c15c837f165d35363068b4c98ab31543da4d4b8ada17342d74d4980963c0c0fd4d47819a05b24e3c591192632a24bec97d138d350e038804f013a3f1a477caa3019a23ba362c5631a8614dc29981a30cae1b126a1c6a5000915862b083009a831a0c1c183129a7f0a0c13c835b049d34ee0f3919d06be0bac141865f10361c1a695c3d11e8d344e0c081b09a2301249234ccb8c1e16c2658c0fd0e2d32a615582ce95f3051c1b48fd115f2478262cc4410f4a177a130c5fd04c130be156880a985b124c2554c1b83a61f643ac8c11a43e1642282c5050cc2475a601c663057a0aec5ffccbd1e8d2fee3a785891f4e005c07749fd855627f25e0c3d123e12ece2e58df69763482c0b34baf93b6100a5d2c017003603c247dc01b003e441447d83e89727123c29f845d090d2de614782931d292d2e2c680631e260efa594c49b18212c06023804303292b5605b8fba9593178462c834294fb0c640fa86d494e301040464717818e0c8409287171911101e4ed840694bb153425d8af11f9d28de336915b0e1e199a4bbc977146d29465c08b60946f3da44db4a0f8bfe3e1a4fbc01f048d279e2288926926f04d48cf492d8672225246cc56703561c0245dc60104860d6c14041f381ce07ca451c60703d227fa441c6210d7d17c62fd8a331d9a3e542f848698d2624b2431d19b15f60c6465e910090b3042c15c8a5090570d7c8ad82e88fff166c2cf86630d4e0ba23fbc3b70b1d1f761ee9038866b0ac419a80e105cd1f561588335171d1ede158833511451e6e1af8bae8f330d7c0f3893e8eeb123c2458755873611720f9c1f3061d1d462b28ba48e9f007400c80ee8e8b195c33283148e7f19a470d4469888211a48fa473986be0adc06b8bae8e5b1a5429f87078cda465a36ac60b0b39187619c91a28c2f0d8459445eb846e47da2e9c545178116f60a18a768b6f180412185f88a0b114449843738c1607ac69c436f90b221a41b7837310c513ee01d8936891311d483d437b89f6141440f437788ea02421b6c47918710c3e15991c8854300ac20e87b6853b0bb4665802910550a6e20d90b084c7124c20787f684c315e42ce42038bde093a0ffc50314bd07162f580b988ba115c29f853480a7093c6958248804716dc2de8666801b0af405c830f001734ac6808356800b1af432a85f280031dd4000800d1b4610846d34001801a368c0008495040500066c7800d1b46014c000800b1b26008c0cc819d1a7636346cd807305260012029c0a50ee900062d081ff1b3e000469d843100a501d60df82610491014e0ff8d9f001a368c0058d93080a10245e9801907320e8c2768da1090e01bc03b8c1b023604346c580531b36068c0d58d8d0a76369428f8ad4800316840ff8d9f00ea00042028bd3073236846ce8077053501d600581c51b2500062d081ff1b3e002c6c984291b4e3674000802b1b52098c03a807700e636546d08d8d14be17bc0d18ed0853700ac13141ff83fe0dea10dc40f119907fe6c7800d1b46124c0058d93004606640cf819d1a7636346d28d9b014a13bc30b412185ee412a006c7751b4e00340518d9706ee1ce2006c1210016364c0068d9f0b5210643ea81c585261d3a006c00b1b2604840e28da100ee10b43968d9b185a42041bd829305ee1e6c0ff85a1001a1b5420441c5885a0712000c295000107161d0800b1b2612245d98bb117a61acc7c685a1035a3674015841f00c21b9c8088fe11b2a07147c98c31098e058c62f41c58afe17bc2e041218912369424d8da10242103420f821a824307146d480970912369424f8d9f02421b9c24d8da100c200ac216821b835a3672090d011013602640058d93024216847f08193040a36540d9800d0436362c17b874e843706840d48d8d1b4a126c6d083a10bde093c22e833d11b10486090820389123692090c49b053a3682005c00b1b1e080c0cd8199033e067469d8d8b1b1a36946cd8377024201cc6d48d99042e084c6d38d971b22028c14480290436368c14d8263093e126c6cf8da10b760a762168bd28537107c20c8d9d1b3e16ec7b9421b884218720d6c4710965002e3ee870b0016365c10b836d1b32366c6c7819b053a1c1a005c00b01461dd2005c37b0016366410d836d1b360a2469d87450dde1b742448da520fa013c39f82131b221f7404d870b035a36a46c781990542300c14d901f04a6367c7ae8d9486db1f74385873f034e068c3ff8d8b1806367c0d681011b52174c60442a1833606640ce87071b1636346018d9b06da0da4080807302a21554811400b80160e1c3a7400b80161d4483e879880170c7414c873f0542002c6cf822f037a30248398da880170a8469d874520fa013c3ee870b0e7e1ffc6cd8289110641046d385a10912369424f902300161d52441c31d053208ba3ffc1a7034606ac6c58c03203e36923eec6e70f331d143bac2a11a751d166d387451b2e08446c880290eea018c6c784190336367c6c585bb035a36a23a2c73f0146290c7ed8bed1b3a10646c88d9f208216ec5258da90a0606b46c5473f841a0a8469d87990422365c6d380a30e7e1b9c5218fdb1b3a108420c87451b451e661508d3b041a36440148da70eea) (q (ReplayFast.packedGroup 6 0x2b8e54186d115c53eb64938f691b453e8e15686750f9d3e3e3688ae69f0f11045e84f858bf6188400285f3035619544414f7f83561af27bdc3a70ccd134600d84d0901f19e42b6880e9eef06ac5c44b2d84862cb42db49a787c2269c2754ae986ba34da56ccad911862ba25d6c35d17593dae1fe866694d3034c55241f383e629a27b4c58508a92e162fd91b293a71a044e94a6994d22e1411f84cc99ef189467b4f5d81ce45727acc38f07753d460fa860b22c53cde30288068c2f03ac30b866523dd3c4e7c580069e2321a40ae4f0388263ada77ec0eb23dd2ede29e8bb69df719942754ef786c60224768c60d05053a46075836123de19941724e8f818a2f7a383c6070e0d38ce17882ef1c652e3e5c78ef69cfb0ed488b4d8787aa24a2237c3b300f6129c23741238976048a20ac4151b0e3cdc7a04e67a12217e2730c43d1ea910567c284151b05397630490029cab05941b24e1f8cd602d42708d929c370e0c9004e1585561d6484a880b03a215ac8bb4e1186fe220a6fcc1ab19ee0e124b0c6c712c114b629683a6933f11044cf4d4b9eb613aa4c7d107131d351e6a38e5d093639826a3c49f0932399a0a7d00f029d2a5e25d8a969a671a5433384cd899e13340104ccb88522f4a1cec35b04860e72626c16516af133c061429b814e0a6a3d6c0730f590a7e051829f14852cae5958b56988b16142c38d7e9377172c4dd48078cd6201a5f8c149169d2e3e1798e5481a303440c64b259e522fbc7794a638afe21ea4e3c49f0826271a509c35f03ce0baa4e3c8cd0056486a3bbcda70eee46f20fbc60b03ee409c65e48f786662fc242bc665098613145be861690430edc4a887f68f97196433185c08f67122c81f84848e571d3c84347278976051c62c47258c7a15b47f8463d8b9a15b477d42418482161c8c444bd8706346a1d7c6570d790dae25d854d1a650d162e683f10cf21a9c3eb87df0e961e346a588f71e9d075e1b190e6839f161c0e7417186c605c40eb8b0902e238540eb8e7d06b61aa41d78a6b167e051c1a2832b1ed22294344850b162e4394066836b0ed61dbc3d987290f46136c5928a63075a119403c843d14262bf21b5c14721420dac1b38b610d823f442a58fa30e490d1625e863d018e0d1231ed195167d12f66a38b3e875f1b440ebc171157e38540b88ab503ae08f615281eb20be20820ebc171158e05c43958aa103ae142454341d79d2a05c4566856d0d520d7c1b1872b11da09447bd8147154239f42e686c9215e075c1d6858f0fae1d9c85083672401075e34085cd0ada12fc0a38835106e13ac28580c510f2271c0eb816d0e4e1c943ad87c10f961f0c3b390a30b1e215c8508321075e18f425e8367047a332c35f472b9cfa05c41b1825111da03347e287b90e563f447bd4b15828e384244fc67b194903060b381a10182007420285068eeb1aa4353877490430d8c35381eb162a0fb48138e1a8a471b445354345962e142c452417186c61f8c36686cf02e23a3c73e8e1f1c2a0d8c1ad8aaf028e0d142e785d115760dcc55c4345955e42e45c78681068a0c741978f6910e2083444f83670a1642846268a98868b0aac85188210eae18f43e187670a4631841a24b8f957619c45c7832f10412e3e55d8671081a21c4410831d1ed22e3c6fc850b1efa3a0a410c821214505c63668e910d9e2a0470a8aaf0a122a6425c8e8f06c6239c0a38e7d1c3e49045458ed121461d5c3af87c30e521e5c5318c4502e13b4673e832f0a1a21c2748c9a10d4e0d8c70a8e8f1da21b3c85787e315022abc0a382a5215218cc54586212402068c841845908823a42768c5cb1d2a3a9e3678aba9d2b45248574e8f86b63a263668e858d9e28d273ec35f20d12e3e6de81a3171d387e1b1835f1c3e1f8c06690689c3f0d8c367835f0d9a42fc83487e30a16031c4384e1d83d60a94878902720be0fb470dc7051a7d07de0fb85969a6b0454061484b909634d419588669a8f051c8cc8fad1a8d07de18c81f70b3d38667de91e09c2f07740f480209a6b212c4c348ff9a6a3f1242bc2ab028e428c1a2852310ae0d9c2a58c3a90ab215447f80c9018e26aa42ac88f1082033442a4e159c1e42ba708c36923c131a633182bd18d1383e3548b469c1b477c5d8496f92de268c548831f13f132a6149828f1dc5319626e8c6519512d1e2af8b4720b5274e66d84ff034203e2444c88913a537de310923286d70dac8504c5f8cb2194432f866518bd2ec65d885389b7b02fc0b344698a9a129c2344b5197022d426bfc0d501c6008220ac4151afd2b963358ae49b771134906485b8ce2216a6d4c0a31fb5369e24c8f7e87eb11841fa44078c9a101a10dc49304351cb6306872c89f704d427d4da58a86402a222d00d088928e62bf8a388d0b02748f145818d0a16026d1c5fb23612d3e29e8b4e94e305fc5384937887224da494c5fd125128ce2fd8a329b4301c46dd4d9f835600ca6cec36122bd04e602a813882b30d740ac4d9b8bf645826ccc60715a1365e82790f899e31a5467849218ac624826cac60b21d50e8e1cc83a309d525d64ba909d1361364e0238fca9b230d741b182468d6b17bc7cc42f58d6a0bd26c7cf771e35101e32a86630cb6101a6c6c3d1090931562b685cb18a9362e89d8f509ad715048d64d5f8c0e27ca5cfc32506d22e7a5b9c60907b6) (ReplayFast.packedGroup 6 0x44e2e78113112e475c9244897822642f474a85cf020e2c8c924860323220f5457d850f08ae43c47ba820f06760f44284840b223e1b3421c822d0d9e420c3168aaf15762a2c2208ef88b97172c44b43d18ac62d3a089c5cf2492180c74a811310c600541e8808f1726404c2894b93a492180c08985cf10c6005491f81070a1a3a541e8801d22ae057436786cd217e28a48348a3513ca3ef455743d18c0612c42a383d10fe2363488190a514bd044e85e85cf2492180c5c98863003a115c57d8249020e37f426785491f2e0d940f78f7522ee198432a81130d9e1b343f19083154e28d454589e51282441455741138226159421485069bfb0b041c0815f06ad133e267856302c214ea6e1ce050b5237f46e18e74a49f15d4220899a9727180c2588bc107a234ac3f890ad0af62e4a926c2b30f3d492e2588605090e2e4c21d844d1f25492674a9240a48f0e0490052418d9e1b344d085cb1575281e3388a0680d3006420583d300d210ea8ebc603228b15148d583d5228a19848eb8318a47f07bc6ce4bff8cc60ad415b8bfe98f312e463c4b238c0a12c42848543079e2c8c0964c4d8582313250acabb064e285291ac0eb06c23a4417283d787ae0f148ad4a3f947e252264fd22f03da077c64f522f86c21ccc17580e722b5327e1b08f5d22b60b92547c4b7193d0bd625182f492f30d640e18979245d28b651685eb151d48be159835903863e641a7521f8d9e48ba471c6cf11c5266e156899aa43736748bb8663196546ee1af8607143e079c1528f57050608a411383391a51281e3398675140d3e6e03d8f9a9def0d8c3058ef69c3b181c70e50fba37609ea7e5c0cd21f53bde77b828301063d82753cf97215d173e7e58e950b9e3a9a0f2c4c503c93ee615682371f71483619c86f89b031834403492d83de24b26bdcd29045135a66ff8d691af6106c6c0520b8e0a481e09b84ea9adf35bc6b884191e3546fe19d8d29045d379e220823700f6379a827c327065221ca7e9c6cd15711cae39585389f370324000497983463e6a0f0d04f12f20c9c4c941079fa642f40f091bf020d0c5e10a8221062d46fe1ea8683180643c41c189cf236306a43604107820e47c428b41079fa6078485e86830d22180c8c6920723222bec8ac91b1020e0e0c4e750dda1ba08a26cac23d1b2907868f881e10a2507c636786cd1281078619b90bd1fa6482c90681f103c21a0c3018c03237e041c90ac3830629483685e92071fa5482e8f88510a40f0cdc34191770cc6186e1c1861aa3ef1b344c84cdb8abe14f466d51f39fba381a8f8ce1b2179478e1ed923e9443157c51051e18d4e218a5acc56b16b147760f7893ea3b707c40f08020a36715ec2be9116a207440c8785145802a0f848d991910cd2165c330865b0caa45128aed15d0065475e06c91eea39301b419b822ea37f32f418c8596a37b042c18850a59f2613f485251bb9c2609fa8d9c59f0b320f8418c51b18cd20c642ea8f46a35b008418c91a387963d1a8d0c5750a41466e7d380b49fa73f4c4d05141896218142a1812d079e42a4591ca5f1646123a429c6ff025a183c42944bd8c4212f27e9c5cb22823a9e3668ea69f633e9c7e94b659f62164a575c439028117462e886c715d52cf61eb806b08752cae25f850695d72bac2e78b6495db2cac59e45d18b9617443638aec8ac3131c2b0519793ee11528c9c43309d54626260853d01672ec40598538a2bf19ac34a84c10ccd457602d8444847f08fc13d51538d4e18ca88bc0ed222d170e2e191a10b8145463528632a28b364c2755141a17a0e0c38051138982444a89dc0b302cd3c5678a90a2a22f036c0104b57857a464a0adc15b16ad444e335869514aa20124d9c9b31571443e10481df04550cd60f6833493670cb44d95107816603c2876c60706c643b22e3c6050b8d2eee2a38bba8e571cac22b5105855a42c611b90b0a20315bc25d8980a1f30ae40d481a500160c6a1d3c6210bf60e9a43fc36910fd43ae44182390cb206941a850c18ade1dac3b687c1031e1e242c9825d08ca179284ec789213942e63bc8c70933708dc4cd47a5828e12ec3d250b385522eca858c4410976051c86085269e23357c33585451e2142ae46c8cfaa13b454c5a747a58f4a31c2840c6810abe1b02788c35d1e213eb68398ca0874f0e9c7d647bf828e1efa78ac14722a137be11b8a729bdb421c5d849d38abe274a5a0c1a516811dde28f87769bd337bc6f6846308c237a26f6cf1508ce37b26f7cdef1e42119478b4285850a3b8a83dd0b3032941ce0d19200a0df03ac47b49fd83a627f27ddc3631f7540f6115803f00dd409e0d091dc95c33e6411443558c422b8412186630caa0d540d286bca01b1884318500b8caa1af27bdc585222517e67bd85f8a0070acc19c919c9ffb068c29d90cb1feb069c2834fc99f922302362c62108a21b124f3c6050c4211448dd89e69fe3432c29d4fed8c4208e435e8657034614d27d1c68307061b0243fc23715911906320910e90d721ac368887e868f3e8c3b583469fd7198c15a8fdf848e368a7edc2a51dee330c0df824f0d2239dc3248fd18c423f3e7bf888297770d8c044912b032a10f45dd4f8f9f963e3c5434fcb8d9e1b345404fc78c4218147c284730c613ef6065832111fd3eee3068089050128e61068a38874f1a448dd83a72121)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47a1b9c759055244ca0f9c1f3243d0ca67d390c483e707cc5dc41f7a33603c20f9c6cf03e60dcc27981ef21e20eb40fb81130cea42fc3f18a2901920ca437284dc83ef3a540fb81ef231a1b345cb8093022606c43f18941151601ec6eb41f783ee46ea1b9c11303e60cec424825f83623aa20f9c6cf09e6180c4f181130cea212434788190eb207cc366906910ea21c20f9c6cf09e6180c4f181f309e6097c3018afb02ba093433a811310920cec3478f0710321d641b9918d0a1242bc516820f230e074447c906886e728bc11b893c84bf07ac1b9860b02e2097a279c9a109e6210c0f981130d9e42f433a8d090d1e190440c87b10d9a21c44738a8b1e662abc29f8b4689e7210c42988e912c2210c279885311d2184419383291e9918460ae8e950cea044c347864110321f643b487f3116633ac7c783ad0d9e24ec30284b1100610f476d8a73147e18444a1493b92762a4a474c5c71342342433a81130c8221de36786cd1515171e34885c690a7044c33a88490d1e20643ac84f3108621dc367885290ef044c33a868f10321d6436686cf10e72644365894089e71b3c42181130cea13cc827868f10321ec40f98877131223a443980c909ba3ccc558899315060ec43968a8c932713cc42181f310ee262474a82a50fe239d24c4c96102e2079c1528a1f0c0e1c1c141818b061e317c1744877822619d4827868f10321d64429c87310ea264a279c4f303e605c433a8113054a181c4268639103a34ec18e868e89e707cc0b886750226212419d868f10321f6464381d109e619d434788190fb244ac40e425f86760a94303901904bd210e42190be8e0f1a44383484d854a181c544877a9087210c3678d09109a3a540f9850910a6268408986750d1e20643b487d90d9a3e3c3f190af128225b43488a8b0a863cdc43b8359155e3ee451a48778d02336c0d0905a90a7044c33a868f10321f6442b83ad19d62682426c1f31d2a14248dd48438cea044c424868f10321d6442688430d9e2a6c49e86cb1315210e426884903e61b3c4d081130cea1a3c40c87590fb233ac1d6885323ee1b2c6448843018e22c2429c4bf0eb247bc0628c8920d1213685f86cf1092044c33a868f10321d643ec884d03a2321c47c8992909b07cc284817109e70a9430391bf0505097e152860722ad07ce42689eb109a28ec4c481f302263a54503884d09e61a3c40b87bb10321ec4429825f0d9e07bc74a8cd5159621dc7fd8cad07e223ac542836117fe3a3c1744a3b8d9e2aaa0f9ce95140e2134279885303e6097c367811309e61a3c40c87b1159621dc5558ac50ada32b425b88eb185e057451d44f3864e0ca443b41f39312079c74a8a07109a214c089868f0d9e205c3dd88190f62281c54f8cd5159621dc5558ac50ada32b425b88eb185e13cc51d854b061e07cc0628fc515652626426885313d6265442481130cea0aa434788190d9e2622426c6cf1099182e305921a958704640d081a70176006c029490b83de2f02426c6cd13ca342474a86cd109a2a9a43ac2a9227d213608990650d1e205c429884d217e20643d88f9f075a22dc43a8a28916f180c7ba48759586205c40c87b1195a12dc61788751e5a268243ac36106b22352426d0bf096e213445b9068909b21d4485884c9967180c6598d9c83ef387439c81f690a7420c36686cf10a62794684c3291451214e36686cf10a627920abc3f11e9e055c2d7485382263a544298a070d1e20643ac85170d9a1b3c1ea86030b9e3dd40e88d091321214e36686cf13ca044c74a8517140e1a3c40c87f30eb21f6436686cf134221c455d856f19d6214c1d68a8b1dfa1f8c0d88c8b20d247444a0807b0122375a77ec54510ae19144c8485790ae3bf28e8c8531ce946ce1079186a3471a446af515784f60a0c7ab91d88c8b20643ac88170c8a24125cbcb972366401239dc2b30e7543e61be90f8a21f0ccc8874ae98d2e2ba21d4c1bd0751071633081c499170c846454bad8a822eb2596c35b165936ee29f8dba9b4b00748ab46998af6468a140c4c31b49080634e869904020a0236cc0550db1473e34491d094631a5c5184b4b80522d2a47dc01711f50ea600b91ce838b0ea40e2522f8c0248e20fcc1f9245d262654f898910ed44ae1528607190e1dec0e8860f045e10e431b50979f76425c8954f199e323c742078f2491a701244694f2d8ade3cb28d3c6cd15793cb625b91a7226d35e67978d7908263cb28f0c457231145ce1278a1ea05f09dc02483ea898b199426284c316fa0b9a54bc54309d6369454b4df990ae369464f4a97952e0eb481782e6945b188c6fc8700927728b449d514b810a0132881c3612295434e3328da5152f0ad488b87dd22b52a5654b8a9494d30ce48ad8a689ea30eb45dd4a69a396006c55247db83de2ffc19c82e705c6034c8f0473b86720d645348102877f03343ed401380261cec1df4f118d2e3c422e7c3d521e1044e74a85cf02263d443038083247e4902576c60721a5232e4658aeca1bb19843318655018642960d481a70d8109f62b2827c8b9f044c7a883630b9e041c92482a50c0e0dcc0f59019a3fe3ef67ab827a81070d8c04188a29ceb0a94303835f1cea287a7a8c1131c3a492273acf5703ce4372702c1630a71363680c82289727005c0ee9172912f0d7c7a8415f86b6007400a815f2185) (ReplayFast.packedGroup 6 0x359a426ceeb082e3bba424c3fd0be9210e3019162905701241f448218b4e36121cbc0a3072d207620483aa8ffb007400c80f08fef3314643479b804e009400044159ad210523c3cd6f0f0d1b966c786e51e1e35c23c3cd731e4a105c78e47838cc60eaa3bdc0fd14391db61da895119dd1ce645280fd14311b9673d840f1ad91b5678f8ef50b523ca20facbbd03ea234c17541e3a00a0f6c2a186091daa381c0218d4b03c6022a33ac4c110060e6c29c43cb8c0e0f2a2e1c6710ce62aa21e5c2a5041a35ec14143738d06083431185c2868f2a2c1db8a98864702346cc406980d2487a0f2c0e503c907ce2a1866b1a9901a65dc86cf00d1040e7e29031018a3d42034c06903e617ac191406987960dcc0f9806902060c8c285866d0cea3f4c36a90af1c1e0d1a36ac6050da90d1e2b786cd0fc642fc4a08a35155e0ab411b83468dab42fc36690af0fc626844a08a350d2215bc15682370d5614fc55783478972051c1a3467580d2491c85e43cb8646040c2e390ae86e707cc0348103064605c41b981f50cea03840698a7d0796456c09b82e28ceb07d430682e90cea198c87e467583ea0ba4415866313050dce0f9806902060c8c1b9831d2006467450f82b5049d0dce28581710cea044c36690bf13421cb455784b90d1e20642b78d57226d0c8e03481f30226142c19186db0cea1a3c40c875906e50c8e0f980690daa142c372815d0ac20c8c33a81130d1e206436690bf20d22abc51a84b91c291b96081806902e21ce43728e1c8e731db403481030e7219d43bd86db0d9a1f8c85f906913422abc06682a9191215bc25c87fc8ef71db4089806902061ce40b886050db642bc3f190bf20d2268491980cd19120a94307877b0eb91db60f9850b00d11ce685792471fb5040e36781f3020617ac3b6806903e61b3483489770a161ce23b6c10303e624b40f980690a16040c33a81130d9a42bc83490bf12ee16fc3478abb121a205c2ba89051f861db23bec17123f91db625c8aae84d71a5469b410380d207cc36a826b134219d4089856f0d9a42bc4a08a8b0a1642fc3fb88210c821e0c3eb80c5063a12e43bc8103155e28d463f923284d71b540f981130d9a2684545856f0eda42fc41080c504d51db6072826a8dab044c36a86cd134241a44a0897717991b6e36689768dab01a40b8867502261b344d089770d1e213440e40698d9e01a2322c3391751076636d81d889eb0bcc27a42ef94f62a520abc56f243901a60f9815700d20bbc2f581130d9a26847c790bf0c2f271455342ef82ae07cc17785eba38e07bc331917685df185c18e81f302ae1be407280690cea044c7c786cd13422a9c51a856f1d2a284c1568abb12820fc411b85eb0f7a1f942d982f305de13d427b83430976152c3b6909d155d17ae07287d90bd625b425a8a971515185e034815703e6044c30b86750d1e20743c386cd215e3e3c55385bf157615d41f885b30b5e0ce42048bee8c3b0f6c5db41e587b62e5c14081e52071185e089867500d21a3c40c87d90c2e26847c788b3217d185e089867500d21a3c40c87d902ae07cc07286cd13423e3c2f58ceb12da12d41d69039151509ae19c8a1280d3055c13581f30c2e1f6c0f981130d9a26845538e9500da187450a850f217e12dc62a8783075a2a2c25880690116492a30ec06d0c39185e0ab81f30fb6055c33a81130d9a2684553856f0c8a42fc34784b71032205c6178f2d06b228d22f5c56f0cea30bc9068a3482af0c8c2f5826b022619d434788190eb2055c1b9d0bf0fc64754834415786e6044c33a868f103a1e1c3be88190eb2205c36690af20d23e3c6448aa70b7e031455d8575120a12ec5578157176d0dce08986750d1e206430b9069022619d436a85430d1e20643ec89a10ade33ac1d683728dab1a3c40c87d90d9a26847c7896d151517ae2f58323864641a22f5c26b03e6044c36a850f0cea1a3c40c860320d21d6433a82a9217e17ac8ea88e48e73044c33a868f10321d643f191d5217d1b5633a81130c8a1a3c40c86178c2e41a433a82a91fa61f642b78ceb1016135485f46178f623f5c30b423f803e0a9470b860706b608fa322c50f03e518468ed8d388bd71ec425b8f9f16b2202a135c6750c2217ac366831d03e6044c54c8aa712ee12dc06e836105ca0bac74a892d054e074455d8ab90aea09aa2f5c6110cea044c34788190ed2191436a86cd15322a9c25b873902ba250451a85eb185e2b042ba85bf15751ce655386750d1e20643d88a8115fe2a2c2a383631d4d1b5632286110d9a2a6455384b7022619d434788190f62205c7cf8bdf215e0eb406291491e8e2aec2b58905185e264451a815d03ea1ce43cd8663056a32f436a46458c221b3408986750d1e20643f987d915322a9c55c8641096e15bc6758c87151630bc1d681d1146a425c0ae461793162f7c4c646118a8a07cc06f81130c2e0c74366897706c23a4430882e50df2284c6fc8ca1075a2ae41538a351282050c675823715ba1f5a30bc1f30a1e185c08986cd154e2a0433a868f103a1e1c3be8545215e3a9c8a48361157626442ba864502af0eb40ab4803898242da30bc1130cea1a3c40c87f30eb21f640f9850f0d9a2a0455c856f19d6321c4b683ad03a22a2c30b909710e51b962a38ea68c7f0b2c31f868e8c233a441e681f88c170f348ad44f38232)) (q (ReplayFast.packedGroup 6 0xac439988f723ba1a9c1f28f9d086611ea1f2c10f03de21241998b9b0092036c43940b1821e22dc4248683021e07bc1998b9b23ba1a74158866d009209dc05880e50fb60f92058c8490562043c8ee869d0d0607bc1998b9b00921ccc27080f101624852270c66d0092036c27083190ccd23de53d810e9093043c0f787a5a0be01a23aac3cd222d1be613b90248c831adc22a85f2821f3a5408744458d0e08347c8410f8c821be4158884912f2043a0b3c1df1561043e42486f9020e19040b387a5021e142c8e28b230a861a2430282b10cda111407680db233e022c3aa83c9091a10d46874755a21e0082222c281127d043e37c87a502ce0ac4320810f19ba23dc1b080d70e662a9428c860509620f0c1fd911e821f1e940b388490df2041c320810f0a321a2430282b10cda12c44dd87550cda11124ddc4b1002e0f4c035843b086a21ea3aac7b3056219b4045848f078624fc5d28bff0ea924fe3368fcd17361a747d88b7c866b181425887b2821f1e9442486f90c820cd43db82090116043c5cd893f01a61a741d247a582ce1be432087a5238a2c8c28b87a502ce42bc07288490df219045cd81df1f9a1a742a1833505621a0c54b47a58a26212437c81070f4a185e36686cf217e420c50b86171f1d1e963d290ae928301b492547a58df2041c0368435221e059c2588849056219b434190db16a60eb41e185890cce12d436686cf217e420c50b89bb1575059e85e86f91c361be43368641056221246a082090d06092c3488ad5238a041c3d281ed179a3d6c3338fa702ce1f5636786cd0fc6420c51a894118a22aba3d2c6410df20ac456a8849173647145d486cd0fc61b3c8418a17151628d455389410f4a2aba222c69b0d5207dc7e6410f83be19b43ea87b7021e084410a819d088a05047d883a495ab2b5485e487b87f621ea56ac6f91c36263e36686cf217e285c553834718aa2aea1d2c689056219b419a87d5021e06ac4c78ad500420e94283476da10642fc3b68a1682571a0c158812b24291336591851688a713342294849909242f267bc62d045d33c60d181ab0a69212625e86f980d22b7403490af19aa1be485780690bf6188432081c31fd60b9c17186a919e203b406d884907fa3d8c2f98b3b232e1bfc8c34cf180d2188413e851299b70e9c32a8fde8df342bc034864119de336c37c80e51fd633541734cefa15e2bcc0344cdba15e01a43208c8900d22b74650d0af0cda328266ac621184a32b66d186551f9d32863108ca1195a33161d38655184a368a656c6ff0a2132863108b851852158c8058da29913070c2fd862118fe005c00d82b510920b9c7b18135045531fe0e185fb0c4231fc17380e101a6091c4244c7f8cc63f7a5ffcdbb0b1233c25eec20921112f5634983fd00422c2c8b0439fa3da13ac1cf8588952f13146a591ed1f4e2a5a5e6c53d0982457c2ea908f016517568af8bb71f4e17525e0c6a707922c2c5dec08b10a52ea6341915f23123504104908e8b6315b42d846258c4a19fc67b81ab0d7d19061998069215e18843208add04fa2d1e5a390af0c420ce43368b810dfe145a5c0c5fb0c420e9c5acc65516a3368c8cb85f2968f42bc5a2c53d1677158c7f64b07a0f601145394af790ae03ac1b083c507ae2df417449d38a7a14244e94641866601a4857831d0cda2b748a48af70c822bfe3408df7074d2bde1998069215e2b7450b8e8900d2279c8a4831d0d9e2bcc50382ef0d9a49044f28abb0d1e0ab42b68fd495e7188413e4ae5843a2e1256ed0af06b20e0487546418d9e281c50b90bf0d9a49043208a8a943707b40ef82b317aa42bc336885721260f147bd851693a3088c31c486d943627444364acb8c3e15fc8674ac59eae0d3a0e6c34f039a2ac255ccd7d1fb210747814ab38c0a12c41e791c2956309241a74aab95de2b5c2208ade869f48ec1a74aa9870a221c4c14a9f91522c745a18a6f13de243a549d0871c19260e5498d7892630b9c33182b5056e24c40108067130528fe5e98405003e28fa54dc1ef22ee198c1734a9985ce0ad44234a978cda17541734a9589621fc45b1904d215a022c00b884695272a4c6ba84191e552a4e20f84111aed2a3657d91b2951310dc4234a8582c214d2305c3e10c152a0e0d081a920912a0677d82e694fb13142754a7b83de417a4eec9f90d9e277243dc58910f529b65368a4e94e7023c83d4387870e353c74f84131d39278e6a889e31d4129b654889f9129e3fa45834a518ada16bc5ee85908f0719943c149f783de0982498c9f71261286e5368ac106d2286a51fc5851b3528ee2f7824c88a7114c1d5416f828e05ba1d8ca3b163a0ec41da8b0294770ecc1da8af2945b13f47f8453b817214ea50ac2a50c0e437a4f5c99311e9278e2098ea29327293c4fc8af715f22a424c4c01d0a7a114c5d84983848e3b34423c20f0455210645688411136228443388a911161e94423496d88b20eaa4a8d0b5168911ae76d846b0bbd24c62278930928710dc116493b970229445a8854d167524b68658ecd17a5221644286cd111523a627e90cb169d105e75f84171d7123966d98e3d04aa3922469c6930afe2b9243ac48517a61052439c31922ed21364268d608f7f211c4ad892b1272257c4ab87bf1171214e2a1848c8b4b16942d385a91e3d169677585a51de920864108d630b4a) (ReplayFast.packedGroup 6 0x49606b82b306b202f485783390cda04940ad879f039a426416bcba51561056e06b82b3017a42bc3368f7b12f1049606b82b306b20c3c0ef8ab101ae0c3c57290ae81af02f409285610cda0ccc85780bd0d020b7c16b815b01ae1a4481780b115fe092c22c832906832b1c4f68acd15222a8451e8ab5076e15b433d82ad22d50ca619486d121c90ca6871891f217e420c50b86d1152e11044cf856f16b628645358f090682227a16fc125017a158409290af017a1a0416f907320e20752170c4cb06510b7e19990af0cda02f457f80d7024a02c40ad836105d20a9c16f8ac713da2b345488aa1156a0edc33d856d22d50b7e48f90bf2106285c3688a97097215bc5ad889f143107560c680e7833e3f0206bc125215e02f40f781d501ae039c43941d586c21ffc17486630b321a947d6415b824a0d840758545160e215a092c333215e02f43408691067202c43368091024a056c57f88490ec615240ea82e105be2e940fb86ab041e00ec114862b04f907561c581d50fb51d8e340855f098e1b0428381a3145907560ea838b937621e20ead0bf0da20754484415ba15e02f4336884902b60b5c28484bf218a1a0460b85651655056e19c90af024a02f433689d3170202c428489d3142e1a045a080911f1e056c56685cd11ed056e4e984590d022d040d8815a87131b44177c5cd16b5056e871891f21061b44220890907163a02092c339017a42bc0f7905f22ee43c4330857b024a056c16f80491f2e441c2a485650a75056e05e8339024a42bc34081ef22ee2d0430190dd10c61462092c1ef22ee198c87884e703de0ba40f787ff07c242bc34086a70b322d0486e8318817b42bc05e815b05ae1e7c05e815b05c20d84857812503170a940c54125817a056c07580c506660ce405881250a820bbc35687190d3a27b45668aad154228f41c482ad0cf615b454747198ef6217a34ed0e114ae0edc26e87af0da21d8c34e42ef86c23a9a092c0bd02b603ac19c80b1018a0ccc857831d0cda0bbc5c0812485df02f40ad82d705c232ca092c2ef02f626a426c87b50f5e1ee43c487670e3229b409289d9143a24ac5088c71144d049609288a90ef7219c15687be824b04943bd80fd16722c9c4ab8c7114b105ee5008b11161a2c7c58e8a530ff205ec156880e85df251c4f68acd152228f41778ab5159e19ec92747f994022c844aa8fe914a50e265568bdf1541056e05e83610672056c0f3899285ab0a9450f8b8518bd056e05e83890a820ce41b0902714f60b540ad87f8871302f419c8a7b0712057450d8512871329ec05881ef043a0744857866d0d5a0e245c0896b92d62a5e87183b7217d25ae48f90bf12d6420a1c4c0b106661ab405e90af0cda215c1c483ad23be10cc5c086370c1e2a2c3eb87670ef229b448f9083088211aa545c593183e15b45b64a7b817a0d8419c899385d20adc3fcc3890a251efe42f888b1156226c44784cf8cf615b425b8ca687130ce457b8516817b02f4094c3331ce902f619c8513017a02c42678091067248b40588333067204a41d282e107110e960d8894711da27b43df8a90871306c458490e302520e9441e807b0ff20e224bcc4551f091fe66e0858d1bad0e9648789630ef60e923dfcaad00f61fe226dc9a9076e136c3d78763197625e21ebc4e909c227ac0d88b0900f636e448f86d1028e29aa1c4c07b09ce373205ed0af017a0d64159830f03be2b94558416786b20acc0b3830e817b0ce405e851283ab032400084e100f6264a05ec0b1067248b405884cf0666024419c8b4703620f5c0d08ac30352069c08c80bd2092368400d84e9041e43845848c4316f2075410e83891b8d075600a801b209202c435681b11bf6331c3548d4b23be10dc8c987bf1ef201ec0ea8dd71ba61c4c6ea43d781620ccc19c84cf0d5a2d1c04890af0d2219b41eb81df03da088410e82d51eb629ec29e8bcd0a2e464c84386370d6e2d3a53dc1b109d2438453d8b0887af2d1c85783d70a7a421c1e843d7867206c45a38333016213a48708b0915161aa41748dbd1bf60f5c54b87be87af0f5c28b4a8b81620ccc5a384e91612438419c81b1215e2a2c275865716821efc6fd8a9780f6375c2c68dcc951702c41998b4709d22c2487083390362145c21b8a7b8f7e01ec0008d3d023a36aa274c94711da27b45488aad147a2ad48828ace899f42bc19c81ef20be45dc878857b14f60b7c0248f9709d203c422b84cf0a9129ee0f79177215e0ce432a90a514f645dc30186550cc619845a080c310c6145253dd1770caa198c330918d1682030c18c49bb928e23b45488f9b15411dee3bd8b3292f323444808b9f11bd256e1878c4d16f924fe9098acc91ef251c4768a91156a28f40a3807b1b7d062e383860703160a0a424c68121491f6e36888a48f6f204c13b85888f3323b443c8a3d156a27bc55046358c4218d48db85f28d3b29ac50c8b9f166117de0d181a50d8513864a38939125622e457c895a87cb17d47b485f6874b01ec6d540b181621e6485780690e0e188415291508603158c180410fa45e010445d40d39efe1afa058ce95021e07bc0588b97121621248ee869d06662e6c1f2851101a61edc10483a487cb043c05881ef172e242c28c40b1821e22dc08781ef10920ccc5cd91dd0d4e02c407287db00923d82058c10f03de21241998b9b0162))) (q (q (ReplayFast.packedGroup 6 0x4a430280bd03ab14fc70786aa817b02c419c80bd0255070e7e8824a82571e643ed891f217e1b4448489ef14d504a605e83390a2502f6348806b0cda02f42848681097e3cdc1698667182e0732075c58f21061b443eb8a6b12be39cc50c40dd8b0e2f5205ec06b16460ce428b406ba15e01ac92690af017a04ac03580dd19ba41bc70d851281bb07d40f680b103de03ac0e180dd00d6158404784590d02426c348866d068241cc0ea82dd205e0ca2075c1f503da01ac1b080eb056d03760fa81ef03a202c40e181f701ba143c19240dd83ea07bc0e880b1038604a40fa81ef00d607440fb80dd03da0d8415bc54514e507de05881c300d602f43568517246a0c8a0fac1c300d60d8405e80b105d60b8c88180c5056a07dc64f81f505be0fec54487830ac211620fbc0b1017a01ac881836105c60a9c17580c5112a07d435687190d3a27b45668a91155a133c55041f580d602f41b08842838742bc0358361017a19b42fd826b02563fac662873282570b548ce406b817a01ac159919d0386077c1ac8ab115ba01aa094c0c9061e285a06bc3f114a103261d88ad880d742bc05e806b233a0ad48b98af3019101ae06486810cda2bfc035855f098e3ff4360406b8192386c035812b019202c43368aff01ae1a0434880bd02523e3c286817b8cda05ea035c0c91c3604ac2a480c9016219b457f80d708b202f40948f8f00d6077c10781ed0d021a4433681f50cc60b648ad86ab2212250c31585650d7907d60ef86810d2219b4170887b16fa13240e6c5651fea4802035c2e71532198c15a82b700d6008454491088253285c1d8812903ea17345b68b1f16922c148868b5a82f707dc5d281ed0076211a095c0c902f602c433680c915fe035c50b812b01ca06c422c84e721c6247c84183b308823aba0bdc5091f1d04ae06484bf0cda2bfc06b8681017a04ac1588b9b1f9a077c354839e82570324058866d15fe035c2848f8f142e05ec0e8850b025505ee172894711da2b345488abf0b9a11ba095c0c9017a142425f82e705d60ad4354820f207a13aa094d0e3123e420c5668abf094e110466740d78d021a4405e866d03de2a6c45b860322ee012457d866324021d544e583831511032609480c901ae038405e81cd0192035c05e812b0192035c06280e101ca04a4058817b00da0ba450b838907160324036812901ae039407080bd0456211c00f83a914d21aa42058457087602cc2b18cf7075d0e2605880e500da0ba450b80bd09d20e241c5c1d106450e2611588470496007c1d4845b06510ba605e81ef22fa211a0bdc0b102f60b7e7c78a170eda173449f417b83de180c7b04129817a04a48ce86591fa1056e53a891316922c5451141298192035c07280bd0251035e05e80d71736032415886830706042c4e740d78192035c0ad80bd02f60b7c05882e900da2a640e88325942e0c8e54b830f95161f7c85f87971f3e4882174c0bd0192035c0ad817b0a220b7e28784c10a7a2a4c5db417b83de191417586650cc60adc35386a90b3a43645d8415b81ae02f450980c901622a6c0ad82df02f601b454c81d112d505ee16f84e902f63e3c461838903e90b7e5818b6714de243c50e8b4312c64414599415b8162035c05e8a1309d22a6c064850f02b63e3c16f81d105cb41dc0fa8a8b0b9a1f5c53a8b6d16922c1485c896485bf02c405e8a1309d20b9c17582a70d5229f41d681f50b9a29d45b68913166e2d2458290b112c907d6871891f21061b44220891912be01ec484418b88a6008206bc0d7017a05be5098feb19420b9a094cca11911035e05e8a130192035c2878129098226245db881323be2df463f4129817a032428780d714263fac094415b960629bc4878a1d1686258c03d816e8253284c348866d05ce0b940ef81ed0d4e1aa409482470bf219842c283e709d504a632b865509d6477c8b7916681af27dc30586448193056c336869101ae032409482b10d06144c8f08b0b2311056e06480d702521a0c1588691017a19b45cd81df03de2f3428941298a2604a406481b10162374405e853d0e0e024491683a5107a2c24870807b1b9236ac19286d10e722822094c0c901ae144c05e853d176e062c33a851703be07b41e281610041032606480bd024b0ac41c1868323620c52064c0d70192056c06280b1024a1ab41a0869d0e31049689d80c5017a02c4092812882b7032406b80ed017a02c40ad81cd83ce0d7c8ce82b50645056e89d80c5025348241eb40c981ae056c05e8a13016213a454d8841025205ec0648b0882b7035c05e8a13036202c4274883d02b6210458490e100f6062c463909b1b9237141928a27046e27620c5c2e705d60ad43548a811512145a0adc0bd153504a654f884109d213844f584db02f504961af81f481af035c05e812505ba0b6c50a8feb01ad049606b80bd14263faa06bc513168a02f48ce866d01ae04945d28cda824b02f48ce866d198a035c06d80ed07fa02f48ce82e30d4e18845a840d7817a0b9c8ce866d1989030e17286a705ce07b40ef919d0cda13140618bd4817b42bc05e82b30f3e035a05ec0bd215e0b5406b90af017a079c1af818b05d1035e09480bda15e02f43408691067219b406b8359056604942af84c71842056c5b481a10a0e23a486589db0a3228844ad84290d4a2e947ba887a82b702f40928df7215d) (ReplayFast.packedGroup 6 0x151c0428b5e800b001403586da8387070c6d1400580d60012263cde30b5a37ca211c2312421001603484c7217a0d542118069217a1b143108af3215641ac3668a07084601a42ff90ff0d9e28d44f288e7155e2aec55381470ada12ec38f8cfd0f46152c293843d0009131e0f88069217a1894262d0690d9e1b340e989e521662aea254cf8f08df188437f442588a216dc59686611eed108e03586cf0db641ac14a81d10d9a42f44f282a917660f168a48aba868f0fbc5284295852a054c4d042e182e20d9214ac87700d61b3c1a3811b05c20c741ec81070d1a41a43f191f1052a32bc1528091078a07c214ac6cd154e0f6485787e3020e0bb47c7837307662aec745856d07e21f5c3ef874b0f1a216c2d78425084607f414a8057095208944ac82a5012210240f8807b1bb5114e70d90ae87f712ec557434780d61b3c17086cd05bf0b7c4c842e190ee01ac1ec82e1217a1a0c86b90f907b20c3e1bf868311050b8636782e107b242f4835830f020e1b345dc8a35055644c40f8860722920a9455d8671068e2c4c675434787b21b3451a87e30ade0eb41d98f8f0c66472430782e70a122abc3938aa685c31b3c835830f07b2041c17090830d9a1f8c1a390bf07f633aa170c8d505c228ba1fdcc9323310c3e367830f07cf0f5c85e430f87b20d9418790bd0d060c8e33585fb23fa0e9a187c3d9020e1b1c191830f145e262c49e82ab03a62ecc8a48a9c861f0f6408383b70d9a0c3c1f38991020e03347f281f087cf22f44fe88b0861f25fc497830f11a90c8e4cc894915460c8c1db8fe487b301ac36d8069079a1b3c36690af13ca45241548abb1766074c0f883d7854a2e121e6c06b20d50c9e4f0898d064e25ca1e2c1d300f6377a1d8c53d0ce90ebe29e8802874b142c2e9439f8cd642621c5c6931ccd0e2603591fe86eb14248a0433180d6201217ac29705e90cbe0e990c0865b0aec63442d5883e2d2a087c243245e0b540878019176e0cb4331884e865b11542db430f819a3f92172c415027e3c6216fc32f10e10ade196833110a1054e8bb866302a60c743d2806b217a41a419780c31451054e18785cf217a0c3c172806b056e45dc30190bf20d2218c16f80c502a643721b0c3cd07c245646d2831922bd0c3e85e91770cc61e94187833701850c3e70d851685cb0c3c3d2806b056e180c1b0905f217a1a0c1728b411c3a2f843ea42e58a7a0b921b0c7a520be0d6485742e58c0638741b282e486bf38741b243598d060d0687c90d6867314f41994335976e35fc28b433382ca19d2194c4b723510c9625d91a8864723bc4cc430f8646144c191806b0f4a0c3c70d918e864742f43d291770cc60c3c18e80c2861f0adc03582eba0d21f8c17090be85d319cc33885c3065a26b2173c2db176d0b96334917f0b310b8e32b8b4082b30f641e3815885c3033416fcce316321a3a16ec62123690b6e3a791e085b30dd446e42d78d520a0a16ad22f008a22ea169c13120510ade82f8112856b1a4c7b542b3882a10ec7c7426f8972247a0fbcb3316862d9c8fa8b0283eb09dc0b741ef89a2207a0f6c3191a65079e29f81d483cb293c2208a6483c746c418d41df9142110444541d58d2220b20bdca91159e110455a416f838227ea0adc67d02b5059e021826e82b71fb464d412b8a4628f2094c6cf13c904960928a090cf2288a092c67b0cfa2cda076c61d03c5039631085fb124e17cc32a81c281c324a408940dd962e0edc57e40db841a045c47040b1808a2b42035ce95016242bc92380b10d2e0d640358f3701b6400c28940db80d602c41ac866d0d2e3cdc45f82b301b6059c55882d7003e1cea06dc0b106b219b4857869700d618147e386aa817b131c86240b1a15e01ac2e390af00d602f430280b103ce0d7c8ce8a1f054a1cb433182b5049e18d414140b1817a049405840c38d06186a058c06b0c0a02c433680e10186037457980db0bd6039206dc0bd01c219b4035860501ba036c57980c30d021a44094817a81bb1a440ea40db817a2a6c06180e10d0202c45a080db01ba03962868a17217e3e3c49f85cd123e27a484140dd8d02070c035866d12623fac7bd8da316fa19848bd40db818602c409540c381c21a0403586050d2219b42a18f3713a612fc06180db01da0b6c5e090c501ba139c8f940c381c21a045a0806b0a1602f409484bf0a86030c86982e703be0e7a061c6810c423fac06184ff0d79038605e806b01ca03844f3853f02de03140ad890b0dfe2a5419a90bf0c1e0eb421e8a1709ba420c3da87891db505be03580e11b7614fc0f780bd02b601b454c8b7d01d7158c0b08fe281c307bc03580eb01c2056c37f84b11fba18844a08775078629a20adc0e50a2103ae07281ef017a01ac0b785110fe212c40368a9903be07b485689410eea0f0c8e540e583de01ac30280bd0d2219b42a181e501ca0a0453e80eb13ce434c17381df16fa17540ad847107a1056e31886b702c24122075c06b017a150c0f780e514fa0eb459181e51f1e07d40fb84a5016201ac86982e703a2285c54587d70fbe1d9c3c690830ade03ac5668aad0b9a3d3a075c15b0b9a03aa0fbc1ef00d602f407281f50c0a1a4479b90d305ce1dd4856863883eb01ac66a893083df144c266806a825301ac30281ef12160f7c54640bd80d60ccc05e90a9237502f6348806b0cda)) (q (ReplayFast.packedGroup 6 0x7ec8e6895285b70aac09142c78ece183c831882885032edc58b4209828e26c20e7c1472141072e3a7828081af0aec18940878d260aec10481c10396073a042c1d30b9a035a033c067063a0b1a033d0af1c36019a041caf3215d019e041806b00ce058404280871d2a09042b680d504ea19e425b90690da246a443c87af1a5d021618e8085058f42bc34182ee810b114c0424161909628f2042c08300d6019c74a82410ada035418e8275215e19e43488683098a145c25e81610a862acc1e78f3706ea02140c48d4a82c301ac83486d1147a0aac0b0891f02f644e20b0c06b09c20b9c16d83b102c2170a13bc3b31b1618f213ac9af11360cac556424191562b3419589c081ab2afc452832b136d021e4478aa1065626aa033c2410a1a090418e806d215e019c15290a9195e0fec1168b8503d213a2033c31d00ce090485782e90d0601b406a808709621bfc26880c310b23d8c03e843b07860f4c8ac408780d6020c54b9069127e438c2b680871662257c25b867903a6164c3eb87df0fc21b7c3cb8761058e43a2043c6d1128e2ab40e980868483114c033851081bf0ae455b40d580ce42fa059ca3d06e62b3a043cb6521a1019e287808701aa038c059866b01060c7406f80670c1a150c2858241054a42bc34886831f1e13441048021026a139c0998dbb04ee09d44298409087a2c2c1c182a721aa260c2a58387155a2ad45678acd0cf2440213bc2a5063a08ba120c50b188a090426184da80cf142c18e80b300ce021c06f8083061642bc7c7868304ee0c2c2d78f8f0d061a4403582a501aa0314335853d09822ec48f0813516160a9c8719069076608bc0e88f8315150c2e06a80e30cd6090426190af0d06220c15a830b09a10c8e0e59236848303540718d7f1c2e456412040df8a16148a043c50f01660c7485780df0502021c1ee40df863a02cc191850b00ce42bc2d782a501063e3c3418b8501be2edc13b40df8b163e3c1d691df0b860f9c06f86d108d1170e29e84c11bd90dce15c837f156d0c8e15286070d0e08345ab82271c2e0a0488d431383ba0902059c067063a02cc85786830a8619ac03581d506ca0bbe1bf8883062502ce0338083215e143c2858f8f05de1a0c33580b30b6e09de1b983e71f1d02ce03582770d0614f44908f8f21c60ecc83484c10a7a0314348866b06ca0c8c05991e121062c2c153907f10c109de7c7806b05de142c1b9866b0b163e3c13b85b70d060f9e871891f07ce420a2dbc6831c220e9a1f3c3b319d63e1c3eb87df0c1e1f0c3ca86bd224a152c25391f5166109de34186910cd62edc40985b705720dfc13b83e722bd16de5db91df098214f41b283231bd9019e03384f7a34642ba234caad150e2a4456784691569019e041806709ee42ba1b9c5cd06e513de2878f8f0b9a0bbc1b9cacd0da2037a177c50b06e5037e1778ae680cf0c74857858b01be13dc348868300ce16dc33280c28b6f19ac3ee833080cf037c140806707bb4564061406781be019c1ee914a89ef020c4308083215e13dc341850b0cd601ac78883a7123e438c834908303a6110464387f70fae183c3e187790d7a31c42a591f514b113de85784e189820c021f3c8830b110b7e02381fa810701ac04182de868f1a0c1894083a3e2020a174c20d09a1020e03590690d9a1b3c34684e105d2046c0418107217e42bc0f88aa703a645241f38abb1f1e315437f84b1075a183c1a38b5289c3143c7c7811b0a460f9e36686cf0d1a020c0839069215e07c455d8aa703a61a0c2b683f117c629443eb860f0ece1eec3a58d1b0d7a16cc1b3837f0a9628d427b8faf21421fbc1a142e985d2162c8579149131d0ba6035850f0106162c18e84e107ce0ba42db90bd0d063e3c36786cd10ee41a48898abb154e18f45978aaf0ada1f5c1928a348b6f0f9c04182950a8a19ac36786cd10ee41a40f88f8f10d23c4455d8aa7157a28d40e983b304960fc411b8ecb1ee23b22291c373215d1386041831d1d2a138485e83650d062162270c2e906ba1b3c366887720d242bc7c78a3515762a9c1558725096a12ec1808aae89172474245408380d6020a265c4cb1a690fee10481dd044d020e16f8083063a0834152822703d2473c04182a5041a0c74116806d07cf0dcc85e408783d2021a041d1f101050f262ce802081070c741fd8083215e1a0c291408387f6020c15283c9020e0c741f384e100da32bc11681dd215e13a6303868310b218e4319810b0706030c127918b21aa1d148ac807d0866158c4b643fb87920fec85790a909d10fee1f382a50c0e0f24083831d052a42f427081e90c720e0c08580c321aa0af40cf80f715d50f2685782a50c0e143c083831d1f1e2e1420486390c66183c2d783fb09a2042c1c180c30e8a462c86a82bd033e0f24043822f22b224dc14043c983a2085470b83c90756260c21e83870fee469a2d7c35b165d0fee17486cf07f641a2043c067010d167615e80c28a4721647ed44e9820e1a0c7e884e18b16185a043c08701c60f7402644db8792113c40e44d1870646f21fdc6cd10ee2aec5538a35076615b431e834505561f5c8fe83fb0dbd0b7e36682b7856e0b7a262c2bb17b904461c1811106290e7600284c5011201a4152839d1fb642ba262d0af00d6452426241c38cae19840e144c5898a07c2267c65122e9133623790ae8993) (q (ReplayFast.packedGroup 6 0x3ba41c7803902ee3a1c0398d29081a124c0568013006a3bcc0c2818702d244bc0ce8ef11dce13bc10d878b0f1e403c39786d71f1630140a688d7208a0ef42b982af102214740dd82f90c8d00f6004811b007a10c4694403d80123a5c05b8e0b203a09446b0803d1dd200ac052804f033e3bc47798495033206747438ee700e6080c7728289206d080e132813999521c4a05bce9700e301c46b0403d80123a5c01e80b59c1601c608e8080807b0e6408d817f203a10a4273882b112e03ca004ce970236323464780091dd2076c717819d06ea358408e8e0b0092139c01e83990852292c4158f8d080a13e42bb8a37016a114a01ecde11d2e0664743819f1de23bac1ba84a5109a076c71784ef05ea3bb40048ee91ac2047470584e700920674773803d050a01440508071023632346478ef3054202dc0c0818313e902de7738e8701e603c45d287fd20ba02dc05c82030bb604e477143759d2e00243588ee885eb118c3bb42a19dea169417a41db83363a5a01ec0091dd23a5c358822c807702847fb807e80130024008c41b1de500266f080091ac2119c0508e97050a1b8415040099bc2002401e803b1d82382c779858d08ce00c40ed87310f0a411400883c083b73a5c37b882503b305ac065c1991d0d02060cd8e2e80133a5c779811b00de00241428de1043e3b0423380810f0a41141c785c68103119c05087ab0955004600880cb03b500260358de108ce00c41d680a1094a3b9411381d91d0e002425587a920c2020412882551dc60fb41ba4009894a3a5c08d84970926124424a8ef51dd63bb477883a108d200243e885e9091d076623380a11d2e046c0ec84ab050b125411dc19f1de10766233803101421eac3d4878520c22094040816902d6094412a8e0b1dc603cc1ba84d30b160f02009cef308be023c128823b043e30ac0098ec11dc60edc1dc81b703b108ee7728227047609a41424013843e30ac7608ee3006e16340db80128bc710dc01f9187043e3b5a2eac1a11d0d171e2188eea8b87125c25545bd9496298c66545af883e3bca2cec4ff1c5d0e561ca9094832b065411885bc8aaf158c5424523896a14e44884521823a0b62274c069159e289c1b48a7889bb196c90244db827a06c2268c6551fa1132e2a28ea6899300344b844c591a2033450044c3892a126c7a441e1801a0782193c00d064e26bc504831f155911a6297845488a7139c8aa441787da10cc8784111897604421fdc06b20d10ece1d98fb71d6e10846aa43e79ca238cc5c743e592520dd21efc4bb0aae26021e9c3d314fd0f76063919487a71b4456d43c9846e223485143c38f36017a1d9c4171ab50ebe83a8356874b30a431940bf8cce070405f912286bb10cc2594279921a08e449485631a4109d67a3857b0af2115a058c04b0161096e49b89d08497057412540d1837e0d740688605096213241ba8d2b0af209220acc27911962cd2068c0d106ea011c0218c25075e0e92068c35d074a24a4219835d074a24a40df80d102b230a413a863681a30e941ae8603201a06fc4948cbd078e0eb48a281d104622f9412386390532059c0ce818d01a203147ae837d11b6178c26e8fe70f6a21740c786c90da2096c4a443b18c4242ba1c5c00d18d90d7661283a50bf60d741c583b1215e3a9c2bc8f850a8a2f121d8c3a5071601ac0df837505be42341d7c019175a11547c290ae87170d740df8547071605545808374874b057484d438b9b223a9a1c3c4b307d909061208411083e35521bac1bf00d607ea1b9c62106e632b42b18fed047215041c08c2505290dce7c285fb00d6188422a83e5003e0064464824703f60e0414a835d21d50d8611b91790e8e30da1a3ca190d8a28aa199cfbd07110c4e0e983128657074c48a431380d625ea185c06b06750bbe0218c351c26120c13542dd881e30b211dc0a7206e08ec128845f23f10ade385900709de127c6a2901e84f3232c4a842419d5a10646a9423d9c12356408e8e20809b01346a54015803600540fd418b9dd6127c7784161887a1fda006c06b0019054e70b827880cf07ac0a9400d8656019c902857d22e2181c152823d03d60a0c022857b0042417c18e82271b2a405c006918b06fe42ba088c54d0a41021e15e84ca80cf0c7403390af0d060cac3018c030222218a033cf8f215e386c0438161081a019c4d982b7215e0c74288860315f646348c883c882c31b3404340e38c062bec1ef91ac81ab0c4c2be91e2810f42bc70d808700ce2d54857868312be180c2068afb01aa062c124816101c614420b0c06716aa45245ad840d0c062bec59883f10a222cfc5ae91490c060bbc8c8831306b22bf422d8a6b08823c2a071c60315f614f48c6919101c647f419a802106660d841b2408782c242bc70d80870481062e341888305ba0dfc12340879c3614f4341840d0656180c8c68f9701c6021c8c88afb075e0cd401083611ca9021e29e84c10cd21a0c2fe85791472021c8af89a708120af415c915903160e6c1c54275849617b451d916481c7130430483db0a2e43dc5db83a5066a038c1854161a0d2247c857832b02c2386c120c40d0a21058618e860315f6452433486830d2246348c88f5b00424564333856b0af2386c2ce831d048209d41a3836b05560582195c067142d0c4e34c8d7f1cb90c2e2268bbc85df101c7af859685d3) (ReplayFast.packedGroup 6 0x12cc8008518814301c403c80071dd200246b0809d0142003c7c586ed020102866b084ed000e3ba40188e0b00123bac65b83c30dce401c38588cd031645b42ce4071800e00c470581991d0e05ac016807f00e210343598cb680e300c40038e0b03323a1c0b5802d00fe35847748035001201c43e9845f04a2052a03fc13b0872145a024d01f09de00fe38a87931199001e0188009007e378400380f91dd6012477780a11d2e1ac46b0884d07861b9c0cd8e2f056e08ea024c433035900fe0228479011a34942a0847918720114046839b08ae0d8c6469142807700c470580ab015a1754717402d9dde00c4705802d009202a401f8eeb007602dc774403b892600ea01fc0a10062382c01680090862140c717800f01561c348308709104a01fc0678ee908be134c01f88148153012477780a10062382c016807901523bac21886b31dda118c248807f0de61bec3bf873d095a02dc21886b31dda3bbc0048ee9090e111c28d81091de2153474b813b1101042646c870281533bbc0188e0b005a124c0548ee90077119c207803a815302dc024ceef0062382c01680091ac224d477480490d0a01c4373845f08c63bb400380f91dd602a477881a51a423a1c28d81828153002415b80a881f310a435940499dde35842108ef2801f00c4705800909da140c8b68e2e800f0e6c2768009000e1034214843708663bac6b08eef014a1a1424980490dce1eac80383f3001e0424054c1db1c5d001e27680311c16002400380a90a0638bc8b68f8b0dda1a1407c4007800e06b47774007800e03e605b8d60800f028407c8eeb0062382c01684ed0012001c02f87210dd241840bf8e8702d6347c03f851b08be34820bfc4ed07363bac07c80a1001200c4705802d00be1bc439e84930dce401c1f9800f02fe042600480071f16124c8f4901f1d0e3bc43a0846881f3129442680b78d623a5a054c40d241e103435984ed17a60e6c0188e0b001202d474380f90152117c238847708f200fc7778de100de00b40b580a10a1601fc1f486f70c2240b408480b68377140c71740b583323a5a054cd610376103435984ed0062382c01380091d0e03e422f847108f23bbc05a8de1014238bc0b580a900fd03e65e9839b0d6630c42bf8f95209203e41f186a5178906ee206920e830700c4705816b015a1b9c04d814c829700c47058e8702d63584013804f015a01cc0048ee9126a3bbc3918eeb196e0e3c3e986850dce026c36981b302960cf411a82471dc505fe0d08e2e81e7147c68f40f187da087c8bb40b58a062132038c685013a24ca018cef3006202d46f0807102d203c477481bb081a00242168eeb071e24dc6b086850fa61b9c128900717ea3bd43168ee504b2095476080d11dc502d6038817f006101c6038806b016a03ca0bfc0410906206c6468c8f104505d60cf8e96824f3584004806281e300c421981ba815329148f44031816a00c2024cd6100121faa018ce971dde06ec2068071001200c47748049086e10a46b08eeb02ea067c07881271de202a471784ef1e26407a0baceef1ac20294004816902fe05d46f08e87004a1a1437386e90136418403f8c1508be3bb41cd8d0303f2114c05491e5029900c60dd840d00e2060c6b084fb1dd601ac24980f302d205fc6f0803108ce00ea0c1c1b1001205a40bf8182837701c47be8e96830f08cc7774183926a3782080d0ef1de502de8f48e2e80e301c477784d3191a323c27384df09ca3ba405b85090306117c0808d6109f63bac779818704c616945b181bb044e09c44fa41bb89a601c477784df09ce3ba405b85090306117c0808d6109f6181488f4187871e1e2c823872f0f5606168228ec1043e3b9405382dc8203061c0048c8d191e029401589df0dd21bc4397873d1eb20eec1e08eeb071a0e447768ef314be170c2c68ef51d82280c2dc8d92816f01c47778101016e142c0c2410180e23bbc2738ee9030e134c00481010a1604d46b0802b13be1ba43978f5907763bac1c886b31dd904060388eef09ce3ba40c384d30012467c6b0802b13be1b9c374870b0e5e3d641dd8eeb001e0e4477686b309da140c0808e2e830f103c20e8eeb09f635820c2c4e71dd200242338de11a52358420e886a8307060c004850f0a1221bc44d418380e23bbc00484ed016e143c44284e71dd2119c6f08a711d2d02de05a851680e302dc25984e71dd201c47768391016e134c004893709be139428785091ac23bcc16a8ec103063e147768009191a044c44588ad08ca11046f082ef1141060e0c19185169d01c62738ee9016e134c0048c8d096624dc272850f0a1210b46b082751de63bac1c782d51d82061422a8457205601c40c388690c422e142d2826d06e624fa0c3c04709be00246468c8f150638bc2778ef103563b9c188868b1b260cc40af836e830b24dc6b0800909a6139c77480b709663bcc2168eeb071e0b5476082750a1e139426f8c8f003e01ac3a78d5f05d1060e00485670aa23bc20c0c113127d05de12c82d8816f323c05a8e971a263cda05ac1331d2d01c644c85cb1135002674b811b03623a5c0048eef00e2323464780b50302060c81040b59d2e01c405a8d6080e300247778e9702360fe421c8937007b06c47ff8518801300241488e968013002474b817f1c1601c408d803d1dd601540048e9702fe382c0ed8e2f0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc00690a307920b1c3ab410198f632ac7f740ff9d0a29aa07ece1d054a105c77b40f9898e37d2079cd170826342a070c855000a20fa059ceb91d66104c6ad40398072247c85784e100d614f434a866b01c207442e780b30c0e246c3558b3b2486143c258843305cd0386873850f005a01ac83480e101e612f419d40f38a7a1304065850f018e0b443af872902e605b403c814315661caa070c50f019606c4016806b20d214f42608e9314aa03cc36880e1121103ce28780cb036200b47498a5500d641a429e84c111da03860638e010aae03ba03bc077125502ce8348a1703a6218201cc0b301c200e428480b301c22cc425d812d087a146c33580fd143203cc5ae80f902021a448a4868301fe2d6c307912d0cf2177c153890682030b0c598843d0a362d842b3867707be052408040fda15e032c2848b3101fa150c33581d522922d6c55f87171212075c8eb895f210a2d52070c12d087a032c28486d101c22ab45788c9a81c342bc36880e1097a27b2070d149127e1a44368812d087a146c284866b210615d455689ed0976153433c868313020a9c89640b381c2040c08490830a120fec85786d10a3619ac3108aad13da15342db8d1b234602cc1b382db11d904261fd90af01960c8428d850902122ce42a68c9b19621ef448b87590f8a475c8d188f903ee074c4b341098da2032c284810909762ab2084c6210bf60aa43688aad1936056c3de856b0f8a39842f9410381c2146c065850916622d7425d8d8716aa03cc50c806b136e0c8485790ab16b615b4482875719161b2c48491a312bd03ce25e90ae81c3032c28480e115fa2cc422084bb01f203cc50c806b136e42bc07f860f0c4621942ef8b5b0a961e2433c90d70e3604061558a6a81ff1a0c68d86bd06ce0dfc2a58a6b1ea60aac09187cd12121dc48d18fef12bd03ce3718b6100d603cc4db40f98ad615bc8d58b5481e70aa4190867d0976110491e89811016183c2a5876505fe1b0a070c5090da22ab436880e100d6265a070c6c90da203842ed851b02f62b4c4768f552346475c78887c9128e2b1c51e87891bdd03862a684bb0d921b442ed80cb0a1e031c658802d15a627b478a8683068228f2065c50f019648b2067c07108b9032e2878a28816f0f5407040b5816a126c2518f3e816b3cec24e8f44815b0c0c08c40ab8b3e165c2bd91da8153245c481844111e902960ef88ac814301a40bd897512de11044ca831f144d026e035835e810317ec1d291b480ff067c0cc80b880e71694592407180e201cc0b1850480e701c429f807300fe058c45a8e0480ff14fc0d581630a6d01de1898a1c80e71a5429f8605010201dc0a440718c0a14fc038845100fe01ca040c66d1b9501fe34a834b0a5e1aac336814880e718140388451089a14fc03980778ac642ba039c6950a7605243278dca80e314fc038860500e62ba434a86ab069630fc52684c1213e1eca039c53f0c9e3812038c07106b6181429f86950d560d6c267407180e214fc34a835b0c0a431c2994071884a1cb40a4405f823600b2024cdd1222a40e201cc06b136d00c61a38a10805b01ac1c5402792020fc447840138972040a008c54706c602240ca8fba801f007c00c81fa801300445f786d4800f003c20680311c1600446b08027005a3a5c0038eed00ee002421684291dde3bcc77480a513be11841c88f390dce1bc42c6877f0e7a3b041fa829b0bb63b9403a819f033a3bc409c8ee6801f00b401880391dde003c02480131de1003e0078ee9002216bc6b040498062382c0088d61004e049c0038eed0092003c77483911d2e1b9c3bf8b29019501260c38039801e3ba40088d61083a3e3a007c02d07320bec01680071dda00c470580391dde109c7fc8de100263bc400780b50e1a3a1c80780f280733bcc0088d61005a10841e981bb001200446b08ef3084200c47058027014a489c02f401180723bbc0168e97000e0024218813b0d6234a47748de9090e004443e4039805a3a5c018842f02761ac43918519200201fa016ce9703363bac74b8e2f005a13bc11d402d805a001c7768eeb00721c343a98da702ea3bc428f80b51d0d00ee1a6824e807338bc0188e0b001245b2016c0311c1638bc05580071dda3bac24c8e97001200b477780391dd211946f0803b196e012411d403f919a1e3c7c5916c80773fcc74b40399c5e00b4777845f06b900b622f80071dda3a5c23184611bc23ba40228a49206605a474380311c1602ac74b80071dda00b4386900f029a147c11d402d8062382c0558eeb1d2e002401d401389fa10b42598403021214fc1d18510800f3a5c009802d1bc211d4259840d0e463bac0038ee90062382c004819f0332066c778818b1d0e38bc27780ad007e407a009c0071dd2002477780131ac2013c05289df0dce026c01c80711dd60e84779819b1c5e067c0cc819d1de23a1c07f8ee7092a1eb414b8ca906e23bd42f781510a361172038c081007200240038ee9002635844ef86e70e1600ee80f823a807300c470580ab0101004e0168de1000e3ba401c813b00de10c47758ef3002600ec038870b0012066c0cf8e2f203e3bc2038c38f0f021e9c0c24013827600b46f0803900de10c47758493000e3ba41c78055081a00c4705845f20663a1c03980ad002500b600380311c1601c405080a903b200b2054c13b0872) (ReplayFast.packedGroup 6 0x3cd20e0c1c103971d0c0e5401d8a0604c452f840b1a3a007418489688397168430f81130bad07060308a0d00563b620dbc1a100b2125404b854b098634b477f8ee10d66297c0e2840d0b4216e414e81ec80cb18b424f84950a96282c7a082510c5a3b7402b81a7034201940e28f0d22ee095c6f8836d1e6237fc21d81f882f30e840b7c42d0855045628186b2821f39247238e45085a24b2082c3e51f31040e6b28d830b5a3622077c12321fe02ca06dc03d076a1322008c0c5002101ee4d188c500f6248a060c995134623144d889871bce248a058cad715be2bbc0888ae6815f02bc36780b0817714a40a440b190661b34057c8370da220ea052c475011d02563ca876e810f016c0f8406f80d61b3408c405ba15e1b34035812303a6046402d812905522ecc037405b80d6048c0e9811900b61a0c36787e3010e220c2fd830f06ce03fc84a82ab0eae2ecc3b38abb08460d0a043c831106601ac091825102ba2af407f856f006a040a02dc169000a1b34035812303a600340838c1b1032016a037c6cd0d9e0f1202dc107001a1a3c31f863b192d01160ec812280831f9c05488f111ea24242538f20807b078405d89bc807700b4185825e80672bcc01080692346142c83981b100420c2c016806b097e474c73c803b007a38043ee924708b200cc75280a9018e014201ec01702e2011c02092471b3100ee340806b0d2219ac01d866323ce0084185802d0362011401e40518412261a022c69102e23604046403d8fce439a01dc66b097e43148e980210d0201ac348850902e2452401d854303a900ee0d8830b005a05c422c8ea50c0e2aac0548e1d0f6e2fec0fd87e713b6043a01bd0cd050500ce185802d036201a40528ea48043142427b80210a1600cc10180c1007a1a2425f866b006e33cc0b781f500d62fec0e584eb054a1a9488d4037836200dc1108a66806f003461185dc804300cc0f4803b02e23604010866b007605c4325402189ca15140198e13007a00cc25f80c10cd600ec5fc820d0d120704022821d23f600dc01040458182036a01dc00d006612fc34d89a50076011400e80510bba084c01d85810089014610a820a808b196c344870f03560254595403b80b21a5401980c1007a1a2400682ed09da0fbc2008f930e1e06ac0d18503184e0c5c22586eb0bba194c21f8305093602bc8ae855b00b609a40ce828d0b9241b483c40338a1614240198171079500de3448115010e00ec18d403382e200dc6c08033097e00dc3ee803d02e208ca01bc033097e0114275869b1f1e12cc01b40458c0e080c060803d02e2204c0228697016203ba022c6890cd61edc67940378066080c060803d0d1205c425f866b19e61edc8f784eb006e1a944ed81fa806f03046798033040600f43448171097e19ac8f784eb082a1a94037801903f500ce3038033002e05c40208201008900ce0198171008900ce08b817100de139c01e82ed09da1a5c2a78619089600dc0288033003e0e345688179184e10fc08280af0e1a1b5c0da81b70ab6406c2ae40338d2a12fc01982350d1220ba019c44b001a177434a868905da13b42d0823b0a0e3e4c01983050346156c02d843f036a1724143820684771a5411ac45d1b3d08ce34b80ee840705c426e917109c61cfa0fdc58902de005c19140c18a12142c32f8d5f018103be30382a500de3632060c0c105620af415d82b9007a05c407786f500823662060c0c105760ae401e8171097e47bc285900109d61a940fd8e13054a402413f41fb95a234a41528d8c818319ac32f817109c6192a01ec1fb007901163358e02807b18040b891fd007a12fc06087dd00321a2428485f1080900f606081e9007a030425f87dd0466142c15c822700d6003414a8235144a0114284820309661a2400686e50606141c0cf8ab8846b03040b888a2846718043be42278c021a4c4f9410f9a52278a060c4bf018213f43a890ae818300f4060830d0d121b0485740c1807a0aec15e80210cc6180434484bf0a0e0e841d885f281670b2c091403d82e200f4121834e807b00f428481fb0d2633cc46986890166151429e80c1010e07a41fe40b382e219ac8a1403d8a1207ec469868902e212fc335803d056a021c11384bf176e40048f7922f018100f6284850b03f61a4c67988d300d618040b884bf0fba08cc5db91ef007a043c0598d2913fd02ce00682950406161420280b2846705c4335822789c6450a101cadf10d6267452383dd11e107ee0b8866b09ca450a0fcc58d15c507de5f48beb0d5507b688a80ad0ccd077e1f183e9008a3b420edd1a10305076685180fe825304a450c41bb932a044c64341ad85520bf20cacda506c9064636880fe81db01c42a181cb01da0f6c8f940b3848202ca067c0cf08ad063e2e68276831701c44f34187801a25ba0c2c00d12f9060e43b90e2817700346cb40ad817602b20bfc5fb20190496503812482eb006c11f4173801a25d20b6c2d30a3105ae206887482a319a40f6414d8caa1902060c1a50181052e06684b9028e3c5463081908273180c57d813881fb38740f58d5f01f904e61278d948103020482f41278aea446206fc37d01bd048e83589b6823300344bb4109818a0334140403583a615bc1558237212a14c42c1875d0eae00d40c787890ece09748bc85e10bca20a404f816b08ca0a5c24e90508207)) (q (ReplayFast.packedGroup 6 0x3542b09083055219ec2ba826f19490356068807300d2439a058c1a506ad02be2ba8c5880e7386c02086030a22144c19b807281430e0c0f1409b83e22182039c32d0185010602080732292180c8c892010aca069c41740418c0601cc02080a10c6646ac7d291d70c0646ac3488669231a218c057809b16821aac27290dc814301040508386808301cc3019191008233441ea85cf0816447c048c62d01a5010604880410c0601cc3488517232235fc2be80b08123180c03991910d22024407480d9063202c68bb8e1f0b2d02460828603014202c4048818c8163059c61c859e8123034405084b3020a03b402084cb049605f40d082e3022a02142e980f107c2035428b404180d603440508603232201cc22b80410a7a13048fe8539176e03bc1b2834907c234540a840418c06028425986310c46034408280ed022a24fc035860f01620104006810e808303440508603232201cc22b84b3012204545a08040822b044c034800d1d51041603980e681db088c3019191014216fc20284b301da10547c740ed81a2028428b83e109c63e5c10e91770afa092461c80d5863201ac057901306c902be6fe831881430344301806b0d223cdc5b980d501da0d92039c67f01a21a0c034893f0caa46ac035860323c646442cb8599080a041458d9041015e18cc3188ef9043a028403940af8cfe1a0c034893f0d0201ac30780b1015e043e08c8327014229740b940af80d224fc30780b1096602ba058c3d315de15d405841058caa180c8c885990b2e478c068806b23fa476c077c339032903460688b8b119224a41ed8979171609e40d181ab20910346310827d0af214447a3843302fd02fe36386cf0d9a2b0470d86cd020e00343678aa70ce61a3a039c2110c5a01ca057c3ed043e08743c34035815e00d205cc0af0db102d60578a60815b02bc4e640a5815e1c7204cc0af07ed025e0579022810b047c0a0922c810315a4892407f8cf2021203ac1d3192e233a032c3690359018636680ee80b31884040404386fe1a0c18790f921a9008e011825704b2328a011cc6f04aa31ca00ec0590936127c24a84a30a9601840218d311cde3c9c7a58f430262007428183a1034202b403280b9004647040a240658cae198488a83070b81010e0308043093e128c0cd8065085a3aea032c0590936127c251854b00ca3c8c05a8d270a0647ac4f840658946127c08a819b1d75010e03080590936127c25182511ca639ac60e8e63085a2f4c0218e2b00ca422c1c985bd1b6e1f2c12c82171c9901967388e2b1cb6444405f40438946126c7358e5300860874726404384a2010c6db82551c82394c71180d109b5018624d849f092a152c032806100ea025c128807f1c8e39142168bd30b4216ec7258e2d01321ad471a8fe120221b9c0528e4300562902052ce4708e2043a04cce451c8e2f4c2dd8057045101fe12880991a8e10b40528db1211601fc71382531c763e947138e570b3639a405fc41f03f101fe8458e57085a41c4734807f080a007c34c806b211902962168c0f04a2096412a8e271c7606fc7d28247017e012c05240bf9cd2395c082807f230102961cc84271f1a28c204cc2510132029471c85ef0d6a122471282591b5d0296128825504a636bc0218e24813310b41d084051f1a16ec7c883a1080a16ec02b825109120e4c11486b5013201fc71f82551b6902666d682551c6d01d6030806500ae126c24f8075014a094404c85ef0d6a340411240a583363a9204cc09902f237aa04cc19b04a2029400c816f1d45010e02180a480eb0184032849b093e152c03a819b013206840e28eb4813310b42da8503080d01d6098819b00b2126c03a842d0a06102435980ad0b72316c5d740758336127c74f80bf0336069c24f8eab09363ad4128854b0342051473f82ed060e026474c8e9b04aa01d46e7816906ed02fe05f814582620c2a05fc307230502662f790d50c4d01d619f81450e2215640a7873680c3019424d849f092a02642a5807500c202fc02c81ff003a3c82030c097013201840cd8ebc80c3018405fc19b1d6d01862d0805900ae140c2dd85b90b6a292c359840d017e00ac03086e70dde404439a81b3045a04c440081ec83670bb41028eff020e175a05fc19b1d6101d61288e491c9e399472f8e6d00ea16842dd8e310366404437380bf1486292c72c40bf8b6a16e42dd8e6d1c92016402b84f907fe01fc72c82291826094435a80bf11ca2f248248d248367064c7f081b51c7a1ad4714407f9486107c0e540759cda304c724805904a2332c5e98a5f1cb21034286850109f2290c18586ef020e1cd42ec858b0b1a38a435a833100862392032c49b093e125404b80990c5a01947278e651cbe06dc03f8ccb17a6085c72c840d0a1a38c4015830b00ea0184176894a80ff18b40db84f9074239b402b85a10b760ffc71881c1083e39640d990110dce08747148bed0c3e442c03f8d11047901d60dc8074838308747148a0d036a27520dbc3a1149614ac3598a5f1cb238c420685a10056018437390110367064c7f08075836a38f471485ef00e90196128862d0936127c24a80970132019478d8f210a060e843598a5f149614ac20685a11e2e001c01580610dce40440c98fe103663cf478240658c5a016424d8495012e04c410b821d00ca140c52581b7003a0704206841f0d66) (ReplayFast.packedGroup 6 0x19a408b40dd802a1a8433486490ca21a8c32780dd033a039c0cf819906a214d408b812b19ea01bc44340dd80da0054324866b01ba03d408e80d10d8206a42b18141018a312c33589110cda0c9c264811909b21ebc3dd8c4f113a0bc47d5411d8cda047409581458d920612095c6690ca21a8c6698ce122ea032208ec6510d4619b408c8cd319c245d443640f58cd2192432886a30cda152c36080f50232334c436835102c6045e49d83d902b103d662580e18cda0c9c2a9818481bb06ac350864f034614d43368c4b064e04640b9854d18c502663c98098802b3a5400a40c9910e0f644444015802a038411180c901ba0f6433580d10cd2258206ec0e1002a088c064821f054a19a4336893f01ba0e2c01e810d00da3e3c2e68c85193a3064179807681bb0a943348c77000e33942d48cd900ee140c60082f701ba334a064c6490ca245a200ac0e10c92194406480f5127e48b400a81d10456200408e811706360674633411d8192038407a893f245a00540e8822b100204743248651022e0c6c0ce8c40823b032407080f5127e48b400a81d10456200408b80f5127e169c07080c9245a00540e8822b10021924328831b023a06ac81a411d81c2194432480c901ea24fc916801503a208ac400831b023a0674635411d81c2194432480c901ea24fc916801503a208ac400831b1c360a94334869f0c5a11ec1be819d147e10a45b5858d18a5005601682a50c92194408e80151002087408b831b033a30f200ac6a10cd21a8c335869f0cda08ac5c88007002a16a46068cd9225207da08ecc85043a339207ac66b01d7034485740c9819218b432480d3215d032606480f5127e04742868f8f0b9a03aa08ec66916d503d6334850d1f1e1744075d0bb175634b47b8841d1a15032633580d10d3e1a8433486490c9e07342868f711f1e05ac0648b991a16108468240e18432085c070850d1f1e03ac0068b9119ca107c210841919ae337c7b98cd881d73e3c108864d0c921944351866b0d3e083c7ab801f11f6101420a862d01a617d456280691551038610b82190d4219a432886a30cd61a7c336802d172203ac1078017003603d40fb80e10256300408e922d01a22b141c2836f19a504ae35086a3204d03ae10b8117005a19445d180dd833a312a068c0cd2106033406890bf0b1601a405f88190fb2044c45992291f1e00c4854887681a3019c4d040cd80263f4202dc123105203fa018c1f100b62682009c68300260f6450b80130d0603440344013a17e004c06e80eb07f600c432b8681028a2cc425b914f0f2e13640668301121103ae29f812b0cfe24fc0ad80eb01c50516018801307f601ac34086d1028a2ab442284b718ea453a0a2c657060100c6009865701ba146c1fd867f127e1a0c340866f1402282401884b70aea01c44ec91a90f5e2f7c18084c481bb1a0c06e8a190d06227206ec681028a2cc485f867f127e195406e8b551e8e03441d68b5d0aea052206ec1450d022cc485f83fb055219fc49f856d01ba44620a2d0bf028a0fec33f893f0caa05347a380d122ee0eb40e88f9f0f721d8446781490aea2b3a0a6c14504ce19fc49f856d152e052625b83fb055219bc65241458d021652009c3fb0cfe24fc34186810cde19544888013028a2c3450482a9029232942b685751666034459c414995ea0eb41db8f4716650516009868112221a0c32a81451402286450889f90a9a052426b87af0f863d5463c843d1f0a289a0a4c3ad076e3d1c50e414591e619fc49f81490ada05141fd82a900261a04488866f0a9a260421e8f850da205ea0a4d0bf11e6285c1fd82a90d0224440a486030caa19fc49f866f0b2e0eb46528575210505261fd81450a9a0aa40098681122219fc49f86830cde17f40a7892915f60eb41e3820f194a3ecc0a685ab0b463c020a2c3fb00261a04488867f127e19bc32a90bf15fa05142b6857516aa03445ae4145855232941d683b71e8e2d52009c68112220fec33f893f00d61a0c33781450292056c0b28151217e28645aa8b3f0026257c4498abe82cb24445868a09164e2ccc15489050e3e32943ab87af0f460eb426c80c5019a24045dd83270d96255a0a8c67f127e05140a4815b0d06054444e415b8ada15d45b3415187f60aa40a48681122219fc49f914f0f2e05441b58b110bce2d0a0a8c3fb0d0224448a787a10f2e0aa433788f31f1e15340ad84f1245a0fbc2588b53075a135c85f41498d0219543048148829f1a042884149a1e614420a2c68108de1442009ca19227a453c3e3879709b2004c90c412b8caa195c50786b7171100c60188a26824f1a440f7820e822b102c15940b38d9a02ca087c6af03bd011606286cd0089040e4108102820b046c22984f281fb19e419440f181da04e2077c1eb2406196c07e40ed8d2e03f2050c683014103a68ba814881ab43ec5c9824e80cf019c068807300d102ae068807300d224fc45380d100e601a407480d501da0fec43080ab01a2420a055c0d10c060eb42cf81d111f21d5c7a3857b0ad61984074807300d2241426a84b9123e48cc2af80ab0c1e14ec1e48165025503b630180e901aa0eb47a3856b0b3e074403580d100e601a483488f90eae241425b922081d3010485f40d581a201cc03483fb0552035484185752232488206cc957024e259a06ac0d100e601a41fd82a91f96))) (q (q (ReplayFast.packedGroup 6 0x2acc8268fdd023d00c601b8039020e150c1e78605001a04b401f803d006242a47ee8ab2807f1974673843504b640e2018c3cf096230cc5b98030807b00045db84eb0cae19948964037896200dc1e78543007202fc40c875900d6003401e80d701be01146a5403d9b0e00c60188038806f14241e785430c0a1214227844508162cf2017c035079100a61ec89a08047188435e401d8002269419840158002181c044854705721a5c1b1848b198600dc0aa837d00a5000e45f80018002000c21c81208007000c000813f2075000e335801d0a22000400a802d025e000c81a866d023206ac9008144800700540168001027600747c780c30006314a00ec015004600b200ac001002a19ac65c801d081a10e4218843719be336466b80a7092601b428984ed04361e4482386dd0f560b74257845f08ce2f2c8fc8251022d008e0368000803b40ec000813b1895000e00086690cd6485a000c03d000600743268649004617140008ced192233e42d4893f020e33ba000c651005e1a8c1a880030c92008c00086a1007e416c27f831b005100fe328802f0d460d440118001007e22bc014403fa402000e0178003003a193432480230b8a00042a586a10ca21a8c335864f024212c401e8351215e034444186bf007e24fc291860f0a720284479804f03b613a2027c03d0c9242bc00e864d0046171433580d1127e33b464885a919f100fe01e80010006048425886491106158c22c403d83560002017c1a5000100962d48180804719ac001812109620054334864d0d461a7c3368025215e03440179149041e3d5c49f8017037a368c13d808f004624ac4aa894f12c6248c15483b701b100be857801d0c92193c0e640298cd20322012d0af1c3619ac00081ab0c9219440d48315066e144a00ec003085a0482001c003003a3e3c06e80030cd619a434f83e3003a2e7402a8015171a000431c847108fe2e845b881ab0932027c5ca80ad02822e42001c003003b000433584fd0a21000e0018f8f0cd219ac1f1805680073e3c02b845f002a19a4335866d00063304090847f0a322f3c08d82d904a209646a48c7c800704843358f8f0832146408d8001002a11c423f809d199a00a469181ab004a126467c82890169000600e866b0cd200f4001864f0c9204841f1816d07321abc23f84711ee628cc3f48017002a1a8c08786511f022ac41268023005e1e6c28c811b0a2213b4079809d08be017416c86e7176a4894000403d803a3e3c0178003007a107c07a8c66807b03d4629401d800600bc090866b085a007401e90350a2604f4631403d8336318a00ec015086610b4206831d0cd600f428984ed206a03ec0d3801d0336311a00ec04f0146007424f803f1a1633e44668289013100fe24f803f19d2233437e8a42807f127c051828901710076051804f19fe345c6768a43051241f414f801d012d00f6219842d081a046c0988137027a00f462b8da90dce0adc5f9403d802a32fc6608bfd17ce127c277803e800700f4625819b000500f6001800d005a0054336803d195e04641169041034e33ec28680e1023900f6001802d0cd6043428840038242018c81a842d1f1e000c0618063024240d42168f8f005e04ac001c063024240d4216802f002a1a8433486a30cd61a7c0018c011972335c7df839907c61abc5e5882b08be31dc0fb82590a41000e090802f00c640d401e842d09da005406d8cbf0146017c0068c07032e32540858d0d0516128c05280030169036e0908063206a10b400a86690cd60e64357822e807b10b47c780150cd219ac6648ce100be00f422f80c31a0e3efc1cc86af17ae05dc64040c38cda19a433580da807b3384334866b07c600f2031c12100c6338406184b1086600f601e8d0680c7018c600802f024205246008c1908323e3c2588433007a301a031c02f0242018c2778133029319ac28884b1085a10cc01e8cfe82673364216842702663e3a031c121005e19b4031811b064e19ac288842d086633644e38cd68267335c095c41f19c900be5d3812b16ee0484335802f0a26046c061840d096210b42198b9d173213bc24f88cd0f1e3e2c8b68b75026e00f45c8402f8256048481a842d1f1e13b45bb86690cd619b428c811b02922e445bf813309662dd422f916d0e1a418401780db173100be00a8b8d0cd219ac7df83990d5e2dc40178b82829310b40a0c0f516fd04ae0cd8b7e81bb03745d54121802a48aa08bc6d10545008e00a8023178e2efc1298bc2821716ec604801f080903d63358f8881e719ac09885030a29027600a80a3013a2f1a01ec6690cd619b401e84c9076e061a02bc05701e6037606e9015173903762088419173100a65ed8bcf08322dc200ac029002a030e3358510805300a400a80638cd6144a014c0150d421924328864f0052003419b810b0186339418a8107035633c449d8ce0805301b420680150d4219ac32780dd063a085c10e8029033a06ac0d1853500c603d406888f3244219ac068866d07021a8432486a30a9a048c85f80ff029624248a680c511fd018e0d58c628053046c33580eb0c92194435190af01ce1b040d49175034a313c61e802916ee2dec1648b868053005401480630dce40440908c1917ee0a4c0da904b13ae064c08b8c0b0b4216344048c06824300a403186e72022048462041178cd229bc1b48ac681eb) (ReplayFast.packedGroup 6 0x368c841856d00d607f48af803701a612d430788270b621f943ec87f317c630dc03b804f007200f203bc0770552044a02bd1491eae083c0e48da32106045c0308a170d22004c01b84b500ae12c40404057802645241078f5700c2410402b8547012e4294069807d1fb61a4401b84b50392368c841801b022e285c2b6806b0c72019c10c821701ce0eb447d8085018a45540c4850d1932049421e906901b6026c85f8c651336043a02bc01301a607246d19083038e006c00b806b0d2203dc04184b10fe242a410c821701ce0d9403e82b3010a027402b808881071a440098037096a285c8a4811701033e3c2e689bf217d019e31c8219056501868a4860315f6083a02ececb1bb60954769404d89fa292c026851080730aac06d4033810e019c01c9147018500460308f8f215e01ac340906900ba074c04d8033217e0ed457990830aca30ec67d86bd06ce432408b860f01b617347458bd10fae10f43b380950022428202ec083210642bc040805d11e601ac834868100c23e3c8a48117224e17343f08761017e1afc3078123000643d40958043015902fe8648080815b02b4063850b023902b60359069059e0b44154811901471b4405f4081a15e1a0407e80db00ba23cc857806b20d201847c78081022e1c041b380950ed61d6c3e0909520a60e2c28590be812b42bc035906901b60aac34881cf1fde43d404d804f00b50206857806b20d20aac02e88f30d0201847c791270fae1f7c3b387790f2e04044a2809b006642fa02ed0af00d641a40308f8f1bee48cc2af90812106183c311805d06ce045c06d91270b9a1f5c3fb8767087a42840a18c4880c30254857806b20d203c408b856d010223cc6fb92330abe4204841860f06ce017406d82ab159208dc04d8607006605c485f809d00c2060c4dc90f480bb420c035906900ba01c45f880ad21e9020685780950146117c07d87fb0e9a020492380da81f7028c37f860f0fe203ec841812d01b631ec152809a825b491c85740fb899a028e01090bf01e2045c2b690af0d0202540c180fb0b261f5c3bc80a301fb3f4484140a3814623f464140f1a15e0254565862319f6281484192330a96060c47980a3014f008485f40a3a0aa448463c409583a242bc035906903a6026c8a481710c0e386c1528332810310348578183095242a43f8908301360a648bc40798cf213b4288840d0ada074c15590af217e004c25b80fd0e361f3c3eb87890ed6164c08080fb0952420a02dc169030642bc8d180eb014e004c85f88f309723f448418081088200141b3805b01de285a02dd0af00d604643488607006241a406d82ab030603ec2c181d1054a028c13d8079046211b404a805a81031b4485791a3217e05a405388f3097201ac83480db0556060c84181072292045c2ba812d01e202fc50b89050cf603ec3ce8081130104b68418169014e23cc25c91a300260e0c00240db8322036a095c9e9217d049e368911c82471fdc090c441030502b607d895d217d001600280ac814f0014053403d800a00f208fc00502b5030600280c080f7001403d4085800a021208ec005245901de0028076821300140844027800a009a054c0050151045e002893e822700144e1410f800a0c4a086c0052445042e00281e4820f00140bd40fb800a2a5a07ac005122103ce002846a81d700140eb40e9800a20d2070c0051411037e0028b3081bb00144d740db800a28f206cc005157d035e0028af481a3001454840c9800a20e2061c005117102fe00289ec817b001450040b9800a293a05bc005127102ce00289d8814b00144954087800a23b2037c00511bd01a6002895680cf00144804039800a2342010c039000b00144d080672179005647c9095124900460a1924511e5001603780eb0022001414a84f7010d00160e88015010e03ac11381d1000a041c05f88190fb21644321875900d602ca00ac06b022601a405f88190fb21d6405c4011810e0e7408383cd05860324008835b05720084074801505d5008604381f30023004429f8695010e183405280d11d120e7405f88190f62030c7c785e70ce60f343ac87d9102e041c15590a3018a00842b78ceb0dbe0eb425a9039217d00860648bb8802303241e6839d017e20643e287690eb2205c176845f010e23cc7448011004202f425d856f0ae21b1c36788eb028e3ea453b90a10a4e1554147837908921d4c3b94021816e0e74043802101a31b3c05040b7873a02fc40c8759079a3a248518769010e00443d880c31f1e23cc4a280d111c6031c3638891016e2c3a064c39d097a42f2061c02901d502f63398324817330440dd40b78a1603aa05ac4bb1f5219e47da40ad8e021b0435f893f0a96183c8d040a783ae181c03040a582e200c2051c6a505ad004684a90a303a20042050d231155900060008126813b00040f34099800202f204bc00103a9022600086f880c700041d34061800209aa02ec0011ad5015e000837a80a30004848404f800239da024c00121b50116000891a807f000468c40378002207a018c0010d5500a60358029007202dc284803116de0494065805f0d1e20643ac8037079e01a413081d100c100a60188028807b23cc09188c5132e261c4bd89af00a20da42a68e18805300a401c4037800222fc00080310a8600e403485ff169a00c41e785090a1e032c024830b0362)) (q (ReplayFast.packedGroup 6 0x2a2019cb85210601ac86b86c10026010450b91af045a0c741858037075a307c3f0906901361d843658032809f2e145708038807f2e141c086c322a606941a9402d8702491c8a4862d01a61b0c08b8659034a158c1ab88f3005a420c029801f019e102c77c8441007e12c40938106807f18bc31680d307021b0c32c91750d5200240d28357005a3e641158d1b061600dc1d690830ac623cc923914900a6007c2058117019e3be4221811b0206005c01f80130082285c7c785cd007a03e430a8d42806f004c32b9206805b0e0431686c301a619648ba86a9034a0d5c00980410ac6195c68d800900d63e141228f6d05d213ac1158137061500261c09247229201ac01b862d01a61b0c32b86590026152c0d2856306ae45d402088f30d52088c10f80091f0a3db449b84ea8013285c08b8053003e3dbc004802d064e01b425d8f8f0b9a41a41f88f65058a3b7a01bcb8502ba413403592472292045c84191b90c0a1fc403886331f1e23cc3078037142e173401e83ad013641a409581d302c2214a01ed149022e285c2e6857500d6163c834809b0fc201fc021876101422304070403987020d4c0d29066806f181457d80e3049237f201ac12111e500c68a48f67015500ae05d847308b1008e3488037041d00060009083005600c426880230ac608e2011cda30bf618842f9818b0d22008c35d852d00a1008e01180130a7a3fb2018c02b0002420c31085fb00622d64031403180560004841846f0c42410c2fd805900d61a440728af31fa2004c4038365006217dc1b68d11031a06bc28b40318056000484181c30ba60332015c00107ae420a008c1d3212a1d743ab87890ece0aac08040018066036c1fd802b0002452408b809b00d6285c01880e9006a004403c80a0806b285c0e980350eb61f0436591270716143c7c740358062074c11b82ab0e921dac3fa825d22f23fbc61b8def013e0dc452d40319f923fa2015c0db000201ac83480410066026c8a481170cf60aac0098575046e42fc069860f10fe2b242f083670fea1f3c25c84b711e64204050400180d6176c09c8a170c0e0a940158f8f0fe200041c481d1006203ac83481831372029a018c5db00b60352015c5db0272285c0089149022e00c401583f1005100c68a481250bb604e450b81170b9a181c3488031005e036c15680350e4a055c1da81830a8642fa01ac6070052285c8a481170b9a271425d88f323fa42fa017c5cd025203840c789c513ba150c05e402ba29204942ed8139000200a406d803300d641a450b9149022e17342ba82ad1cfa03ac152802b120a44f48a78c2f02ae2f643ab876b0f421f941d681d10b6613d4166802f01b204241b481cf11e500be156857506d600e447984c1217d00ae50b9149022e17342ba82ad1cfa1aa4206806b054a12d425d88f3005e0e2c08c831f0992063c0688dbb006a00ac0ee8334805f12d42e68575055a39f4354840d196a074485f802f075a00ac28b402f8b9a00ba01cc6a90b9a15d4658811d217e00ac01ac3ad005f0d142c7402b89d604d409b82248053028436880de802b45247ab8da30b0e083a000c06b20d200042fd90830c0a018450b81fd00d6452408b80150052036c1558237005e0cbc0158fef02520da406c402f819227740688187006a19ec032402b846e0aac0308a1703a645247ab811700d60cbc7f78367005e3b3c76185cd1f1e00e4763811b195e01b418e8d5d0da2160c015839680730e2c1858ec4805f452482040298c0e026a00ac5fb210618143038061142e45247ab81170532084410c820f002e09cc017400180d6018450b91491eae045c1079041002e07246d19083005200048768015053208640479069005f00bc04d4033814604a2017c0db03a608dc1ca83611bb2357402f86150c26350a00ad1491eae410400090ed0052018410781c91b46420c00f8017022e18cc22b860f011e01f401c803d07f6285c00a81d3013500562b6802f129a029400a80330ead00be02e8ddd00aa00bc05c810b076e0f444da403d80c2452482080290072083c3198f5703920004876860f142e368c841811701360fec0e9832b0fae1f843bc876118f623e4059403980d60c7401c838a80671de48d28c83096a0c04479400180524524107801f0036005c7ab8001054a02340a940018052452403586910066004c01e80010a920b84018403d80d645247ab8061142e083c0e48da30052005c04980330752013c3488013006e12d40699083038e0264092803c809f044c086807b1bc900f601e80b900de02dc1df89b4807b183c8a481170ada0aac38d878918f6026a019d149041e00a4035869106ca00c4019803d0c620084259403d8392071c1cf801f0a5618b42718066806745247ab820f0392368c0308a17038e0e7c035836523fa23cc08b856d0052005c049801f08b6030401990830c66183c01e80b9016648f44c2403d8556051c62e809a807318e465784b28053452410781c9038e01ac34880571e6e0e7c01c8657007a018450b9149022e00a47c785cd024a15b40fe806b1fb6174c1d68e8b0fae1d2c2d983f101ba01a4050807501c100f61b28061142e452408b80291f1e17342a1820f003e006c8208f57054a054c01d86390e0a482c81c8937045d00e60308a172292045c02b80291f1e173410781c9038e0e7c09286911eae) (q (ReplayFast.packedGroup 5 0x3e001800f0001002600180010012003e077807280130a9450b80030002002c841806b0011002e00184bd00010026341800d01b6026c0089068800f000c1c18000800b158c0018fa30001000e002800315d90016001817f2292010c00286570d02004c02081172106285c0048021000e3e3c28b85cd027e04bc09a84eb0d4a00bc31886390d7208641f34009800a004c01080050d02000c8a484090566001e0028681075a004c0208f8f000605fc8418659000e18c4307803c800f1a9c302881315610016021800302fe05748a4806b0012199433182bf0046092400586310c72183c002904d0446087c8bb90a70072158c47987752106285c08b800f000e01b47c79069013617340e98122801f10c43814005800605fc0ae80e72292001481f808b0032491c08a40058006452402180090cca008c16082bf02fe0574002822b001e4294042400f80d60b7c0209058800b000c0bf800b0c72002415f824900860874841830b214e159409b83810072158c35488f30eea003c28780f5000a060a007cf8f009a0eca005c00302fe002415f824900390026001817f00120924853838101610026004860315f500260018009101a45d485340098086000c0bf815d229201ac34890a70aca0124004800b0432088c08b8a17000e01b47c788130b9a0b9408c8327031e061a003c38b007606c400380251d45002e00f801b002e01ac159881307d6032c287819f06160412004d0a7002e000c0bf815d011601c43ba8381003e005c0d290c28007010c0019149002a002410782bf0702128400540098012000c00a91491eae003c00ec6a70071003e0018015210645247ab86590012004c020868102ba083c00b801f0116033c01c86a90702002c0d286c30c1e00847c784b3226a00f2004c003229200243418175041d0026303835b000645247e880d306b218b47ab904104f5000e8a4806b248e0e040048355008a057c015800f00061e7c25986650cb2198c35f862d0872272421982290756385a007c00906b60e04007801d0c5a0244361865922e90076022853d11e61a441ad8607100e0e041aa80ed248e4524319860f003a1b0432c811721060d440a18183015e12ec014401d8c1e45242a581172106047c0c188650051003e035838100120d54022802b06b6181c923914900261afc360862d0ac645d42a482bf0fe2120423e8d3f081207a47d04009805a00240189149248e00b401f8381001218a402786a9170a057449080330d6e43e409281a5033e152c4798117210615d4307806b0d22285c8d782291f32415c0078357019e102c1d78665054e011c025801d091a03d409189811b86) (ReplayFast.packedGroup 3 0x10af0016000c0008683001a420c0078a17000a0fec06d80110135001603590690012181c319860f0016420c8a481170aea001447980030002001c1b390d50a96004c70d80150556005c06a80eb028e02d429280d6802f000c009805a802b03fc4c281110171004e0018001000e0d9c86a8009001e285c8a48117000a23cc3418fdb0fe22d040cf8f8f0b9a036c741814721e9001e0078a172292045c004800511e6000c000800721aa386c0d280131fb61fc47c784090b9a3cbc74683f1004e051c4c240138012181c319860f0006002c841800f000a23cc8a4801301e61fec3b880948027001400580352105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33236 : (runProg 6 (evenMask 217) (s33236,get4 s33236 0) p33236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h79 h84 h96 h108 h112 h116 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R Z5471 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1805,Z6194,Z1805,Z1805⟩,⟨(R u126 Z2807 126),(R Z7072 u16 16),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z270,Z4850,Z270,Z270⟩,⟨Z1127,(R (R Z5591 u96 96) u112 112),Z1127,Z1127⟩,⟨Z1965,Z6390,Z1965,Z1965⟩,⟨(R u121 Z3056 121),(R Z7301 u16 16),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5027 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z6604,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3385,(R Z7630 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z690,Z5332,Z690,Z690⟩,⟨(R u79 Z1595 79),(R Z5972 u16 16),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2547 121),Z6864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3864,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1010 84),Z5499,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1837,(R Z6236 u16 16),Z1837,Z1837⟩,⟨(R u120 Z2853 120),(R Z7197 u16 16),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4881 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5615 u96 96) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),Z6448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R Z7445 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z554,Z5204,Z554,Z554⟩,⟨Z1397,(R Z5784 u124 124),Z1397,Z1397⟩,⟨(R (R Z2316 u46 46) u61 61),Z6664,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z7754,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5369,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,Z5523,Z1056,Z1056⟩,⟨Z1879,(R Z6298 u16 16),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7237,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4945 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5637 u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u128 128),Z7491,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z593,(R (R Z5240 u96 96) u112 112),Z593,Z593⟩,⟨Z1464,Z5824,Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z6733 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R Z7825 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R Z5410 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z6048,Z1738,Z1738⟩,⟨(R Z2661 u116 116),(R Z6932 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4812,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,Z5561,Z1103,Z1103⟩,⟨Z1925,(R Z6332 u16 16),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,(R Z4980 u96 96),Z480,Z480⟩,⟨Z1328,Z5686,Z1328,Z1328⟩,⟨Z2171,Z6558,Z2171,Z2171⟩,⟨Z3328,(R Z7559 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z638 79),(R Z5297 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 Z1545 126),(R (R Z5852 u112 112) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2440 79),Z6808,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3570⟩,⟨⟨(R u84 Z894 84),(R Z5434 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z6110 u16 16),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6961,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R Z5479 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6204,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 Z2815 126),(R Z7077 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,Z4855,Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z5598 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨(R u121 Z3060 121),Z7335,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z523,(R (R Z5040 u112 112) u124 124),Z523,Z523⟩,⟨Z1377,Z5749,Z1377,Z1377⟩,⟨(R u108 Z2270 108),Z6620,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩,⟨⟨Z695,(R Z5341 u96 96),Z695,Z695⟩,⟨(R u64 Z1615 64),Z5980,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2556,(R Z6883 u116 116),Z2556,Z2556⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5505,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1846 108),Z6252,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2907 120),Z7210,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z387,(R Z4892 u124 124),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5620 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2043,Z6460,Z2043,Z2043⟩,⟨(R u126 Z3209 126),(R (R Z7451 u16 16) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z575,Z5214,Z575,Z575⟩,⟨Z1404,Z5795,Z1404,Z1404⟩,⟨Z2323,Z6672,Z2323,Z2323⟩,⟨Z3456,(R Z7768 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5378,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1704 65),Z6020,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6900,Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5531,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1894,(R Z6308 u16 16),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z7243,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R Z4953 u96 96),Z453,Z453⟩,⟨Z1302,(R Z5642 u96 96),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6522,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7504,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z618,(R Z5246 u96 96),Z618,Z618⟩,⟨Z1479,(R Z5830 u124 124),Z1479,Z1479⟩,⟨(R Z2396 u112 112),Z6771,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3530,(R Z7835 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R Z5418 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨Z2665,(R Z6936 u16 16),Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨Z182,Z4825,Z182,Z182⟩,⟨Z1108,(R Z5568 u112 112),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6344 u16 16) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7281 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,(R Z4985 u96 96),Z484,Z484⟩,⟨Z1339,(R Z5696 u124 124),Z1339,Z1339⟩,⟨Z2180,Z6570,Z2180,Z2180⟩,⟨Z3352,Z7589,Z3352,Z3352⟩⟩,⟨⟨Z652,Z5309,Z652,Z652⟩,⟨Z1554,Z5859,Z1554,Z1554⟩,⟨(R u64 Z2462 64),Z6818,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3591⟩,⟨⟨(R u84 Z902 84),(R Z5438 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,Z6130,Z1762,Z1762⟩,⟨Z2748,Z6993,Z2748,Z2748⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R Z5486 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,Z6212,Z1821,Z1821⟩,⟨Z2836,Z7132,Z2836,Z2836⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4867,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),(R (R Z5606 u96 96) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6414,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7386 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u79 Z531 79),Z5047,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1388,(R Z5766 u124 124),Z1388,Z1388⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),Z6632,(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩,⟨Z3427,(R Z7739 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z701,(R (R Z5345 u96 96) u112 112),Z701,Z701⟩,⟨(R u1 Z1666 1),Z5990,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6887,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4441 u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5512 u96 96),Z1023,Z1023⟩,⟨(R u108 Z1853 108),Z6268,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7222,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4924 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5626 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2068 120),Z6476,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u64 Z3220 64),(R Z7463 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u108 Z582 108),Z5223,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1413,(R (R Z5800 u112 112) u124 124),Z1413,Z1413⟩,⟨Z2339,Z6686,Z2339,Z2339⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z5395 u124 124),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4792 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5544 u112 112),Z1076,Z1076⟩,⟨Z1905,(R Z6316 u16 16),Z1905,Z1905⟩,⟨(R u121 Z2953 121),(R Z7255 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4964 u124 124),Z467,Z467⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5649 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z6532,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7513,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z625 u15 15),(R Z5270 u112 112),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1496,(R Z5837 u124 124),Z1496,Z1496⟩,⟨Z2404,(R Z6783 u16 16),Z2404,Z2404⟩,Z3547⟩,⟨⟨Z864,(R Z5424 u112 112),Z864,Z864⟩,⟨Z1750,Z6076,Z1750,Z1750⟩,⟨Z2680,(R Z6940 u16 16),Z2680,Z2680⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4831 u96 96) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,Z5576,Z1116,Z1116⟩,⟨Z1951,Z6356,Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R Z7292 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z488,(R Z5000 u124 124),Z488,Z488⟩,⟨Z1347,Z5713,Z1347,Z1347⟩,⟨(R Z2210 u44 44),Z6580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,Z7594,Z3359,Z3359⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5317,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u57 Z2515 57),Z6843,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596⟩,⟨⟨(R u84 Z906 84),(R Z5447 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z6172,Z1773,Z1773⟩,⟨Z2764,Z7017,Z2764,Z2764⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R (R Z5492 u112 112) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,(R Z6226 u116 116),Z1828,Z1828⟩,⟨Z2840,Z7182,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),Z4871,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5610 u96 96) u112 112),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6428,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R Z7416 u16 16),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z543 u67 67),Z5053,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1392,(R Z5773 u112 112),Z1392,Z1392⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),(R Z6648 u116 116),(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩,⟨Z3439,(R Z7746 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5351 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z6891,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4545 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5516 u96 96),Z1044,Z1044⟩,⟨(R u108 Z1862 108),(R Z6288 u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7231,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4935 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5632 u96 96) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,(R (R Z7472 u16 16) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z589,(R Z5233 u124 124),Z589,Z589⟩,⟨(R u84 Z1434 84),(R Z5812 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2346,(R Z6712 u116 116),Z2346,Z2346⟩,⟨Z3501,Z7818,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z5402 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1730,Z6040,Z1730,Z1730⟩,⟨Z2656,(R Z6917 u16 16),Z2656,Z2656⟩,Z3715⟩⟩,⟨⟨⟨Z152,Z4799,Z152,Z152⟩,⟨Z1088,(R Z5557 u124 124),Z1088,Z1088⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6324 u16 16),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4971,Z473,Z473⟩,⟨Z1319,(R Z5670 u124 124),Z1319,Z1319⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6542,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨Z631,Z5286,Z631,Z631⟩,⟨(R u126 Z1533 126),(R Z5843 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2415,(R Z6788 u16 16),Z2415,Z2415⟩,Z3564⟩,⟨⟨(R Z887 u20 20),(R Z5429 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨(R (R Z2692 u20 20) u56 56),Z6947,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3776⟩⟩,⟨⟨⟨Z247,(R (R Z4836 u96 96) u124 124),Z247,Z247⟩,⟨Z1123,(R Z5582 u124 124),Z1123,Z1123⟩,⟨Z1957,Z6364,Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z7297 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z492,Z5015,Z492,Z492⟩,⟨Z1360,Z5731,Z1360,Z1360⟩,⟨(R u108 Z2217 108),(R Z6594 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3378,Z7612,Z3378,Z3378⟩⟩,⟨⟨Z683,Z5321,Z683,Z683⟩,⟨(R Z1578 u15 15),Z5964,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2538 121),(R Z6854 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨Z910,(R Z5462 u124 124),Z910,Z910⟩,⟨Z1791,Z6184,Z1791,Z1791⟩,⟨Z2770,(R Z7066 u116 116),Z2770,Z2770⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5473,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6196,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7073 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z290,Z4851,Z290,Z290⟩,⟨Z1128,(R Z5592 u96 96),Z1128,Z1128⟩,⟨Z1966,Z6392,Z1966,Z1966⟩,⟨(R u121 Z3057 121),(R (R Z7305 u16 16) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5034 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1370,(R Z5741 u124 124),Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6608,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3386,Z7645,Z3386,Z3386⟩⟩,⟨⟨Z691,(R Z5333 u112 112),Z691,Z691⟩,⟨(R u79 Z1598 79),Z5974,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2548 121),(R Z6867 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u84 Z1013 84),(R Z5501 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1839 u44 44),Z6240,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2856 120),(R Z7201 u16 16),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4882,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5616 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z6450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),(R Z7446 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z560,(R Z5206 u124 124),Z560,Z560⟩,⟨Z1398,Z5790,Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6666 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z7758,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5371 u124 124),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1700 65),Z6008,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2616,Z6896,Z2616,Z2616⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4771 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z5524,Z1058,Z1058⟩,⟨Z1885,(R Z6300 u16 16),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z7240,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨Z1288,(R Z5638 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3261 u128 128),Z7501,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z599,(R Z5242 u96 96),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5826 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6738,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7826,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R Z5413 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z6054,Z1739,Z1739⟩,⟨(R Z2662 u116 116),(R Z6933 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4813 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1104,Z5562,Z1104,Z1104⟩,⟨Z1928,(R Z6338 u16 16),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z7277,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,(R Z4981 u96 96),Z481,Z481⟩,⟨Z1336,(R Z5687 u112 112),Z1336,Z1336⟩,⟨(R u108 Z2173 108),Z6560,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3333,Z7568,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z641 79),(R Z5301 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1546 126),(R Z5855 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2443 79),Z6811,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3572⟩,⟨⟨Z897,(R Z5435 u96 96),Z897,Z897⟩,⟨Z1759,(R Z6112 u16 16),Z1759,Z1759⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6969 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),Z5480,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6206,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2816 126),Z7097,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4857 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),(R (R Z5601 u96 96) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨(R Z3069 u124 124),(R Z7341 u116 116),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u79 Z525 79),(R Z5041 u112 112),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1378,(R Z5752 u124 124),Z1378,Z1378⟩,⟨(R u108 Z2272 108),(R Z6622 u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3422,Z7667,Z3422,Z3422⟩⟩,⟨⟨Z696,(R Z5342 u96 96),Z696,Z696⟩,⟨(R (R Z1627 u16 16) u30 30),Z5984,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4197,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5508 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1848,Z6256,Z1848,Z1848⟩,⟨(R u120 Z2908 120),Z7214,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4896 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5621 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u56 56),Z6464,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7454 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u108 Z576 108),(R Z5220 u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1406,(R Z5796 u112 112),Z1406,Z1406⟩,⟨Z2330,Z6680,Z2330,Z2330⟩,⟨Z3458,Z7769,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5380 u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1706,(R Z6022 u116 116),Z1706,Z1706⟩,⟨Z2629,(R Z6902 u16 16),Z2629,Z2629⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4785,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5534,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1897,(R Z6310 u16 16),Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z7246 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,Z4956,Z456,Z456⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5643 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6524,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7505,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z620 u15 15),Z5260,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1481,Z5831,Z1481,Z1481⟩,⟨Z2401,(R Z6779 u16 16),Z2401,Z2401⟩,⟨Z3531,Z7836,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),Z5420,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6062,Z1744,Z1744⟩,⟨Z2668,(R Z6937 u16 16),Z2668,Z2668⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4826 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1110,(R (R Z5570 u112 112) u124 124),Z1110,Z1110⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6346 u16 16),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7282,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z4987 u96 96),Z485,Z485⟩,⟨Z1340,Z5697,Z1340,Z1340⟩,⟨Z2187,Z6572,Z2187,Z2187⟩,⟨Z3353,Z7590,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z5312 u124 124),Z657,Z657⟩,⟨Z1557,(R Z5862 u124 124),Z1557,Z1557⟩,⟨Z2507,Z6819,Z2507,Z2507⟩,Z3593⟩,⟨⟨(R u84 Z903 84),(R Z5439 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,Z6132,Z1763,Z1763⟩,⟨Z2757,Z6994,Z2757,Z2757⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),Z5487,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z6214,Z1822,Z1822⟩,⟨Z2837,Z7137,Z2837,Z2837⟩⟩,⟨⟨(R Z298 u69 69),Z4868,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1146 7),(R Z5607 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7401 u16 16),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u79 Z532 79),(R Z5049 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1389,(R Z5768 u112 112),Z1389,Z1389⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6636,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3428,Z7741,Z3428,Z3428⟩⟩,⟨⟨Z702,(R Z5346 u96 96),Z702,Z702⟩,⟨(R u1 Z1672 1),Z5992,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6888,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4443 u96 96) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R Z5513 u96 96),Z1027,Z1027⟩,⟨(R u108 Z1855 108),Z6272,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7225 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4927,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5628 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6484,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u64 Z3221 64),(R (R Z7466 u16 16) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u108 Z585 108),Z5224,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1422 84),(R Z5805 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,⟨Z3495,(R Z7801 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z5397 u112 112),Z811,Z811⟩,⟨Z1724,Z6032,Z1724,Z1724⟩,⟨Z2637,Z6912,Z2637,Z2637⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5549 u124 124),Z1077,Z1077⟩,⟨Z1914,(R Z6318 u16 16),Z1914,Z1914⟩,⟨(R u121 Z2954 121),Z7256,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z469,Z4965,Z469,Z469⟩,⟨Z1315,(R (R Z5652 u96 96) u124 124),Z1315,Z1315⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z3317,Z7515,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z626 79),Z5273,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1497,(R Z5839 u112 112),Z1497,Z1497⟩,⟨Z2407,(R Z6785 u16 16),Z2407,Z2407⟩,Z3550⟩,⟨⟨Z882,Z5425,Z882,Z882⟩,⟨Z1751,Z6080,Z1751,Z1751⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6941 u16 16),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4832 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z5577,Z1118,Z1118⟩,⟨Z1952,Z6358,Z1952,Z1952⟩,⟨(R u57 Z3021 57),(R Z7293 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z489,Z5008,Z489,Z489⟩,⟨Z1349,(R Z5715 u124 124),Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z6584,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R Z7595 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5318,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,Z5956,Z1566,Z1566⟩,⟨(R u57 Z2516 57),(R Z6846 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3608⟩,⟨⟨Z907,Z5453,Z907,Z907⟩,⟨Z1787,(R Z6174 u16 16),Z1787,Z1787⟩,⟨Z2766,(R Z7020 u116 116),Z2766,Z2766⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z5493 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,(R Z6228 u116 116),Z1830,Z1830⟩,⟨(R Z2848 u56 56),(R Z7192 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4874 u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1203 u20 20),(R Z5611 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z6440,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z7427 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,(R Z5195 u96 96),Z546,Z546⟩,⟨Z1393,Z5775,Z1393,Z1393⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3441,Z7749,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5356 u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1692 65),Z6000,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6892,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4667 u112 112) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5517 u96 96),Z1047,Z1047⟩,⟨(R Z1867 u116 116),Z6292,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4936,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5633 u96 96) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6496,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3256,(R Z7473 u16 16),Z3256,Z3256⟩⟩,⟨⟨(R u108 Z590 108),(R Z5236 u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5816 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2347,Z6713,Z2347,Z2347⟩,⟨Z3503,Z7820,Z3503,Z3503⟩⟩,⟨⟨Z833,Z5404,Z833,Z833⟩,⟨Z1734,(R Z6042 u16 16),Z1734,Z1734⟩,⟨Z2658,Z6920,Z2658,Z2658⟩,Z3716⟩⟩,⟨⟨⟨Z159,(R Z4800 u96 96),Z159,Z159⟩,⟨(R (R Z1098 u30 30) u54 54),Z5558,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),(R Z6326 u16 16),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2958 121),Z7271,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,(R Z4972 u112 112),Z476,Z476⟩,⟨Z1320,(R Z5673 u112 112),Z1320,Z1320⟩,⟨(R (R Z2161 u46 46) u58 58),Z6544,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3325,Z7543,Z3325,Z3325⟩⟩,⟨⟨Z632,(R Z5290 u124 124),Z632,Z632⟩,⟨(R u126 Z1535 126),(R (R Z5845 u112 112) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2425 u15 15),(R (R Z6791 u16 16) u116 116),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3566⟩,⟨⟨(R Z888 u20 20),Z5430,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,(R Z6094 u116 116),Z1755,Z1755⟩,⟨Z2719,Z6952,Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨Z267,(R Z4837 u96 96),Z267,Z267⟩,⟨Z1124,Z5583,Z1124,Z1124⟩,⟨Z1959,Z6368,Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R Z7298 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨Z1361,(R Z5734 u112 112),Z1361,Z1361⟩,⟨(R u108 Z2219 108),(R Z6596 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3380,(R Z7621 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z685,(R Z5325 u124 124),Z685,Z685⟩,⟨(R Z1579 u15 15),Z5966,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨Z915,Z5463,Z915,Z915⟩,⟨Z1793,Z6188,Z1793,Z1793⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7068 u16 16),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5474 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6200,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7075 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z291,(R Z4852 u112 112),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5594 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,(R Z6394 u116 116),Z1971,Z1971⟩,⟨(R u121 Z3058 121),Z7312,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5036 u112 112),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1372,(R Z5745 u124 124),Z1372,Z1372⟩,⟨(R u108 Z2225 108),Z6610,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3388,Z7647,Z3388,Z3388⟩⟩,⟨⟨Z692,Z5335,Z692,Z692⟩,⟨(R (R Z1601 u87 87) u96 96),Z5976,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 Z2550 121),Z6868,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z5502,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1842 u44 44),Z6244,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2862,Z7208,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4887 u112 112) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5617 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,Z6452,Z2030,Z2030⟩,⟨(R u126 Z3207 126),(R Z7447 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z5208,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1400,Z5792,Z1400,Z1400⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6668 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,(R Z7761 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5375 u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1701 65),Z6012,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6898,Z2619,Z2619⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z5528,Z1067,Z1067⟩,⟨Z1888,(R Z6304 u16 16),Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z7241,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4950 u124 124),Z440,Z440⟩,⟨Z1290,(R Z5639 u96 96),Z1290,Z1290⟩,⟨(R u121 Z2119 121),Z6512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3263,Z7502,Z3263,Z3263⟩⟩,⟨⟨Z605,(R Z5243 u96 96),Z605,Z605⟩,⟨(R (R Z1470 u30 30) u61 61),Z5827,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6749 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7831,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),Z5414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z6056,Z1740,Z1740⟩,⟨(R Z2663 u116 116),(R Z6934 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4815,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R Z5564 u124 124),Z1105,Z1105⟩,⟨Z1931,(R Z6340 u16 16),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,(R Z4982 u96 96),Z482,Z482⟩,⟨Z1337,(R Z5689 u112 112),Z1337,Z1337⟩,⟨(R u108 Z2175 108),(R Z6562 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3337,Z7578,Z3337,Z3337⟩⟩,⟨⟨Z644,(R Z5305 u124 124),Z644,Z644⟩,⟨(R Z1547 u96 96),Z5856,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u79 Z2446 79),(R Z6816 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3574⟩,⟨⟨Z899,(R (R Z5436 u96 96) u112 112),Z899,Z899⟩,⟨Z1760,Z6124,Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),Z6974,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R Z5481 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z6208,Z1818,Z1818⟩,⟨(R u126 Z2818 126),Z7129,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4862,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),(R Z5602 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R u64 Z3078 64),(R Z7368 u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u79 Z526 79),Z5043,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1379,(R Z5759 u124 124),Z1379,Z1379⟩,⟨(R u108 Z2277 108),Z6626,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3424,Z7668,Z3424,Z3424⟩⟩,⟨⟨Z699,(R Z5343 u96 96),Z699,Z699⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4201 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5510 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z1849 108),Z6260,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2914 120),Z7216,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4899 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5623 u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u56 56),Z6468,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3211,(R Z7461 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z580,Z5221,Z580,Z580⟩,⟨Z1407,(R Z5797 u112 112),Z1407,Z1407⟩,⟨Z2332,(R Z6682 u116 116),Z2332,Z2332⟩,⟨Z3486,(R Z7774 u116 116),Z3486,Z3486⟩⟩,⟨⟨(R u79 Z754 79),Z5385,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z6024 u116 116),Z1712,Z1712⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,Z3696⟩⟩,⟨⟨⟨Z87,(R Z4786 u96 96),Z87,Z87⟩,⟨(R Z1074 u69 69),Z5538,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1902,(R Z6312 u16 16),Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z7247,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z4961,Z459,Z459⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5645 u96 96) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6526 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7506,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z5261 u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1487,(R Z5833 u124 124),Z1487,Z1487⟩,⟨Z2402,(R Z6781 u16 16),Z2402,Z2402⟩,⟨Z3534,(R Z7842 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),Z5422,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6068,Z1746,Z1746⟩,⟨Z2669,(R Z6938 u16 16),Z2669,Z2669⟩,Z3741⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4827 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,(R Z5571 u112 112),Z1113,Z1113⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6348 u16 16),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,(R (R Z4989 u96 96) u124 124),Z486,Z486⟩,⟨Z1341,Z5701,Z1341,Z1341⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨Z3355,Z7591,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5314 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1558,(R Z5864 u124 124),Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z6840,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨(R u84 Z904 84),(R (R Z5441 u96 96) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1764,Z6136,Z1764,Z1764⟩,⟨Z2758,Z6995,Z2758,Z2758⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R Z5489 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1824,Z6216,Z1824,Z1824⟩,⟨Z2838,Z7147,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),(R Z4869 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5608 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7411 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z535,Z5050,Z535,Z535⟩,⟨Z1390,(R Z5770 u112 112),Z1390,Z1390⟩,⟨(R (R u108 Z2292 108) u124 124),Z6644,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3430,Z7742,Z3430,Z3430⟩⟩,⟨⟨Z703,(R Z5348 u96 96),Z703,Z703⟩,⟨(R u1 Z1677 1),Z5994,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6889,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4461 u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R (R Z5514 u96 96) u112 112),Z1028,Z1028⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,⟨(R (R u120 Z2928 120) u128 128),Z7227,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4930 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5630 u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z6488 u116 116),Z2083,Z2083⟩,⟨Z3231,(R Z7468 u16 16),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z587 108),Z5227,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1423,Z5806,Z1423,Z1423⟩,⟨Z2344,(R Z6704 u116 116),Z2344,Z2344⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z5399 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6034,Z1726,Z1726⟩,⟨Z2651,(R Z6915 u116 116),Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5551,Z1079,Z1079⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6320 u16 16),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7263 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,(R Z4966 u96 96),Z470,Z470⟩,⟨Z1316,Z5655,Z1316,Z1316⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨Z3318,Z7516,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z628 79),(R Z5275 u124 124),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1498,(R (R Z5841 u112 112) u124 124),Z1498,Z1498⟩,⟨Z2412,(R Z6786 u16 16),Z2412,Z2412⟩,Z3551⟩,⟨⟨Z883,Z5426,Z883,Z883⟩,⟨Z1752,Z6084,Z1752,Z1752⟩,⟨(R Z2690 u20 20),(R Z6943 u16 16),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4833 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5579 u124 124),Z1119,Z1119⟩,⟨Z1954,Z6360,Z1954,Z1954⟩,⟨(R u57 Z3022 57),(R Z7294 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z490,(R Z5010 u124 124),Z490,Z490⟩,⟨Z1355,(R Z5723 u124 124),Z1355,Z1355⟩,⟨(R Z2213 u44 44),Z6590,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,Z7596,Z3373,Z3373⟩⟩,⟨⟨Z679,Z5319,Z679,Z679⟩,⟨Z1571,Z5958,Z1571,Z1571⟩,⟨(R u57 Z2518 57),Z6848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩,⟨⟨Z908,Z5456,Z908,Z908⟩,⟨Z1788,(R Z6176 u16 16),Z1788,Z1788⟩,⟨Z2767,(R Z7036 u116 116),Z2767,Z2767⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z5497 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z6230,Z1831,Z1831⟩,⟨(R Z2850 u56 56),(R Z7194 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5612 u96 96),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),(R Z6442 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3199 126),(R Z7436 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z548,Z5200,Z548,Z548⟩,⟨Z1394,(R Z5777 u124 124),Z1394,Z1394⟩,⟨Z2308,Z6654,Z2308,Z2308⟩,⟨Z3443,(R Z7752 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5361 u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6893,Z2611,Z2611⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4744 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5519 u96 96) u124 124),Z1049,Z1049⟩,⟨Z1871,(R Z6294 u16 16),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7233,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4939 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5634 u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6500,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3258 u128 128),(R Z7474 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u108 Z591 108),(R Z5237 u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1447,(R Z5817 u112 112),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z6716 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7821 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z5406 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z6044 u16 16),Z1735,Z1735⟩,⟨Z2659,Z6924,Z2659,Z2659⟩,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4806 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5559 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6328 u16 16),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2959 121),Z7272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,Z4975,Z478,Z478⟩,⟨Z1322,Z5683,Z1322,Z1322⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6548,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z7547,Z3326,Z3326⟩⟩,⟨⟨Z635,(R Z5294 u112 112),Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R Z5848 u112 112) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u15 15),Z6794,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3568⟩,⟨⟨(R u84 Z891 84),(R Z5432 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6100,Z1756,Z1756⟩,⟨Z2735,Z6953,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨Z268,Z4838,Z268,Z268⟩,⟨Z1125,(R Z5586 u124 124),Z1125,Z1125⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R Z7299 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,Z5017,Z503,Z503⟩,⟨Z1363,(R (R Z5736 u112 112) u124 124),Z1363,Z1363⟩,⟨(R u108 Z2220 108),Z6600,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3382,Z7622,Z3382,Z3382⟩⟩,⟨⟨Z686,Z5326,Z686,Z686⟩,⟨(R u79 Z1591 79),Z5968,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨Z917,(R Z5466 u112 112),Z917,Z917⟩,⟨Z1794,Z6190,Z1794,Z1794⟩,⟨(R u126 Z2803 126),(R Z7069 u16 16),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z5476,Z943,Z943⟩,⟨(R Z1815 u67 67),Z6202,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7076 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z292,Z4853,Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5596 u96 96) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z6400,Z1972,Z1972⟩,⟨(R u121 Z3059 121),Z7322,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,(R Z5038 u112 112),Z522,Z522⟩,⟨Z1375,(R Z5748 u124 124),Z1375,Z1375⟩,⟨Z2241,Z6618,Z2241,Z2241⟩,⟨Z3390,(R Z7650 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z693,(R Z5338 u124 124),Z693,Z693⟩,⟨Z1611,Z5978,Z1611,Z1611⟩,⟨(R u121 Z2551 121),(R Z6876 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5504 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1845,Z6248,Z1845,Z1845⟩,⟨(R (R Z2877 u87 87) u103 103),Z7209,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4888 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5618 u96 96) u112 112),Z1235,Z1235⟩,⟨Z2041,Z6456,Z2041,Z2041⟩,⟨(R u126 Z3208 126),(R Z7448 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z573,(R Z5209 u96 96),Z573,Z573⟩,⟨Z1401,(R Z5794 u124 124),Z1401,Z1401⟩,⟨(R (R Z2320 u46 46) u61 61),Z6670,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z7762,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5376,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1703 65),Z6018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6899 u116 116),Z2620,Z2620⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4782 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5530 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1893,(R Z6306 u16 16),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7242,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z452,Z4951,Z452,Z452⟩,⟨Z1291,(R (R Z5641 u96 96) u124 124),Z1291,Z1291⟩,⟨(R u121 Z2121 121),Z6516,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7503,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z609,(R (R Z5245 u96 96) u124 124),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5828,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z6764 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7834,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z851 65),(R Z5417 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6058,Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R Z6935 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4824 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,Z5565,Z1107,Z1107⟩,⟨Z1937,(R (R Z6342 u16 16) u116 116),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z7280,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,(R (R Z4984 u96 96) u112 112),Z483,Z483⟩,⟨Z1338,(R (R Z5691 u112 112) u124 124),Z1338,Z1338⟩,⟨(R u108 Z2177 108),(R Z6564 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3351,Z7588,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u69 69),(R Z5308 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,(R Z5858 u124 124),Z1553,Z1553⟩,⟨(R (R Z2448 u103 103) u112 112),Z6817,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3589⟩,⟨⟨(R u84 Z901 84),(R Z5437 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨(R Z2745 u61 61),Z6976,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5483,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1819,Z6210,Z1819,Z1819⟩,⟨Z2825,Z7131,Z2825,Z2825⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4866 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),(R Z5604 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R (R Z3095 u44 44) u58 58),Z7372,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z529,(R Z5045 u124 124),Z529,Z529⟩,⟨Z1384,Z5760,Z1384,Z1384⟩,⟨(R u108 Z2283 108),Z6628,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3425,Z7690,Z3425,Z3425⟩⟩,⟨⟨Z700,(R Z5344 u96 96),Z700,Z700⟩,⟨(R u1 Z1663 1),Z5988,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6886 u16 16),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4367,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5511 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1851,Z6264,Z1851,Z1851⟩,⟨(R u120 Z2920 120),Z7217,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4903 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R Z5625 u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2055 u56 56),Z6472,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3219 64),(R Z7462 u16 16),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z5222 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1410,(R Z5798 u112 112),Z1410,Z1410⟩,⟨Z2336,(R Z6684 u116 116),Z2336,Z2336⟩,⟨Z3489,(R Z7780 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z785 79),(R Z5388 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1715,Z6028,Z1715,Z1715⟩,⟨Z2634,Z6910,Z2634,Z2634⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4788,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5540 u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1903,(R Z6314 u16 16),Z1903,Z1903⟩,⟨(R u121 Z2952 121),Z7252,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,Z4962,Z462,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5648 u96 96) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6528 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z623 u15 15),(R Z5266 u124 124),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1495,Z5834,Z1495,Z1495⟩,⟨Z2403,(R Z6782 u16 16),Z2403,Z2403⟩,Z3545⟩,⟨⟨Z859,Z5423,Z859,Z859⟩,⟨Z1749,Z6074,Z1749,Z1749⟩,⟨Z2674,(R Z6939 u16 16),Z2674,Z2674⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4829 u96 96),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1114,(R Z5575 u124 124),Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z6354,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,Z7286,Z3018,Z3018⟩⟩,⟨⟨Z487,(R Z4990 u96 96),Z487,Z487⟩,⟨Z1346,(R Z5703 u124 124),Z1346,Z1346⟩,⟨Z2207,Z6576,Z2207,Z2207⟩,⟨Z3357,Z7592,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5316,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1560,(R Z5871 u124 124),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨(R u84 Z905 84),(R Z5442 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,Z6160,Z1765,Z1765⟩,⟨Z2761,Z6996,Z2761,Z2761⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5490 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,Z6224,Z1825,Z1825⟩,⟨Z2839,Z7158,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),Z4870,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5609 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7413 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5052 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1391,(R (R Z5772 u112 112) u124 124),Z1391,Z1391⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),(R Z6646 u116 116),(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩,⟨⟨Z704,(R (R Z5350 u96 96) u124 124),Z704,Z704⟩,⟨(R u1 Z1678 1),Z5996,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u116 116),Z6890,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4463 u96 96) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5515 u96 96),Z1032,Z1032⟩,⟨(R u108 Z1859 108),Z6284,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7230,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4933,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5631 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6492,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3254,(R Z7469 u16 16),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z588 108),Z5231,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1428 84),(R Z5809 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2345,Z6708,Z2345,Z2345⟩,⟨Z3500,(R Z7810 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5401 u112 112) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6036,Z1729,Z1729⟩,⟨Z2655,Z6916,Z2655,Z2655⟩,Z3713⟩⟩,⟨⟨⟨Z141,Z4798,Z141,Z141⟩,⟨Z1082,(R Z5552 u112 112),Z1082,Z1082⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6322 u16 16),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4968,Z472,Z472⟩,⟨Z1317,(R Z5661 u124 124),Z1317,Z1317⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6538,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z7525,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z629 79),(R Z5283 u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1499,(R Z5842 u112 112),Z1499,Z1499⟩,⟨Z2413,(R Z6787 u16 16),Z2413,Z2413⟩,Z3563⟩,⟨⟨Z884,Z5427,Z884,Z884⟩,⟨Z1753,Z6090,Z1753,Z1753⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6944 u16 16) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4834 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z5580,Z1121,Z1121⟩,⟨Z1956,Z6362,Z1956,Z1956⟩,⟨(R u57 Z3030 57),(R Z7296 u16 16),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z5011,Z491,Z491⟩,⟨Z1358,(R Z5730 u124 124),Z1358,Z1358⟩,⟨(R Z2214 u44 44),Z6592,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3375,(R Z7603 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z5320 u112 112),Z680,Z680⟩,⟨(R Z1574 u15 15),Z5962,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2535 121),Z6849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨Z909,Z5458,Z909,Z909⟩,⟨Z1790,Z6182,Z1790,Z1790⟩,⟨Z2769,(R Z7038 u16 16),Z2769,Z2769⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z5498,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1834,Z6232,Z1834,Z1834⟩,⟨(R u120 Z2852 120),(R Z7196 u16 16),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4876 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5613 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),(R Z6444 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),(R Z7437 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z549,(R Z5201 u112 112),Z549,Z549⟩,⟨Z1395,(R Z5781 u124 124),Z1395,Z1395⟩,⟨Z2310,Z6656,Z2310,Z2310⟩,⟨Z3445,Z7753,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5366 u112 112),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1695 65),Z6004,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6894,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,(R Z5520 u96 96),Z1054,Z1054⟩,⟨Z1876,(R Z6296 u16 16),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z7236 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6502,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3259 u128 128),(R (R Z7481 u16 16) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u108 Z592 108),(R Z5239 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1461,(R (R Z5821 u112 112) u124 124),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6721,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,Z7822,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z5408,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R Z2660 u116 116),(R Z6930 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨Z163,(R Z4811 u124 124),Z163,Z163⟩,⟨(R (R Z1102 u30 30) u54 54),Z5560,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z6330 u16 16),Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z7273,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,(R Z4977 u124 124),Z479,Z479⟩,⟨Z1326,(R Z5685 u124 124),Z1326,Z1326⟩,⟨(R u108 Z2166 108),Z6550,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3327,(R Z7550 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5296 u112 112) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u126 Z1544 126),(R Z5849 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2439,Z6796,Z2439,Z2439⟩,Z3569⟩,⟨⟨(R u84 Z892 84),(R Z5433 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z6108,Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6957 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨Z269,(R Z4842 u112 112),Z269,Z269⟩,⟨Z1126,(R Z5589 u96 96),Z1126,Z1126⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,⟨(R u121 Z3055 121),(R Z7300 u16 16),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z5019 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,(R Z5737 u112 112),Z1364,Z1364⟩,⟨(R u108 Z2222 108),Z6602,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3384,(R Z7625 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z689,(R Z5327 u96 96),Z689,Z689⟩,⟨Z1592,(R Z5970 u16 16),Z1592,Z1592⟩,⟨(R u121 Z2544 121),(R Z6861 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨(R Z938 u20 20),Z5469,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1799,Z6192,Z1799,Z1799⟩,⟨(R u126 Z2806 126),(R Z7071 u16 16),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33236 ok33236)
