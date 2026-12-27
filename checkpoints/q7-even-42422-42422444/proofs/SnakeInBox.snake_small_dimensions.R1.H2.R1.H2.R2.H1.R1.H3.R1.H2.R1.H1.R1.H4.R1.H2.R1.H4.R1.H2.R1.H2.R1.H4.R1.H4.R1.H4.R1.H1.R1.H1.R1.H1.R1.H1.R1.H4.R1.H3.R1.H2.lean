import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s23386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937272333533268) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 704564) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 8191246162823429537812) (lf 50033081294923) (lf 50033081294923)) (lf 15638077617)) (node (node (lf 1155085) (lf 819740897712603164) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 936849888569327652) (lf 14027432137) (lf 14027432137)) (lf 3326223)) (node (node (lf 1812127763) (lf 100059182432296) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 981901275053113428) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869853) (lf 8781541996272953114686) (lf 6241869853) (lf 6241869853)) (lf 3162439)) (node (node (lf 828746454143238280) (lf 819749698234925100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047604256) (lf 8560036922513145774088) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143297191) (lf 83571943735320))) (node (node (node (lf 1204363) (lf 1053967666459263076) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 918834384642506806) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 828753600967917590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763)) (node (node (lf 7526974222789667537028) (lf 1026906483658752028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 14630469696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820741) (lf 1071957877524906022) (lf 6241820741) (lf 6241820741)) (lf 3277083)) (node (node (lf 83417800140907063963435012) (lf 900822184887795752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387172460461703188) (lf 125352379449430) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376005665) (lf 8781695136252470034526) (lf 6376005665) (lf 6376005665)) (lf 3391829)) (node (node (lf 120409073901723) (lf 112161729380396) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 8560226073697495678984) (lf 55531042054213) (lf 55531042054213)) (lf 66527500509225) (lf 954848891969896476))) (node (node (node (lf 4630683653) (lf 774702706844860440) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 8412670160794827784246) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260748) (lf 7010483408616565243930) (lf 114362968260748) (lf 114362968260748)) (lf 1007707)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 13422477384) (lf 96768634470564) (lf 96768634470564)) (node (lf 712777) (lf 891813893100847152) (lf 712777) (lf 712777)) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515702) (lf 15301804132) (lf 1515702) (lf 1515702)) (lf 1876069) (lf 3359083)) (node (node (lf 88521223397525) (lf 11543707692) (lf 88521223397525) (lf 88521223397525)) (node (lf 927851487757353094) (lf 828753600296828940) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407411962059) (lf 9329115176))) (node (node (node (lf 79791760533807327459983364) (lf 954846689658306584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 900822184887844922) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 1044936279357980704) (lf 14027448519) (lf 14027448519)) (lf 3383707)) (node (node (lf 5436088337) (lf 119857237147676) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 112158239801420) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961290) (lf 127555697705028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440955)) (node (node (lf 1677910025) (lf 1053967664244621352) (lf 1677910025) (lf 1677910025)) (node (lf 102816283967642) (lf 828744803935240200) (lf 102816283967642) (lf 102816283967642)) (lf 15571132580) (lf 3424633)) (node (node (lf 6375596059) (lf 13422362676) (lf 6375596059) (lf 6375596059)) (node (lf 7047028805) (lf 6125039689778361270292) (lf 7047028805) (lf 7047028805)) (lf 16040943847) (lf 954863185889493046)))) (node (node (node (node (lf 286739) (lf 1053958870097805396) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 125352379449396) (lf 88521357631641) (lf 88521357631641)) (node (lf 99739700883462732043010058) (lf 8781587009179482718228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947)) (node (node (lf 81000834017446539126980612) (lf 981870486713860124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 954875276826345536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 7674737337554715590692) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277077)) (node (node (lf 14161191059) (lf 119852807651368) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1026937271326900308) (lf 3557187619) (lf 3557187619)) (node (lf 6241820749) (lf 1071965570347876420) (lf 6241820749) (lf 6241820749)) (lf 3293511)) (node (node (lf 50031738724379) (lf 102266124582956) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8560081958509419560968) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266164902) (lf 900803497418096664))) (node (node (node (lf 1597587) (lf 128651921129578) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 7822320307239519846454) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 8560054944608236683286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958565)) (node (node (lf 253969) (lf 7822239228152575868956) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 128650914381888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745106) (lf 8560199068592405823526) (lf 1745106) (lf 1745106)) (lf 3490077)) (node (node (lf 117108257235091) (lf 12482723880) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 15704342614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6913040483) (lf 3359067)) (node (node (lf 8043618172539944263818) (lf 8634031084182186917932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681115941660810297348) (lf 7010429357724455305228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108608659657) (lf 1026906486276390940))) (node (node (node (lf 10000375941) (lf 83570937200664) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1026920777310191670) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 6125057710773940551712) (lf 1695823) (lf 1695823)) (lf 893021)) (node (node (lf 1695903) (lf 112160655638556) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 1071953475719954480) (lf 8120885273) (lf 8120885273)) (lf 3244337)) (node (node (lf 100615582834835) (lf 1026937269984591912) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 720657312494387220) (lf 1531963) (lf 1531963)) (lf 59930430971941) (lf 3539307)) (node (node (lf 720662262378037388) (lf 12214255668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 909828289194442764) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946) (lf 109960223064116))) (node (node (node (lf 684626317392527492) (lf 954846691940007960) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 109963645616186) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 999887084515262496) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8634103159368411021388) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 1071965575314260038) (lf 122610245066955) (lf 122610245066955)) (lf 3375425)) (node (node (lf 2214797321) (lf 15435874344) (lf 2214797321) (lf 2214797321)) (node (lf 35738356211759) (lf 6493974564656153624584) (lf 35738356211759) (lf 35738356211759)) (lf 57731273252903) (lf 3219847)) (node (node (lf 10805829783) (lf 1053954470104891444) (lf 10805829783) (lf 10805829783)) (node (lf 5436416009) (lf 720657308803399700) (lf 5436416009) (lf 5436416009)) (lf 16040911023) (lf 116557292929088)))) (node (node (node (node (lf 1106053) (lf 9060679766) (lf 1106053) (lf 1106053)) (node (lf 88521290514584) (lf 128650914381876) (lf 88521290514584) (lf 88521290514584)) (node (lf 120410416455883) (lf 7305631311597431685142) (lf 120410416455883) (lf 120410416455883)) (lf 1007667)) (node (node (lf 95118293082253) (lf 10469310492) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 981901273039798336) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107619411) (lf 8560081975002093977638) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 14161240211) (lf 100059853537320) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1053958869091172436) (lf 12550856883) (lf 12550856883)) (node (lf 6376087639) (lf 1071971067906097220) (lf 6376087639) (lf 6376087639)) (lf 3244363)) (node (node (lf 85232590957989897410068490) (lf 7527172396562072010796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 936849886690279432) (lf 14161600707) (lf 14161600707)) (lf 57731273498697) (lf 1026904287253135384))) (node (node (node (lf 872488965) (lf 1138808) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1044936278686892054) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479)) (node (node (lf 1187979) (lf 100066027552796) (lf 1187979) (lf 1187979)) (node (lf 59926403915789) (lf 8633995070778330677320) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745044) (lf 855785095679164458) (lf 1745044) (lf 1745044)) (lf 3162407)) (node (node (lf 117108257235077) (lf 8053588008) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 126458467762266) (lf 135802505339063) (lf 135802505339063)) (lf 15772459235) (lf 3318163)) (node (node (lf 18143888236565) (lf 11543429164) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 828747003226963980) (lf 56630687899719) (lf 56630687899719)) (lf 1925227) (lf 9328558120))) (node (node (node (lf 188423) (lf 83570937298968) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 981884782378696758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 828753601639006240) (lf 7449747535) (lf 7449747535)) (lf 3195139)) (node (node (lf 1140957193) (lf 954848890963263516) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 13422755912) (lf 7449485359) (lf 7449485359)) (node (lf 8120868889) (lf 909831590682116158) (lf 8120868889) (lf 8120868889)) (lf 3424565)) (node (node (lf 819742003801809030) (lf 14227767336) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11585104749883086422042) (lf 101166210785318) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 107598678076773038304280612) (lf 3342703)) (node (node (lf 87971467526284) (lf 12482723892) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259987013) (lf 828744804740546580) (lf 57729259987013) (lf 57729259987013)) (lf 7315742797) (lf 119856096297012))) (node (node (node (lf 106507) (lf 1053925882802651160) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 8634031091878768312378) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 828753601907441700) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 14026940553) (lf 94562295316520) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 128656551526476) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 1044949475108126800) (lf 122060489244874) (lf 122060489244874)) (lf 3522881)) (node (node (lf 101715631349911) (lf 819749693805723692) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015844192430) (lf 828752500516749320) (lf 105015844192430) (lf 105015844192430)) (lf 128108608643271) (lf 3441021)) (node (node (lf 12819095707) (lf 981901273039798324) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147913) (lf 8191075026037589147668) (lf 128106595147913) (lf 128106595147913)) (lf 1958121) (lf 981894679258415176)))) (node (node (node (node (lf 1597573) (lf 1026940571136852058) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 837769592020877366) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 6125057705276382412822) (lf 129207314784459) (lf 129207314784459)) (lf 2023651)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 14227767360) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 909828290939273254) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 29139004497941) (lf 1053942375476805672) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 119854821228630) (lf 12550824083) (lf 12550824083)) (node (lf 122610177917086) (lf 8560289158177139441734) (lf 122610177917086) (lf 122610177917086)) (lf 3178833)) (node (node (lf 120407060603027) (lf 7822338316140471222316) (lf 120407060603027) (lf 120407060603027)) (node (lf 1017928978064261315) (lf 936823494653018120) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 57731273269289) (lf 85771235426332))) (node (node (node (lf 1409392645) (lf 83567179005976) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 8412634131997808754742) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939109294114947084) (lf 8560199059796312801302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781943)) (node (node (lf 1695889) (lf 85769960554524) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 8634031099575349706824) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 8781541985277836836906) (lf 52232641372183) (lf 52232641372183)) (lf 3162411)) (node (node (lf 954846693886673028) (lf 1035937872303685672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 1035953266674679908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007363) (lf 3424613)) (node (node (lf 10478164982626875818004) (lf 1026915281094344748) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848774) (lf 828750301761896460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288176133265261609034) (lf 119856096297000))) (node (node (node (lf 1237127) (lf 900803496411463704) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 891813892027105312) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 2214731785) (lf 85769960734748) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 116561923440716) (lf 4228243495) (lf 4228243495)) (node (lf 12691900401952093700120) (lf 1071961177267748926) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3359031)) (node (node (lf 13745439023113) (lf 1053962166686400552) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 828743704423596040) (lf 102816351084699) (lf 102816351084699)) (lf 128108474425509) (lf 3424627)) (node (node (lf 4228128799) (lf 524340) (lf 4228128799) (lf 4228128799)) (node (lf 7047028807) (lf 7010456383720266088468) (lf 7047028807) (lf 7047028807)) (lf 7315497005) (lf 128651921014836))) (node (node (node (lf 1155211) (lf 119856968712216) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 12482953274) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 7305703376888051138596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211535)) (node (node (lf 1204243) (lf 1026915279751708712) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1053958868151484500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999919527894007962) (lf 891817184522174526) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227973)) (node (node (lf 101715631349897) (lf 11543150636) (lf 101715631349897) (lf 101715631349897)) (node (lf 860289795624386718) (lf 6494001586253917896712) (lf 860289795624386718) (lf 860289795624386718)) (lf 135805324288199) (lf 3383707)) (node (node (lf 14966841503) (lf 116556286296116) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747592) (lf 8781442893991406600212) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1958065) (lf 112159514869836))))) (node (node (node (node (node (lf 286725) (lf 1026937272601968724) (lf 286725) (lf 286725)) (node (lf 4362346525) (lf 1053962166686400564) (lf 4362346525) (lf 4362346525)) (node (lf 58829174317131) (lf 8781541973183208931348) (lf 58829174317131) (lf 58829174317131)) (lf 1712305)) (node (node (lf 42334217805837) (lf 85766202261532) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 12483231802) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 999900283352629284) (lf 114912724066449) (lf 114912724066449)) (lf 3178773)) (node (node (lf 10134659219) (lf 112155286732840) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (node (lf 761941) (lf 8560289153779092930622) (lf 761941) (lf 761941)) (lf 3211591)) (node (node (lf 828750302635278472) (lf 100067101294636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 175926222913568) (lf 828759097586614280) (lf 175926222913568) (lf 175926222913568)) (lf 9076870068535266394310) (lf 83571943833624))) (node (node (node (lf 1335435) (lf 15301927012) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 100061330014262) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 6494019608349008805910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 85769960456220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 125352379449408) (lf 1417261) (lf 1417261)) (node (lf 6241820693) (lf 7453376409769309945894) (lf 6241820693) (lf 6241820693)) (lf 3375389)) (node (node (lf 83418980732527781374738436) (lf 954865381221548072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716796102272647188) (lf 15301640278) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 663585) (lf 3490133)) (node (node (lf 120409073868947) (lf 954857684774584364) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 5903624713299868942348) (lf 55531042086981) (lf 55531042086981)) (lf 13282128667113555558440) (lf 954848892238331932))) (node (node (node (lf 9463472261) (lf 83567179104280) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 954863184614424630) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 7453205266386399789082) (lf 114362968260748) (lf 114362968260748)) (lf 1007675)) (node (node (lf 1433735) (lf 7822338307344378200092) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 119860189937736) (lf 96768634470540) (lf 96768634470540)) (node (lf 991319) (lf 909828291610361904) (lf 991319) (lf 991319)) (lf 3522861)) (node (node (lf 84023517438318590189256710) (lf 112158239719464) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 128658296356966) (lf 12416630936) (lf 12416630936)) (lf 59930430972003) (lf 3391851)) (node (node (lf 88521223397517) (lf 954863182198259764) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486430125394151096454) (lf 855785093665898508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411765419) (lf 1138728))) (node (node (node (lf 79791760605864921497911300) (lf 8412670144302153367576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 12482773050) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 7305766425083811184672) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 5436219409) (lf 8634103132980131954716) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 13690912844) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357961242) (lf 936857586492899398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506491)) (node (node (lf 18143619751945) (lf 125352379449384) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 828747002958528520) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3449251)) (node (node (lf 4228112407) (lf 954875276826345524) (lf 4228112407) (lf 4228112407)) (node (lf 4899512329) (lf 6272613642368306118676) (lf 4899512329) (lf 4899512329)) (lf 16040943823) (lf 100064887242806)))) (node (node (node (node (lf 548883) (lf 1053958870366240852) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 15301640244) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291179273090748661770) (lf 8781650059574266019860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974899)) (node (node (lf 81000834017453136196747268) (lf 1026906483658653724) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 112158239719488) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 828755801064947750) (lf 1728595) (lf 1728595)) (lf 3293461)) (node (node (lf 10403111059) (lf 125351036878888) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (node (lf 6241820701) (lf 1044946171204288580) (lf 6241820701) (lf 6241820701)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 1053936877918748716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 855785093397463048) (lf 5570601027) (lf 5570601027)) (lf 9076870067985174806694) (lf 954846692946640920))) (node (node (node (lf 1597603) (lf 15704580202) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 900819986804178998) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 7453277321781414592534) (lf 1679437) (lf 1679437)) (lf 958549)) (node (node (lf 647185) (lf 8043600157037493141532) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 15704342592) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295908500) (lf 8781559997477323096102) (lf 14295908500) (lf 14295908500)) (lf 3522845)) (node (node (lf 117108525670547) (lf 116553870213160) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 983126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181475939) (lf 3391835)) (node (node (lf 8043618171440365453450) (lf 954857687056285740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 7453151215494289850380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257865) (lf 1053928083772227612))) (node (node (node (lf 11074117765) (lf 819738700836945944) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 1035927976699150390) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 6493992592248802672672) (lf 5436465227) (lf 5436465227)) (lf 1711434936395595868)) (node (node (lf 1695919) (lf 8043735265026314502172) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1035937873511891016) (lf 3288719403) (lf 3288719403)) (node (lf 696393) (lf 8781541988576371720240) (lf 696393) (lf 696393)) (lf 3309873)) (node (node (lf 6715326495144419672198) (lf 1035944469373550632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 936830094608564244) (lf 34638576050203) (lf 34638576050203)) (lf 57731139018789) (lf 3162479)) (node (node (lf 87971467575444) (lf 954865381221548084) (lf 87971467575444) (lf 87971467575444)) (node (lf 1646665) (lf 936849886958714892) (lf 1646665) (lf 1646665)) (lf 130857655943338) (lf 112159514787892))) (node (node (node (lf 7379382255801213173892) (lf 981868287690981400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 7822338323837052616762) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1071944679626932256) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 14026940557) (lf 10469965852) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1026932873280389196) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 936859785516154954) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 88520954929301) (lf 128650914381864) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 828750301493461000) (lf 35738356211743) (lf 35738356211743)) (lf 65428391780423) (lf 3375485)) (node (node (lf 12819112095) (lf 112158239719476) (lf 12819112095) (lf 12819112095)) (node (lf 7047028745) (lf 7305631310497920057364) (lf 7047028745) (lf 7047028745)) (lf 131407411994831) (lf 128651921014848)))) (node (node (node (node (lf 1138821) (lf 704519) (lf 1138821) (lf 1138821)) (node (lf 88521290514576) (lf 15704342580) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206509478091) (lf 7453205264187376533526) (lf 129206509478091) (lf 129206509478091)) (lf 811059)) (node (node (lf 112710479126669) (lf 7822194192156302082076) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 1026937269984591936) (lf 129205167038635) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 855785095410728998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 918834384642424872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 128657088397396) (lf 12282388643) (lf 12282388643)) (node (lf 14967062734) (lf 8560199086184591867974) (lf 14967062734) (lf 14967062734)) (lf 3342667)) (node (node (lf 102815008792731) (lf 7822320301741961707564) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 999900281473581064) (lf 15235342531) (lf 15235342531)) (lf 57731273498665) (lf 1035911486239457304))) (node (node (node (lf 1409359877) (lf 702645107438092312) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 7822338321638029361206) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 8191210135125922136086) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 1187975) (lf 102265050841116) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 918844283200045128) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376054855) (lf 999900283755282474) (lf 6376054855) (lf 6376054855)) (lf 3211559)) (node (node (lf 117108525670533) (lf 524328) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1053962167626055770) (lf 135802102669479) (lf 135802102669479)) (lf 15369789635) (lf 3408225)) (node (node (lf 18143888236557) (lf 981879284820557868) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 7010456379322219577356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61030211084363) (lf 109960491499560))) (node (node (node (lf 319495) (lf 7527172385566955733016) (lf 319495) (lf 319495)) (node (lf 125355399856260) (lf 119858981978166) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 828759099197227040) (lf 5302214727) (lf 5302214727)) (lf 3227907)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8412670172889455689804) (lf 3154468903) (lf 3154468903)) (node (lf 991305) (lf 936853188446388286) (lf 991305) (lf 991305)) (lf 3473717)) (node (node (lf 819742003734659206) (lf 125351037157416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 101166210834470) (lf 105015911276715) (lf 105015911276715)) (lf 107598678058756990325784612) (lf 3482023)) (node (node (lf 1302559) (lf 116553870213172) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 5903651739295679725588) (lf 40136939708425) (lf 40136939708425)) (lf 7315742765) (lf 125353386082356))) (node (node (node (lf 221195) (lf 83570937479192) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 954865383637680186) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 7305658340891777351716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244301)) (node (node (lf 11879587985) (lf 954857684640038952) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 13691191372) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 1044957171689521246) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 88520954912905) (lf 918828887084269612) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844192414) (lf 7305649318299359805448) (lf 105015844192414) (lf 105015844192414)) (lf 128108608643239) (lf 3473789)) (node (node (lf 14966579355) (lf 1026937269984591924) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035209) (lf 8560009907512451268628) (lf 128107132035209) (lf 128107132035209)) (lf 16040927441) (lf 109960223457352)))) (node (node (node (node (lf 1204359) (lf 1053962168901124186) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8412553067204515938358) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 6493992586751244533782) (lf 120410416439491) (lf 120410416439491)) (lf 2023635)) (node (node (lf 112711552835717) (lf 918820090991247388) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 8053768256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 936849888703545382) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 46731190542357) (lf 100063611633704) (lf 46731190542357) (lf 46731190542357)) (node (lf 837769598262853778) (lf 14630469718) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14966964382) (lf 8781650087062056714310) (lf 14966964382) (lf 14966964382)) (lf 3244369)) (node (node (lf 120409073885339) (lf 8412634126500250615852) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150531) (lf 1044909887320522760) (lf 55530505150531) (lf 55530505150531)) (lf 66527500738633) (lf 85770967089180))) (node (node (node (lf 2483134469) (lf 954846689523728408) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 8486421108292781178934) (lf 29140078338083) (lf 29140078338083)) (node (lf 100344827939107644646129676) (lf 8781650060673777647638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577773750)) (node (node (lf 1302667) (lf 10469507100) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 954873080219074632) (lf 97318390292621) (lf 97318390292621)) (node (lf 712789) (lf 8560289142783976652842) (lf 712789) (lf 712789)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 109959216431144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007331) (lf 3457381)) (node (node (lf 10478164982626875817996) (lf 125355869110316) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 7010483400919983849484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 109412288176133265261609002) (lf 125353654517800))) (node (node (node (lf 1368199) (lf 7822338305145354944536) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1053942376416755766) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 909828290536620064) (lf 7449731143) (lf 7449731143)) (lf 3326211)) (node (node (lf 3288473609) (lf 10469687324) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1026932871938097228) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 108863999754308) (lf 1794139) (lf 1794139)) (lf 3408183)) (node (node (lf 1677910037) (lf 119854821228584) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454634) (lf 6051207670890045292552) (lf 104466155454634) (lf 104466155454634)) (lf 15571132642) (lf 3252619)) (node (node (lf 6375612447) (lf 954873077803057204) (lf 6375612447) (lf 6375612447)) (node (lf 4899528713) (lf 7453178241490100633620) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 128652189450292))) (node (node (node (lf 1269899) (lf 10201530392) (lf 1269899) (lf 1269899)) (node (lf 57727649128485) (lf 119859250413626) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858317001) (lf 8560081973902582349860) (lf 114912858317001) (lf 114912858317001)) (lf 3244303)) (node (node (lf 1543675923) (lf 1053936877918584872) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 116556286312532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 761947) (lf 909831583300091966) (lf 761947) (lf 761947)) (lf 3260741)) (node (node (lf 6789122479188201341064) (lf 7527091331768779194412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356162593) (lf 828753600028393480) (lf 35738356162593) (lf 35738356162593)) (lf 128108608413863) (lf 85771235328007)) (node (node (lf 1318945) (lf 14227767348) (lf 1318945) (lf 1318945)) (node (lf 127556839325832) (lf 855785094202769428) (lf 127556839325832) (lf 127556839325832)) (lf 16040730801) (lf 981896878281670732))))) (node (node (node (node (node (lf 155655) (lf 1035944471588290644) (lf 155655) (lf 155655)) (node (lf 4362346521) (lf 119854821228596) (lf 4362346521) (lf 4362346521)) (node (lf 58829979623499) (lf 8781559987581718446100) (lf 58829979623499) (lf 58829979623499)) (lf 130857454665904)) (node (node (lf 80999653353768227677749252) (lf 918820090991149084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 109959216431168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432081) (lf 1044936279626416164) (lf 14027432081) (lf 14027432081)) (lf 3195157)) (node (node (lf 10403094675) (lf 116553870114856) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8486529211176512684116) (lf 3691421747) (lf 3691421747)) (node (lf 761933) (lf 936857579513495620) (lf 761933) (lf 761933)) (lf 3227975)) (node (node (lf 828750302635262088) (lf 8043618180232095678508) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1597507) (lf 7305703361494888349704) (lf 1597507) (lf 1597507)) (lf 9076870068535266394278) (lf 83572212269080))) (node (node (node (lf 1597579) (lf 15301959780) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 100063611715638) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 7305676347593705472022) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 135255098540210)) (node (node (lf 7527046286980976582794) (lf 10469408796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 15301640256) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704818709) (lf 7674737338654227218470) (lf 5704818709) (lf 5704818709)) (lf 3391773)) (node (node (lf 83418980840614172431630340) (lf 1053944574500093992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387172460461588500) (lf 15435874390) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1585318752055590944) (lf 3277145)) (node (node (lf 6862900449933387776138) (lf 8043735273822407524396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926090784102505085681668) (lf 6272559594774731063308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13282196222757233557544) (lf 85771235803164))) (node (node (node (lf 10000343173) (lf 954846689523826712) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758972044) (lf 828753601236353050) (lf 13758972044) (lf 13758972044)) (lf 1007725)) (node (node (lf 1695879) (lf 8412634117704157593628) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 8486529204579442917448) (lf 95119165653132) (lf 95119165653132)) (node (lf 712729) (lf 1044936280431722544) (lf 712729) (lf 712729)) (lf 3178801)) (node (node (lf 84023517546404981246148614) (lf 13690830888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416630936) (lf 15436021862) (lf 12416630936) (lf 12416630936)) (lf 59930162520101) (lf 3441003)) (node (node (lf 86322065875085) (lf 1026920777309929524) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035937878814244998) (lf 101164465553420) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 129207851638955) (lf 102263909990452))) (node (node (node (lf 79791760605869319544422404) (lf 8486457120597125791768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 8486403096093294919738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 891800691847757856) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 9731940489) (lf 1026906485001322524) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8412697194487219961932) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825608357357895706) (lf 999907981276201030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522875)) (node (node (lf 2214797333) (lf 15301640232) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 6051252706886319079432) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 3539321)) (node (node (lf 6375596055) (lf 981896874993221684) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 828750302298767380) (lf 57729259970569) (lf 57729259970569)) (lf 16040943791) (lf 954865384912748602)))) (node (node (node (node (lf 548899) (lf 119856096297046) (lf 548899) (lf 548899)) (node (lf 725166411895472272) (lf 126451891093556) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385788735498) (lf 6272613643467817746454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007715)) (node (node (lf 95117487743109) (lf 1053928081825529884) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 13690830912) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 828759099599880230) (lf 5839167571) (lf 5839167571)) (lf 3326229)) (node (node (lf 14161207443) (lf 8053489704) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1035944470581657684) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 999913472794427460) (lf 6241755165) (lf 6241755165)) (lf 3162443)) (node (node (lf 85232590831888008332066826) (lf 94566053576748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 101164197117960) (lf 5033746499) (lf 5033746499)) (lf 1908841) (lf 954846693215076376))) (node (node (node (lf 7158066364012550996100) (lf 15704612970) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8043681236124437119030) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8781442895090918227990) (lf 44535388921925) (lf 44535388921925)) (lf 958517)) (node (node (lf 647199) (lf 8412535038512355262492) (lf 647199) (lf 647199)) (node (lf 59926672416805) (lf 983104) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295908500) (lf 8560289140584953397286) (lf 14295908500) (lf 14295908500)) (lf 3178785)) (node (node (lf 86321931657349) (lf 126450682822696) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 1026940569861783642) (lf 101717107957927) (lf 101717107957927)) (lf 7181492323) (lf 3440987)) (node (node (lf 8043618172539877081226) (lf 116559775957036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681115943860034904068) (lf 8781316788803793485836) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15638241481) (lf 85770967646236))) (node (node (node (lf 11074183301) (lf 954846689523925016) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 100063611895862) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 828752502127362080) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 7600842271574581133446) (lf 8412670146501176623132) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (node (lf 991317) (lf 104465953226814) (lf 991317) (lf 991317)) (lf 3375413)) (node (node (lf 711652314142883974) (lf 1053958868151468072) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 999880489391865876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 59930162274341) (lf 3285391)) (node (node (lf 87971467575436) (lf 981886979388424244) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535120453701) (lf 999900281742016524) (lf 44535120453701) (lf 44535120453701)) (lf 129207784521898) (lf 116557292929076))) (node (node (node (lf 900799099506311300) (lf 1026904284635775000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663461) (lf 112162668904506) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 8781541979780278698016) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 10805715081) (lf 94561490010152) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 125358016593996) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 999910180299456586) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 84122774184073) (lf 15704342568) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309487) (lf 6125057697579801018376) (lf 105015911309487) (lf 105015911309487)) (lf 61029808136231) (lf 3391869)) (node (node (lf 14966595743) (lf 13690830900) (lf 14966595743) (lf 14966595743)) (node (lf 128107132035271) (lf 7453205263087864905748) (lf 128107132035271) (lf 128107132035271)) (lf 131407411994799) (lf 954873077803057159)))) (node (node (node (node (lf 1204357) (lf 1106006) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 983092) (lf 88521290481808) (lf 88521290481808)) (node (lf 120410282221763) (lf 8560009908611962896406) (lf 120410282221763) (lf 120410282221763)) (lf 679987)) (node (node (lf 112711552868493) (lf 8412490002516081475612) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 1053958868151468096) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 101166210383910) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 1220629) (lf 954863182198259752) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 14228062292) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 8781560015069509140550) (lf 122610177917086) (lf 122610177917086)) (lf 3375437)) (node (node (lf 120407194837147) (lf 8633977040986658373676) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1044936277747367944) (lf 14161633475) (lf 14161633475)) (lf 66527500755017) (lf 1035911486507892760))) (node (node (node (lf 2483101701) (lf 7822122132363240767512) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 918834385313693750) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 909809593067536406) (lf 51132458639373) (lf 51132458639373)) (lf 7986798647)) (node (node (lf 1302673) (lf 981870486714056732) (lf 1302673) (lf 1302673)) (node (lf 11068532857727317475340) (lf 8412670170690432434248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376054807) (lf 891806189405896746) (lf 6376054807) (lf 6376054807)) (lf 3309863)) (node (node (lf 702645114753925252) (lf 954873077803057192) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (lf 15369789603) (lf 3514795)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 7453178237092054122508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 59930564976683) (lf 112159514787880))) (node (node (node (lf 581639) (lf 7822320290746845429784) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 8634103147273783115830) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 855785095008075808) (lf 6375989323) (lf 6375989323)) (lf 3260675)) (node (node (lf 3288473613) (lf 981870486714236956) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8634031101774372962380) (lf 4228243499) (lf 4228243499)) (node (lf 598041) (lf 999903583229689918) (lf 598041) (lf 598041)) (lf 3506485)) (node (node (lf 1253401) (lf 8053768232) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 828739306377019400) (lf 105015911276699) (lf 105015911276699)) (lf 107598678076771388835266596) (lf 3359091)) (node (node (lf 2214846491) (lf 125351036977204) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 6272586620770541846548) (lf 5436416071) (lf 5436416071)) (lf 7315693645) (lf 125353654517812))) (node (node (node (lf 352267) (lf 10201251864) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 3326221)) (node (node (lf 14027071633) (lf 94563771711528) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 1026937269984608340) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060489179290) (lf 1071978769453793374) (lf 122060489179290) (lf 122060489179290)) (lf 3178821)) (node (node (lf 101715631349909) (lf 1053936877918650412) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015844126878) (lf 7674584199774221926408) (lf 105015844126878) (lf 105015844126878)) (lf 131407277777095) (lf 3506557)) (node (node (lf 12819095703) (lf 1035944469373550644) (lf 12819095703) (lf 12819095703)) (node (lf 127557309112518) (lf 8781370836397368541204) (lf 127557309112518) (lf 127557309112518)) (lf 16040927409) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 1035953267949748324) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 102266795671606) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 828752501456273430) (lf 129207314800843) (lf 129207314800843)) (lf 2023603)) (node (node (lf 112711552966797) (lf 954848888547082268) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 704576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 999900283486847014) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 46732801155093) (lf 12214255656) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 1035953265466703958) (lf 29140480991253) (lf 29140480991253)) (node (lf 778321) (lf 8560289160376162697290) (lf 778321) (lf 778321)) (lf 3342673)) (node (node (lf 102815008776339) (lf 8633995055385167888428) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738601) (lf 85771235524636))) (node (node (node (lf 4630618117) (lf 7822194189957278826520) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 918834387595395126) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 6272613645666841002010) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264583272)) (node (node (lf 1433739) (lf 7527172387765978988572) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 116561655005256) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120885333) (lf 855785096081817648) (lf 8120885333) (lf 8120885333)) (lf 3244331)) (node (node (lf 1237015) (lf 13422362664) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1053967665184194660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15772442819) (lf 3359079)) (node (node (lf 10478164980977407000588) (lf 1053936878858616876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007083520195) (lf 7453205258689818394636) (lf 127007083520195) (lf 127007083520195)) (lf 109412288176133265261412394) (lf 126453166161960))) (node (node (node (lf 1630343) (lf 918817892639277080) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 128655075131446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 936849888300892192) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 5435957257) (lf 8412697168098940895260) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1035940071327055948) (lf 7449600047) (lf 7449600047)) (node (lf 51133398212635) (lf 111063023042628) (lf 51133398212635) (lf 51133398212635)) (lf 3359035)) (node (node (lf 18143619768329) (lf 14630469672) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454618) (lf 6124994647185017716744) (lf 104466155454618) (lf 104466155454618)) (lf 127558718603428) (lf 3375481)) (node (node (lf 2080595991) (lf 109956934729780) (lf 2080595991) (lf 2080595991)) (node (lf 5436416069) (lf 8781343814799604269076) (lf 5436416069) (lf 5436416069)) (lf 13503516619794991923246) (lf 1105972))) (node (node (node (lf 1400971) (lf 774704900767809564) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 125356808634426) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448525) (lf 855785095276511268) (lf 14027448525) (lf 14027448525)) (lf 3260687)) (node (node (lf 1812111379) (lf 94566053412904) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 14227783764) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 999903577189679166) (lf 6241869909) (lf 6241869909)) (lf 3293509)) (node (node (lf 720660063086346376) (lf 819749695953223724) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 7305658325498614562824) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526567) (lf 702645113813434392)) (node (node (lf 35736342749213) (lf 119852807929908) (lf 35736342749213) (lf 35736342749213)) (node (lf 127557309112456) (lf 8781505944386189901844) (lf 127557309112456) (lf 127557309112456)) (lf 1908945) (lf 13691347020))))) (node (node (node (node (node (lf 155659) (lf 1035944471856726100) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 14630469684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979639883) (lf 8191291198819703324692) (lf 58829979639883) (lf 58829979639883)) (lf 1007735)) (node (node (lf 81000833945388945089052676) (lf 954848888546983964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 13422362688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399313) (lf 1071957877390688292) (lf 14027399313) (lf 14027399313)) (lf 3227925)) (node (node (lf 12013707411) (lf 5771788328) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8634103163766457532500) (lf 3959857203) (lf 3959857203)) (node (lf 761885) (lf 1044943972181000260) (lf 761885) (lf 761885)) (lf 3260743)) (node (node (lf 1269787) (lf 8633913990591875072044) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 7674638242969750470664) (lf 4765294659) (lf 4765294659)) (lf 8781695141208057757862) (lf 83571943931928))) (node (node (node (lf 1335443) (lf 15436177510) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 12214337590) (lf 12013838499) (lf 12013838499)) (node (lf 8634058123378647646346) (lf 7453250300183650320406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 991349)) (node (node (lf 7527046286980775231620) (lf 7527091322972686172188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 15435874368) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 8191246172719034187814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3440925)) (node (node (lf 86321931657363) (lf 102262634922024) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 128650914381910) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 3342681)) (node (node (lf 8043492070650799079562) (lf 8412670155297269645356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 828743704692031500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257893) (lf 981870490002604060))) (node (node (node (lf 11074084997) (lf 83568655499288) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 981884780365398070) (lf 55528894275589) (lf 55528894275589)) (node (lf 13960323212) (lf 855785094605422618) (lf 13960323212) (lf 13960323212)) (lf 1007709)) (node (node (lf 1433759) (lf 918820093944234012) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 1026930674257133640) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120885321) (lf 891809487940780080) (lf 8120885321) (lf 8120885321)) (lf 3211569)) (node (node (lf 84023517546408279848181766) (lf 116554004594728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515672) (lf 15704457322) (lf 1515672) (lf 1515672)) (lf 59930430971973) (lf 3457387)) (node (node (lf 88521223348365) (lf 100063611633716) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177416278150) (lf 891813890684928012) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130857656139978) (lf 9328656436))) (node (node (node (lf 110511187370117) (lf 8634031073187070640152) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 900822188109135930) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 936836688792551456) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 104576584816600607743361050) (lf 1044943977549987910) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3350935)) (node (node (lf 1677893641) (lf 126451891093544) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244535) (lf 6125039683181291503624) (lf 35738356244535) (lf 35738356244535)) (lf 61029942616103) (lf 3187075)) (node (node (lf 10805829787) (lf 1026932871938015284) (lf 10805829787) (lf 10805829787)) (node (lf 7047094345) (lf 7010483405318030360596) (lf 7047094345) (lf 7047094345)) (lf 16040911055) (lf 1035930178205564986)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 15435874356) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 113813212455107) (lf 828750302432985110) (lf 113813212455107) (lf 113813212455107)) (lf 1007699)) (node (node (lf 112709673787525) (lf 85769960357916) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 116554004594752) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 7305703377987562766374) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 12013756563) (lf 426024) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 1044949469739221060) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 85232590957989897477251082) (lf 11543248940) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 891813890416492552) (lf 13624729795) (lf 13624729795)) (lf 66527500755045) (lf 83571944112152))) (node (node (node (lf 1089541) (lf 1106040) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 900819989085880374) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 855785094336987158) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 81605370723245044590002182) (lf 819740902141902876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926672416781) (lf 7822338331533634011208) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295908500) (lf 8781650069469870669862) (lf 14295908500) (lf 14295908500)) (lf 3277089)) (node (node (lf 117108525703317) (lf 128649974513704) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (lf 15504023779) (lf 3490139)) (node (node (lf 1286173) (lf 94566053756972) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 6272586616372495335436) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 10470088732))) (node (node (node (lf 73735) (lf 83568655597592) (lf 73735) (lf 73735)) (node (lf 125355869642914) (lf 12214517814) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 6494001599448057430048) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 1187857) (lf 8634031075386093895708) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1053952272021405768) (lf 4228259887) (lf 4228259887)) (node (lf 696345) (lf 891817192172601406) (lf 696345) (lf 696345)) (lf 3391797)) (node (node (lf 819738705199775878) (lf 116556286296104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104751532957909018) (lf 101166076616740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 107598678076773038304280644) (lf 3309935)) (node (node (lf 86321998758028) (lf 1053944574500094004) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528773) (lf 1044936278015803404) (lf 4899528773) (lf 4899528773)) (lf 7315742821) (lf 116557561364532))) (node (node (node (lf 900803498022609030) (lf 1035911484024733720) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 22542605918217) (lf 8412670162993851039802) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 6494001601647080685604) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 11879456905) (lf 819749693805658152) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1053954471044661324) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 999913478834339920) (lf 120410684874907) (lf 120410684874907)) (lf 3506497)) (node (node (lf 88520954929289) (lf 983080) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309471) (lf 6493992579054663139336) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 10671579287) (lf 116554004594740) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614601) (lf 7674566191972782178324) (lf 114912455614601) (lf 114912455614601)) (lf 1076488969238724782) (lf 954873081225707592)))) (node (node (node (node (lf 1335429) (lf 1138774) (lf 1335429) (lf 1335429)) (node (lf 88521156264080) (lf 7527109351664846848054) (lf 88521156264080) (lf 88521156264080)) (node (lf 129206375243971) (lf 8781370837496880168982) (lf 129206375243971) (lf 129206375243971)) (lf 111830139851395718072385586)) (node (node (lf 95118293049477) (lf 774704905868115996) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 116556286296128) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 891813892429758502) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 29139004465171) (lf 1026920777309929512) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1053962166686400598) (lf 12550824099) (lf 12550824099)) (node (lf 14967062686) (lf 8781587036667273412678) (lf 14967062686) (lf 14967062686)) (lf 3490125)) (node (node (lf 102814874558611) (lf 109962706092076) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 891787497708224520) (lf 15235375299) (lf 15235375299)) (lf 66527500754985) (lf 1053925885017407512))) (node (node (node (lf 4630585349) (lf 702645112806801432) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902627) (lf 8043699250522946633782) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928551661581) (lf 8191246163922941165590) (lf 59928551661581) (lf 59928551661581)) (lf 7986667575)) (node (node (lf 1433745) (lf 1053928081825726492) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786243596) (lf 8486457146985404858440) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839052823) (lf 1071950177185071146) (lf 5839052823) (lf 5839052823)) (lf 3326247)) (node (node (lf 7822122132367603810436) (lf 1026930672914726952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 14630715482) (lf 135802505322647) (lf 135802505322647)) (lf 15772475619) (lf 3391845)) (node (node (lf 18143888187405) (lf 8634103141776224976940) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 6272613637970259607564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 61030076604459) (lf 116557561364520))) (node (node (node (lf 1122439) (lf 900803494129762328) (lf 1122439) (lf 1122439)) (node (lf 125355869642884) (lf 125356540198966) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 101165807730720) (lf 7449731147) (lf 7449731147)) (lf 3293443)) (node (node (lf 5435957261) (lf 1026906483659030556) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 954875279242330188) (lf 7449468971) (lf 7449468971)) (node (lf 991257) (lf 1044939579503476798) (lf 991257) (lf 991257)) (lf 3522869)) (node (node (lf 18143619768341) (lf 704552) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 5903624711100845686792) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076773038304034852) (lf 3391859)) (node (node (lf 2214846487) (lf 8053588020) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 828747003763834900) (lf 44535120453641) (lf 44535120453641)) (lf 7315693613) (lf 126453166161972))) (node (node (node (lf 614411) (lf 981868289704280088) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 102262635151418) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448841) (lf 828759099465662500) (lf 5436448841) (lf 5436448841)) (lf 3162383)) (node (node (lf 14027202705) (lf 981879282806915112) (lf 14027202705) (lf 14027202705)) (node (lf 91880723694654925561987088) (lf 1035944469373567060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410617757850) (lf 1071984267011932264) (lf 120410617757850) (lf 120410617757850)) (lf 3195205)) (node (node (lf 101715094446217) (lf 94566053478444) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015575691422) (lf 8560027915313891016712) (lf 105015575691422) (lf 105015575691422)) (lf 131407277777063) (lf 3539325)) (node (node (lf 14966579351) (lf 1053958868151468084) (lf 14966579351) (lf 14966579351)) (node (lf 114362699792520) (lf 828753600833699860) (lf 114362699792520) (lf 114362699792520)) (lf 1958097) (lf 13422911560)))) (node (node (node (node (lf 1597575) (lf 1053967666190827620) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 900819985864589366) (lf 3422855203) (lf 3422855203)) (node (lf 129207314768067) (lf 6494001593950499291158) (lf 129207314768067) (lf 129207314768067)) (lf 1859795)) (node (node (lf 6346382602072256233604) (lf 981870486713958428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 119854821228608) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 1044936279760633894) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 46732801187861) (lf 102258876825640) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703204) (lf 1053967664244621398) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 778273) (lf 8781695125257353756746) (lf 778273) (lf 778273)) (lf 3277139)) (node (node (lf 120407194820755) (lf 918828890037256236) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505183301) (lf 8560181037701221892104) (lf 55530505183301) (lf 55530505183301)) (lf 57731139051561) (lf 900805696709787676))) (node (node (node (lf 2483200005) (lf 774702704563159064) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 112162400469046) (lf 29140078370853) (lf 29140078370853)) (node (lf 13960323274) (lf 828750302701420570) (lf 13960323274) (lf 13960323274)) (lf 1007723)) (node (node (lf 1695883) (lf 900805695434719260) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 109959216545864) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167513) (lf 101166881472560) (lf 5839167513) (lf 5839167513)) (lf 3326251)) (node (node (lf 47832447000599) (lf 954875276826345512) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 128658162139236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772442787) (lf 3342697)) (node (node (lf 10478164982626875768844) (lf 128654404042796) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127007486189767) (lf 828752500785184780) (lf 127007486189767) (lf 127007486189767)) (lf 109412288167125515646877738) (lf 128652189450280))) (node (node (node (lf 1122313) (lf 918817894920978456) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 12214796342) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 999900283084193824) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 3288604689) (lf 981870488727535644) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1053954470104973388) (lf 11879702699) (lf 11879702699)) (node (lf 50033349713947) (lf 114361557975108) (lf 50033349713947) (lf 50033349713947)) (lf 3391803)) (node (node (lf 2214797335) (lf 1035953265466703912) (lf 2214797335) (lf 2214797335)) (node (lf 104466155389082) (lf 6493929528659879837704) (lf 104466155389082) (lf 104466155389082)) (lf 15369781412) (lf 3408249)) (node (node (lf 4228112411) (lf 109959216431156) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 6051252713483388846100) (lf 44535120437257) (lf 44535120437257)) (lf 1648378493358686254) (lf 1138740))) (node (node (node (lf 1663115) (lf 85765396955164) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 126456320278586) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448521) (lf 891813892295540772) (lf 14027448521) (lf 14027448521)) (lf 3293455)) (node (node (lf 5570207763) (lf 11543085096) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 8412697198885266473044) (lf 11879686289) (lf 11879686289)) (node (lf 6241869901) (lf 1071961172301348926) (lf 6241869901) (lf 6241869901)) (lf 3342661)) (node (node (lf 828750302635278484) (lf 8412535047308448284716) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926223028256) (lf 7674593206973476683784) (lf 175926223028256) (lf 175926223028256)) (lf 127008828350631) (lf 702645114081869848)) (node (node (lf 35736342732825) (lf 8053768244) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 891794094777991188) (lf 1663051) (lf 1663051)) (lf 1908913) (lf 981901276328181844))))))
set_option maxRecDepth 524288 in
private def p23386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cee3a9873a8c2f1de430b47418ef21d0239ec7790e791b9e37387508e7f1b9c39f47278dce1c9a38ec6e70e391bfe37386fe8e631cc43a744938e9a124a392c74d0e491abe3a686ae8ca31da432846f78ed21bda325c7770c951db63ba864a8eab1db4325471f8ee6192a32dc7710c95185e3aa861689271c7c249400f8cb6003a32bc657001d195632a800e8ca7194c00746518ca2003a326c64d001d37ee07280431b2936e602d8db89b6318b46d84dc58c8237126b2c07d1ac9350602e8d40884301fc21040a780f2029a051c0790145098e02d8262884701fc211442780fe109a135c05b04d5099e02d826684cb016c132426980b609a2150c07d05410a6e03e829a853b01f414e4d3580fa34d214fc07d053d0f0e02e83c2829701640a5415380b2054a035c05700d501be02b806e814301e4050409f80f2027a052c0790149053602c814c80db015c0364d2980f634a20d3c07b034d069603d81a4835701ec0d543c580ba0f121e3c05d078d354e1c78d5281df011c0774d4781e2351a692c05b1a4936ae02c80431b5537e629983989bef14f40164bed8da61b063a986c082a301640a84bbd80b207a40b7814a97572ef40d981b117552ef65de81b517d90bee1bd82fa879301741e44df583da146a389c6e70e2501a602280689be7120421f469b8ece1a6a6f8c07101aa0aac01d80849bdf07a40664ded8446094a6f5c2eb0bdd137e02b804700d9137626f84dd1a6d35260238d489bd303dc23080cc9bcf124469e4de581ee118c0664de382de01640a680151b5501a60b680688d131d34344467786f6081a327c7010cc502be057864f0ced3786362858a9bbf1c0c387c7690e1d109603f84249bbb03a40664ddb85fe0332365c0af0d96050a214c07f085119fe01880888bbf02bc33f87310e9e177a6ecc1030275375e2d38252881b16dc206471b8cce1c6a6eac677015d095e12b825c8eaf1dbc3ab86168d93199c3644dd38d261a7a6e8c1031ba1053e02c814e9ba301640fb814c8df31d6c37c4dcf844a0b0a385c6e70e153736112824c8cf319e40574dcb81d20c026e4c04f01a202140308dc78cce19ca6e2c4fb092214442714d7780b635da6e1c2e306e90a1603a82849b830bd41c146df8ede1b7a6dfc71d0dce19d26dec0e9057e0c02359c07901d20afc3594dbb8ec21bb26dcc2e104c5366631e864b0ebe1dbc3b64d89816a03046cc4d7785c23622395c76f0e551b766bb86dc8ec31d8c3b04db78cfe02ba390c76f0e4136d63168307064136ce1be86618cc21b726d8c307063d0de60f883789b5f163c6994d9781ce365a342c6850ed219926d6c627060e0d3c36e87790eba18f26d5c0ed02de01a26d4c4650199369e23885189b3b03946ce4d8d816a02ec6c6420d81da083235cc7670d71199e3ad86669b4b1de436e4da381920de2363c62d063e35f431e46718ce21b1c17c4d9b8ed219c269bc6170c9634dc3aa46b38096027a110c07500a608846cd82870d661aee3b486ba9b4307540d980af010e19dc3b3866e9b3f035415582f89b3b01e4021809e8d03010c02281ce8cbb1c2c057865d0d0119ee33d80ae8e0b1d6c3824d9b844209726a3c0471a8d1b1e3b486c69b330114034467d8cfa02ba349c75b0d251b2e349875b0cf519f633e85790281196632c86ca9b2f01e40e38d8c8d1f1d9c3474d8f815e363c33146a18e9a1a826cac05700d11a763b4869c8e031d9c38041a980f606a26c9c0b50601364634787670cc535463b486848e8701fc6a846b58ede1d0a12bc6b5015e196433f424f849e005c12b41ad80f6042c0d64d8f8ece19da6c6c049013d362e02d82ed1b13088c1314d878c6226c26c2c019005609323b5c76b0c950dce03d81ac86e30dcc06383709b0703241ba4d739ae61b72117c22d045e18926c0c093088d35fe0c481b89afb1d7c367c76f0d9d197e3b0865f0dda0df238cc2f306f9193e327871908f135ee07a82128e6707e41ba80cb0a35149632585250e661db2374c2290059198633086e89af308141bf4d778cc21ba41bf46d98ef21b62399c76f0e6535d6101837e8da31b441bf865f0dd935ce3bc86cc9ae30c846aac64b1aaa1b423acc7590c2d1ca63bc87289adf1ca43bc875c9adb03cc1804d6b86ba0d7c18b829c9ad31a9c6b3c7630da13596173829c9ac7106421f4d61844e08941b04d5f86ba0d8403e822505d20a726aec46d1a99145e1c785168d8b01fc233838f0851000e08181348003000c00082cd04ba1ac617c86b10ece1b126adc0b5017214521e0c05d07811a5638385798e9a1a522b8c3c30ae215e43124d59817e03140164d578c961ce46aac7630ee108a611382290c49354e02e84670781354623484289a9f11c40664d4d83da14526a5c0ed03d205bc1074d4981da015c0bc8068842f05ac08181368423085c05a82109a8f015c1f9806c9a8b031c10940ef80ae03bc036451780fe119c21045138a2e03242894d4388c614626a0c46107de0f0269fc64b06fa1db43b786ea9a7b13fc32084050ba234ee2708d398c961ca469bc7790ed534d6115829a9a67189c31e85511a631d7c39bc76f0e6d34be1598d2d8c961b043a987729a5713ec2714d298222069a693c497093200b21a6c643061a0d9c1a64d2584560b9c1354d2389f61904288849109c128ae26184d31455) (q (ReplayFast.packedGroup 6 0x972035c04301ca01aa774c019003e00940158ee79a4e12b2772c44b085a10241d286f90e210f0e23783c29dc702e405b85ee9dc303cc1094edf85a2035433d4edd845e098a76dc3970c4905ae0b5814c9db313b428b4ed7838a3a323cdc0e500d91b9e14386bf0dce17723c5c04d0abd170623585c1072e108a3a3c71f0e8e16e23c1c77d0f16047c3c1411d9dae1e6c08e87a09daf046c08c87cc9da717547694ed58a56153a769c39f0b36153a768c1eb1d393b3e20c84449d8314bc7604ecd8a620a342e44ecb813a0b0a764c62d175d3b1e5bd8c9507a6325a762cc8b193216dc6504ec38cb6359c18f4ec18b52156a5ebc07f00f613d25d3cbe517ae06cc5d34e83825e073a72bc079002601f40118dc784a60b126aac07900fa0b0a620c73b0da52f8e1828320903b04540e745df88ae177a3dec81d0f76163c3de481d8b2e167440e4bb79d06192a5d7cd551b612e9603e8baf174a06cc0da8be2974b2ebc03c807d174a06c45db4be780fe01ec5f3478d9882371c3c2811f0f19371e08d81190f9d31063bf879d023a1e8a2dfc4050b7d30f603c807b03992f9e24a84f697ab1c7c39d854e975f01e403e807b175e30f40db8bd48b771d1c2dd4bbb9cae16ea5d9c6430e952ea65d98ba917ce06d45dd4bb3976631025ecc6d717b10b4e01880611b8e0b4a3ffc4cd0ffd3afe266880a9d7b1cdc3a5860d0aa12f663b2863c97672f640db8bb2975306c40d98ba89d770b9c11582649d730b8475a4935929224fc1cf8934856318b4367874b05620c9275bc2310466189275ac22304c931a628e852318d13ace07482bb01453ac60f8835703493abe0798ead83d60332755c0f31d5307b40664ea788de0f1a752c2df05723a8e112829a9a6334c431e4ea18a56155271dc44d07ae38ec1dc4e9f8b6e102a38dc71b08f11dde02087769d3b01f417480cc8d0b0f8c25280610d0a048a6e9c10f06e51b2e02886ca831707740c58dd302853a6e29c86390c493a6604a82c285970b2c10e82a5050d0ed622d856507693a5e06580b904ca005c0364e9583de042c0a94e8588ce3a12749c0e901451bb66b386ec9d2302740e84e8f8a521542746c10503493a2e73784a89d130ba41bb4e87892a12a2742c38f07853a0e35581bc9d031ce43a247158e2a10ea73fc0eb014539f618286d7063d39362e78e4c9cf714c473cc5ad0ab539de04e819b039d39d624a84ae9ce7174c2dec76b0e8216f2738c71f0e8e16fa737c61f0ab539b60cd8e6b883213da734c29306c1399e20c84f09ccb1aa43b647158e821c52731c19b09e5398617483749cbf04cc2574e5d8a6a14cc0164e4b8a0e392a72dc49509e1376e17e8dda9c8b13f47224e599b760dfa72bc7470e3d1a8e1a88da50d45395614985c89ca70a4c1ad4e51860e0d42727c2250539393603b80751c8d392e03980711c93080c0dd4e478a5616fa722c48f09cd0de6174835706f1390e03b84570e69390603c80e7019938fe00a824c9c7b366c3814e3b8c9e018a71cc03701b609fc1f280629c6f14dc2e34e3580860282694c1ef02160692275c4eb1a5138ce171830084531894114802d0a660952718c0d7007a10cc0444111834a06a408884f09bef14fc6fb4e2f89b61452716c4630a350e4e1c983910c4938ae3a6872d09c138a66b082529c4f01640fa80cc9c4b00c41ef84331c470184710cdc7010d387e0fb814a9c3b178c2e54e1b8a62156a70cce0f06e937be02c8dee9c2f0b5c33d4e1581961222709c34b05aa1a6c35c8e1100120a22708c34b03be062a707c3771c1b0c441b04de585c607e46f24e0b83f2353a704c3870765381e2f180cc9c0b040c0a94337829a00a41e04335866e0cd43124e0388da0f226a7c2f11a9d380623683c69bff14c42e64dfd8d0e19ca6f4c69b0319375621980869b9311841e04dad863e1b3c375837c9b4315d41e44d2b828615e432a477988c21222358c6b104b91dde25281228eeb1a2432a46178c2e1b323b9c2f106e91dc66ab85548edf192c378837e8ed30bc41bb476781da05cc3b1c0451b291d6e07a84888ce319c4042425780a6095a3acc6331b591d560698da08ae301742b8440d80ee10323a9c0711b9119fe02e8de885a701c433f422185a608823a8c04d0499018e027806280cb013c0324061809e01822dec63f0b7916fe31f85be8b7718fc2dd45b98c7e16e2272c64109c9138632084e08aa718a42a945558c5215520c5c073031502260388088811701c4045428780ea0a1a0c6c073031906460398190876f01541db43b580aa0ed2042c0710109102e03b840a876701541d943bb80aa0eea1dcc0550771063e039818e84bb014c12e414380a2050a0a2c0510289051e0288146828301440a0440980ee1022043c071010d0c8e3168322864318b419043258c5a0c92253c62b094d0c7e316831e851301d4144463d8c4e18f2273c64109cd138e32084e28e9f190469543518c860d421a7c643069d155e31485568a9f18a42a745518c521542034c05900d11d363b187588e731d8c39c474b8ede1d52352c76f0d49194e3ad86528d0f1d6c34347358ece3752326c7670c991c363b3874a8de71d9c38646f18de61bc2372c6f30dc91b5e37986d68d871bcc36146ab8de61aaa397c7350e5d1c8e39a87228e2f1cd438b46a98e6a1aa23a3c7530e8d) (ReplayFast.packedGroup 6 0xa0450981bb082a0ffc5a4878114161f4e125855e8f0306ec03f83ff005a015c02e87d30f021f2624085ad07f11eae04a86e28e9b0c143a687448377189c31589f8823b163431e40b383ce033200dc1bb082201fc22380b31a522d345ef8be900362d2c08e8eb70902180c2fe8f25058e156c310861909be0cfc1a0817d82fa1eaa3c3c4cd09762c9a351c63f1ce10476059844705020ffc24087af139e18b458980c196922c2a059c4470822105403f835906ae1f643518011169602cc02d805900ae17f4792855b0c320cfc1a0817d018204723c0cc8f0f911a8e14781a30d4600b407b824b058d04763c3811d0f011f662238411050201fc1ff8eb70fb23a3275bceb7088d3d2631584cb099a2d245634acf899613345674811899a12ec4084eb789021eba746c4850d4534363158c6994262d2450547ef991e1fba633c9f313ee2fc63148b488fb31f3440488010c5a2d220dcc20303711f4e3e98b490fb12fa611582e705412f7e00b80150542031c0d24b4d816e02d4150802703492d2e082813a8f5f132c26684bb157d1eae0ac88690f13130c43046e3890a111a0ddc411082a10f404d809503751a8e14581a1019906ee03f801b05760af404084ef030e0a043d587891a521a8c2b0855f0c42186475b80c705ce3a3419f89fb042616b41a0806d02f629d418383510dc61aa44698e490376080442646a3830e0a041ff89cf0c5a2d2c31f87af119a29bc3518a92969729c44678a950d470c1c3518e4880370ba475881f1003603324e7c9f313ee273c31487ae8f130a0403f83ff03460d641ab828f034204ec016805900b620243e6862d169220042b0855f0c3214bc3c44b498c7e1ebe2e787ae8f570aec15e84ef0f56157c310861916963adc0638e8d16912d2e2b0855f0a5e08cc30c862100fe068c1ab81a1027600b402c805b0f130cfc109805900ae16b41a080c102f61e223d5c2bd01023d143d58105033e2d261098bee903f185419047ab82761eaa3f5c11f176e2d345a5852116911ebe2958e708f5701fc3d581a503ce2fba3d5c18705160684066821310461eac415863f176e1eba3d5c5cf0fd6207c3d5811f04062f7c2a68be8976f18ac08f8bb697df2fbc28e852318d212945f84bef97de319c6864f478c6627224e7c6430c7e273a7a2c4cd097627fa2dec63f0b79301e31f8a1297df1294603851f17dd3c960f3821298cf147c63347598c861d6277ac0411e493b9606f8ef49dbf0e247724e3b80e23b7a6d6c0dd1c752d862e78b609a9f01e46a74ce381fa36b201dc03b19c52e7e1ed8b9e9bab035c6ea4eaf85c63aba0c5c1010315389606b8e24881b115c206475380621d4a196c22d06593bc62258ef098e707cc6394efb83e63bea6fec0391bf905ae0f4816a9d43173c7504f0783da35ea2b9c5731e0d1e6e021879a89d707cc2754d3585ce34d27a1cf351e7e028a7a0c425084600ac1ca8e63053d3cfe00b80191e7b0a7406584229e77066c27a4f3983363cde279862306c13cd605b80b9053a00ac2114f3388e20bac0664f318c961aac0dd4f2f848a0ad2796c19b1e253cae39484e69e53088c1314f278e721542747c5930482175c7474f25894a0492791c027002a094a196c32d04cd3c8611182669c0b188c19e43b7870e0eda0a8c1511c0a061278fc0eb01493c760fc85189e37013409d4b6187463a820acc15916c205640af8b6a9e3318e429785829e2f0d8415c8d5e9a9f015c0728d4e9e2b010c1f9879a9c6b039471a4251844a0942789c49509e53c460f98e8c9aff14046bf4f0f8a7600b2778c389085a10226b2c22b1ac93ade75b86250b8a0a825accb5904e63bc2639c46918e53c3629e84170b8d3c2e25d84c3152d3c2614982c09e0f186430f822f1e0b0b841324f038baa153a780c3051a6d3bd60db8ef49dff070c0504efd8bc2161a77dc4ed034d3be6126855e99eb10ac2444cb399ea33b42db8cb29def079425c81429deb0aac0424ef184de31e26fec1b701a6021a6d6c039036a048a6bec431010d1df601c80d30ef9346e2ad8d198c3e12ba683c5fd0ab5338e155808899b71b5c1924b8f99c62e3c1f18cda99c70f6c1e78b8c995f18f46be832087b30f641f08b96995b0f6c1f48ce2973f0f8c1f58d0697232e3c1ea8b9097032e7c1e78b9a8e0b182c19040078e0e1c142bc867b000e050a3c1c52b0b9e15423aac7831701162603987548b0f162430c85868efb06dc3be4ca78832171a647c4d309822042639c4ed0a31306604e8446981f0e34204478f8d9e0c7a0aec2431b61030606080b302aa08540ae477d810e37f4091411d8036004409c8e910036004409c877d023a080c3c74bf3806e01841d3c3a717c31bdc332415d80b2015c0ae4bd1860a36b25c4c4b718312d666398279191d185e30b831e8d93310418f42f98d920be25abc6f7074905760ac815d16b2016402b815716c1057602c815900ae2daa0acc15902ba058c5e8415997ca056460747938f2632b46538565195d1e4e3c98d190ace346a3c9c5690ada34823c1c26d1711047608e87828f1f016c02b8bf317c209dc5ab47898f021e4c3c4878f1dea0ec47784ef580b6015c5bd8c8d04f231c2779c27304de31da778c05d00ae2e3c1378c7e9ddf170c2e285829ddb0c441ae4eeb870e0f3c1d948d78986235a12ec21b05b6))) (q (ReplayFast.packedGroup 6 0xc0c040882b0645283625d8ae087031aac378820306c20d6c0c383651c920e0404082f3058527d62e885cf15d520ae11a82c4905303ac0504809846a0b02402c17d051e20ac41482811e623d5c4028b1110122f742698ab8900b0ffc4fa862d100a2b5c0618b0c900b18b41ff8ad9018620145ee84d3156d27d60dd89e3018627d2414c82b051e283426688291e622b3c5eec07f0b5a156c2b08397049600b2506c82b02fa39c45064bad97ba2fd40d98bac9ce30a0439583ff1eae3d842e88e7111d218ac0614e71823e39c27b0c4cd15e53d5e29785a70ab531a629785a70ab92836415817d17de0a3c145828107fe27b42e8862b018616f47ab8a0d0bb6169c6344f578ba218ac06185bd0bb628342d38f18941b13345064f31893a068c2794e0f88be108a6e3c58f0c79183e36a86d70e46192c30784a6903f207c2534d379b8e2c7469b80c38ba2030a58ec4bb1639371e25d8ada9a6f2cf425e8b1e97df0e3c233842297bf188c1ae4b2794122fc4508472b833613cc79b849d072a0a3c21180b90192356404b81cf039a04b410a417d80363ce4008c72b002205f40648429072e2f7c2ad417d82fa1cac00d8f7b0022007c5938bef1a6e01fc23582f11ee52fbe2d68a80964f006c008872b1ef605f400f807f17de0db47b9846b164e34de30288b5088d2fbe3b4837705fa1814593c5ad0f5d22d62ff86b30ac105f6395801b1ef600441ad835f0c420c4418c8f57034e3d845a581ef088e156c2d683410f3605f2408c1a71c1d1cae39587ee90030c142488d368fdf2fa458a472b80361cac3f78011019210a47bd8029003204ec5f747ef83ce07ac1af47eb9542348c54e47e986220dbc1ad472b80360044395835f06c20c5c188837701960bf4214815105811cae00d8011030e3d5c0d38f6116960c641ad83650e560654593863f15322c543f485cf0f551fa6316864b0de235d4469472b87fe006c014842908fa29bc31580270f0e18fc3f587e905e6094c16280810fde34fc1be85cf0dd623743958e448fd718fc3158253058a020455285cf0eda1fac3978e4511691fbe1018e491ef20e023f4cf2305811f361ad87a183e2069a008c01b00fe10542088f370346068400887a100ae01743e487ef00fe10542088f370346068440887a19bb63ddc12482c08023006c79b81a10346061c20884150f9a371c3168b130c7e3df43f487a10022200410180810b9e3cc27bec62d00fe376c7b98f7705820b0c1138235010210f41ad836505e218142c68c07119a2a4c6ba8e491ef31a943754dc790223de2008c011003a371a7bdc43d0c060b0a603c63f0a56173c4e9cd570aa11f360dd8c0700363cdc0d08187082201fc5098f7b13e622743e689d30b9e376c32582c30d5602047244f7b8fba3de600d807f08223cdc0d181a11bb63dcc16082c3016e3c6c21e8f2517dd3dde6ed802d1eeb026c16147478c7e14ac2e787469ee7376c74c80cc9ee3117c2548497092a10a250dcdb506420c1450d495f8b4216544af4b1789862c5a7b7c12b00593db63198a4e9ed70a3c03f8e87003e3d9c7b4cd2709513d9e00c809b1ecb10a423e84469ec703241bb4d6f9ade139a7b0c1e70426069c05c802908513d7e5a08f5d89862c8a7adcb471eb3130c5944f57802a00647aac1a7019210a2647c6270c522822564c4d315911fd664787f49ce318fc315865b0d46359c2938e709ea7032c2144e51830e39427a8c02706e53d3e04e8e91039a04540c383211e9b185427340c58906033200fc01f0189391e2e78e469e9712ec5904f498c5a2d245a0496d8b3a25b2768c20901993ade1058138818b031421446e3813a3064371845f1d6d1f661cb8428846708cc3ec4eb788523a361cb855a9cef07bc08581a69ce3184c19182350abd1c163a5865b0ebe359c382863c9b77061c0dc4d73840606fa686c76b0e52348c5944c6984c6161a061c52d0d45006e061801a97d3130c57e40c388d611f406182bb088d030e1ff860501862f7e2d68af58f5e2a0658a84d3157929be50084c31429273e37683828037006c21483971056156c2af82bd0dc520ae1ff80c38502030c31689ce8f57130c57a4781870636ec31e46e38bfa111a0becbef02f906564fc84c313dd054600c825281870a040dd8c688037030c00d410982a2060a061c09d08221054140807f07fe016c08481870332065441587810542030c16f82c7046a092c3718c670f5618b45a48a6e8dc727dc3d58a708213016c04e81cf039a13cc0848a81002e1b8c09682a1018e0852540c0c3027208243c0482b80fe1054208805b013a0a041ff8187033206543c082a101860b7c1638235049630642408d0d1e922a043d5ce511ae636c23c0c01d044a376c163405b813a0a2c0cd8e77039a13cc084816b0c36188c3d5835d1da207ac10a805b01830ddc0ba833c8037006c279861f093a1e044158415050201fc1ff89fb16262f7c31680c09057006c3c084f3093a187c3c3841500fe20ac5efc7d30fb2030a415c62b05020ffc5a4882a969b18c450047d9844a157a061c2a1018600b23c0c4f3093a187c3c0828f05021f62593cb1115f3130c57c47d980fe105431683ff0fb200b43e989cf90462d24585882b899a2d02411c78716251f6631683ff191e20ac5a4805d00ae1fd43e488228f0313cc147849d0c3e) (q (ReplayFast.packedGroup 6 0x1db43978d2315f92af632d87610c7a134c2c683f515792b3e2e78d311da92a8e00d8b0a8c6b0bcc31a49f789222bea4f9c01b13f527962eb874a891b123458c49db89fa1424572499d9aae3b52398c4fd0a122792384c7310e112636131858a8f5f1b5c4ce47878c06306200dc78700b6006c3d7898c936f061c1408360931b10d421486c508d6109c23e85270192032c31f862b00fe0ffc28184cd13822cdc5a285d30a5a1db4351872f050226323d7c01b00b6007c2818011084e00ac0148bdd0f5d0046008805b0dc5006e00d805b07fe3d144db85030c7e18ac2668b4113823d242e782450502196c3b58d670e5210ec7228a5f030e38324dbc4cd166d2676305831e931b39140c38e191ad525ce2408c18803718fc315805b07fe3d144b985030022006c2668ecb16822ab459b82f30b9e196c3a5876b1ace1bac39486351e9d25ce31f862b099a2d0459b8af313ea13f432d8739161a2d8249ac18706bd230e1228c068fd30c441b087e9034d20460d3881106bd228e2ed86048e9b18b4761473d848623fa21cc73d0eb908a62eb80c1848a0176294862f1b5d016e02d822900ba03043f988d2818308a458983ff00b608a402e80c113f63cc4208807f11a6066c79c84f30502122c311835d05d20a7400b801d0c2a03341b7863f0c5a2c2c58a8afd148a14ac72386310e9901760608439045201fc02d8f3100ba2a0238cc3650e31225e283874a9127090c479443980b608a421c480998820c9221cc9fb162626b4585862d048a141c6038b150b3a2542114c05b018210e43f9807f1e62017411484cb11811fce0cd84f30c3e188c3e4cd5f0abd01762d6805d0ab615840cd86211abd08a602d80c100fe3cc421c81af0f5e017624085ad088e156c6ce86210f92017411447ad8c42156a114c5ad088e156c2b0861f0c32012c1144439899a2d1c26684390182016c1ff8b410fe6228c44b82450b9e18fc315841100fe0ffc3d6850316921d1c325871f180e0a042ed86d70e76163479b843b1d42068445783a1062222fc1ad848106da18146ee84468fe73ce4140850317e1185604981cd1d6e073a21cc78700b603047a2850b0c560ffc26686151e962d24140863f0c56142c2e7864b0d56196c39c8d67023e3cdc21c8187048a2edc750832301020e841828447090228ba30ac50b0c56104403f83ff1e962d24140863f0c56142c2e7864b0d56196c39c8311023e3cdc21c87e906b6061c122836d176e3a8404083a1088e120424287f30199129e19283210c2a182c253854b0c7918d60fd838282fb18d4314858f1b31030e3178dc68183030479c80c30a06202428380c381823ce40be88d302fa2c4c0be80c100b618fc4fd8ad9135a1744041862d0c961aac0618a98814f012c053474985e618120bec0c11e7205f45674717848a10ee182831e85530e8c2e8862b0eda196c5a487170e7210ec1548b6082fb05f43c34745872a3b6a2aaccdb0c9505f6060805b02fa18fc2668af30ba227040418bb7030e3cda293c5a718d2161c3028f191aed10e679b8dbb1319106e2e7855482fb016c0be82310c7e18ac5f789790eda1c5c798841a886b00ac00c8e70883701fc1ff89ed0fba020c21d8439073a11d44f085ad07f2156c2b080470c3e188430c82288463174c2e8897282fb133402d83ff14122b8431f862b0eda1c5c4f583a30876020c4bb40c39e6e061c72440c180b60ffc1408ef902fa030c1188507126a030420d88ce81833be479f8f431aca01fc060441b8c92224c46188cd048a391c3a287490e721b0c7508435056908c628180c281833d040cd81cd0196032420d8d5909e6073c6b582310c3604e40b580c08187016c77c817d0a4e030c49a8b1305020ffc5f8863f0c5a3d0c03f88cd0aaa2a4c7a0819b039a192c06581fb0de20dfc1b28d6a926b016c77c817d1e7e3d0c1408bef07fe278c4fb889d13e63d040cd81cd0a56391c22f81cf0e8a27e409c81730e723b4c1fb89da8187149c02d8ef902fa24d4589862d1aca0a045f783ff018524d61ff805b05023be40be852718cd030e31f8bf115a6269c2aa8083018639cc325876d160a176c36187170b0e0ad421d85ab047e24d24cdce7d0c9516f62de85d70baa26722dec9b70bb22ba22aac5d30ba2266a293c05b1df205f46b2828117de0ffc2aa84cd0c562d1c4fa8b490d4616f447285270a5a176c0cd8b390b16186c279455580b63be40be828107fe13345938a8b1552275c551898d0ba214ac1d18e47048a3a042aa4b2780b6133477c8f3f035e04ec0be828107fe2c9c5a3820307fe0a043158b49023e06bc7a18f351aca34dc7928ba31372020c5754d3787fe18ac5a48bef09e6186c30f83951a6e108c235858a9df3009c0148f3c82fb3cfc0be802b1ce30e5c77c417d884608cc6ac405b82fa016c79b819b0e57140c785405b8e5610440be805b1ce23c2e28388d29ce3140c0be482b80960282395c72b02fa140c28388098a0a230a402c2030edd05f64158b1302fa1cac41588d302fa20ac40289fb10122a625facf0b151d2026316863f15b2174432586d70de2080c1c0838306060bcc404831e961b090c4b74ae18ba2173c4f3482b8f0e05f4395882b159f1334475482b900a05f44158ab7899a12ec54d482b8c7e18ac10184cd142a047c57985d10c961aac36b8381037e) (ReplayFast.packedGroup 6 0x1fd628987dd0022111421f8079013217f42ad85350a661fd46b849dd89862772424c4b1025e26fc4ff84c51091280e320863f14053a06234851a9abf281c2888a00937f135c26188468fbb26fc74085ad0ab6158430f86210a6a14cc2578d5f025604cc03d87dd00593a064df8bdd10ae28524f4c5d913d139f61ae835f00fa348a739c07b00fa0d7a6d7c877098a2c6242bc4d70986134c42b4d73816202ec10a8c3c9ae3348c0168d37832e2572691c317063200b2686c07b00f2073a633c62d1ae12cce320863f166528de28284fb146d2ede7b28444937f26fc553c49517ce3cb40cd84f708d22c8428d49bf976e319c55389bf0ba2174c4d049bf937e17645784c6798ce34343718b370c8218b4596caf3168e1dac2028729165934365db8aa69a0f130c2698ac098cf130c26b84b1025e21d260ecc1d0ba2174c4cf4c1d937a17645774bdd825e12c2553c43f088a17f42ad85610c3e18845538d5e976f01fc00f846918e61464590c0c703f235aa40ec6d108750c8e3208b34856b18b432d871f1ace1b0419182b5010220724f9c23f0875227e3a586c98dd60e0a273c2ab06490d8e699875f0c261e3a119c60b0d91007e5db84e7023a284c0088bb704663d9c00f889f046708cc08e8bb70c5a0ffc59a8b210c8213ec6864233976e27cc008811d04663d9c60c801f8952007c03f8363051e349a119c3ff04662d1c59a8b2909f618c45ee4b21937e175c59f49b78c5a1a9c3558d670c96184419041b98a0e06e23f4c5d700351b561228d06827f04fc60e411d976e139c08e8a150daa1fa444fcc191ee200423f4c6d5002218b408e8bb70fd2319c2e7862309160ffc590889f136e2fc2633c62309162edc08e8b2107fe2d041198361030e319c44fc63f0ed63cac59b47e98c5a18fc69187e91682173c590865b113e2ba466d489f860a297a00dc24500351fa64f9889f062e1fa2691c62d0c7e0ffc1888f710fd22d042e78b210cb61dac5f88729050227041b08245030e336c7a68b36964313ec59b47e9846612bc22381c506c11b56008811d176e1b5446f83ff17e20a041b188df0c5a18fc2e7876b0e52196c6b387e907fe12bc08a8b21165b348c5954b2197c629423f4c3ff11be2fc414087e895d3091412188fc8fd31fa425748b5809203a404f46d5976e04740088b211ed60d8c5a084af0fd204547bd844701023d9c46f801f1eae22d4160823504922ba421483970c76189418183230daa1aa44758d731559237e27d850711bd2c86316811d176e18fc1ff8d37165a26e427d85d30ed61ca46918b20964f134c4f047e986221fa4082836095cf130c5004ae58132111a553c1c5095d25761b0835d05d20a7244fc01f13e610d4119889f088e10a4188809915d1227e4f984350466111c21483610132065c6ac411d823a29ba3f5c0cb1ec51e8627d8507113d1d1e2828a3e8dc713ec2828ae6823b2edc08e84e7884e0e542548010823b1b8c0088bb70fd62c9c73987a1023a1b14313898f1186134c2c68a871ee20fd208ec5cf0c4e18fc1ff874717e2176c14084a90c4e1dac39483ff0916188c24b835b06c210a41b2818708fa139c4ae811c8f4336bc29585cf0d8a13ec4da87a112bb18c458d47a1848a34cc2c6859b158612041fa43638c4612641b187a106c124d627d88888dc700443f58bb712ba24d445d8aa70dc62a92553caa507fe3d5c1198aa1154e18bc5ee4935976e1fac0088ae5126a39ce7b58f7b183124d65db87eb12ba0044313863f07fe24d459789bb0ba61dac3948d23164524d61ff8f57046624d45ee8d6f8c5e18c45924bdd8952122c30f86230ab60d842c681871ade18f2572c01117ba3dac7bd8f67003e01fc4738f57088e23a444888b50c5e165c160863d046a09245724bdd9a6e239a572cd2717ba1d7a4aec01112ba2b9437184fb165d36be60c845f1b7610a2572c4fb11c125764ae84fb1541257627d895d165e08ce21a8f530465257627d8935965e26d47ab8b310c5e12a430f86230ab60d6c2c6836512ba0bd402d47eb802236bc5db85070c4e18fc2e7876d0e5e0ffc3f583ff0c4e173c31f864b0de214ac3518281035e35d41b28363126a2b921b1c623092e12647aa83629ce303240d34daf976e00446d784271b770e54254478184061e026d7c0111b5e3dac6dd8f5c9bbb3c8c4084dc78c420d6a6ddcf7b1ece06bc00f807f088e22d416082491ed136be0d78f5d1a6f27cc21a84470852032c05c80c90466027c00a88109a0f196c66dcd67157a0c8a633c5d3138131066a9858695cb173c572480990123a825eec6cf157a0c925dbce8700212e8e188836d06b52b9631f862d0eda1aa457248c58a0a141c4624b49822a39d2593c4c311b52c36282850711912b960dc8abd822a12ba551c5050a0e226a540c49513370134257401b8c5a266a008c01b00222c4a4d2cb0309fe2b62119c2330539232e27d89a4900313ec28388ca823b34fc3a582f30ebe0474302465f89f6200202dc65f0c79004602d8aa3002227ce22f8429072e341a008c05b003627cc5518a81162a18b431f801b00b61b1458184fb002210d44d684290ba611ac2938b0f0c5e2af2540c01f084e00ac014843517ba2a02551c01b13e6016c5518b0307fe13ec5724ae980fe032c064840f005a0ddc18c835a95cb173c31f862d15c3)))) (q (q (ReplayFast.packedGroup 6 0x12c457a42a5854a0df27b9c64313a13dc6320864314f53dae2f085c89ecf07ac75082149ea301ec03e836085373d4414d4ee39dc618127b2c1f906b93d8e28189509ec338b427a4f558a62157a544c5030a0a2a227a9c4231e9f14cc2ad4f4d8c06110a7a5c5a10b2a25a251bc199146d0c06065830093fb02d44fe4d93818e364a180c0b90601375601e8dd4853f089414f414b83de042c0a54e3f804e38fa7a4c4270a66157a7a1c0fb02853d0617482a09e7f16dc1434f3d872a108279bc1c5096128a62698a288da31b4418f41bb8c5a06ea797c2ed04c93cae17885ee9e1f2a0c1b38a5e8ddb1bb46d84d59882a10fa580c49d03322c043ee84f6960313c4279842303323562246c231091a2c02514ca29099a28ba23bc93b08ee250a77cc63906261892779c03300c13b46566859712793b0e48e892906ce24ca603cc0716e23bcc6384eb7847e36c2086c33d021a1892750c0b7016a0dd2189c3131d4137160fb8182980f37146034ea1862a00b274ac46309110bbe177826490ab133426b88549d13135443d4e838a06141456c4dc584f209b45bd4d798bf20b026b7cb95198a09cc64f4d379a4e00b4672c12b0955336e53a8db113f5307604e844294873cac521487990f2144443a4c07991a3bcc5c14be98172032410a4bd184163b42590c1eb06e926be4d78c8d04ee2e0a58cc3b119c929463188956946f12742794a159ade18f2508c36717a126be13a827f16f526ae29882930b9217c42ad49a39cc63cec24d8422908318cc508483d907a12f4268883e907b268c264883c897f26ac4d784bf108127a64f4811c93ef066c27b49b38c3612a24ccc0b7016a0dda47ac52b0b71224e171837690ef18e42c2486b8c7e2c4a361c3a30d851eae12288928dab26643b546c387422aca118c48f13ed006e26184d710d9004600d801104623d7232fc50316150aa626687aa80370aa4008c6c30c4612a400d80110c2b1334589413f892223d200dc13f0c7e1b0c1888a370c2a144c32f86d509f621ac00d89b48dab197c30a813f0b9e18fc36183030c461b54424c4c313611b5631486d48cbf212430aca371b5a185409f86c30606291c2e7863f0b7b18a42de4615954e04fe50a852b0b9e18fc36183110c5204fc4c089af0c6e185432f89b2827f285400885cf0c7e1b0c18883170606188c3148231048a336c32d84fb146e2c645288e5f04aa12bc0978877183a0d0c09f4a378c2a1b0a119c2330aa114e629c8f0e8e93173c31f8629048a196c6b387391d111b0e3a48f590d851d2636184d709862c8451b84fb0c821d245f48bdd107d2fa62e78629048a196c6b38325168f04542584b2190921b0c553c4c31e8a27ba523c4c3099a268a51bc749154e1b0c516c4c31635006e2eb801b162e14ac2698a11146e28b408e8df29423091431486171187122c254401b89862c5c523863f00351b0e4618a1509f6190400889bd0d86061c27d8641137a18a43b587291b8a2caa361c62906ba0d8455689c106ca0a0432586f10d8635e4797887b01023a0a461c011154e2cda435c6310c66291a3a7c4c309ae21aa3a4c011056b13345f4401180220aa61188b408023270458a8503137a18a43f9864b0dae00441888a150e2e297a008cb47162a0ad44de86290fe6140c38f873b0ed61ca432586c3142a2ab459b824505523a8457983a115a21d240c3874f0a1e00423a4c9bd06c20a04603896e856b185415a89c08c2b188c59042b58fe618a44de8b150a06192c361819b06c20a0415a8a111552301c4b542b583360d844ae801d002e0a041ae8d371d6e26f43f98b150a0608c40cd8629142a091446182b51e92192c502858d060a0ffc3618af314be3cec159861506de146c70584630e9126f62eb85cf137920262ce89148943128425188089d133a842528324855318fc1544617860a185a69bc0271a6d391604c81d08e7b091439e4dad8a0613ec5814c1d9d2a053c013831912b91cf639e8978980f091417a82b28553101415442b5848a0ad2465c50311952c860cd8e6309ee2c84740499d8c7e26725b0c50309f62bfa599c50309f627c22ddc71f0a5616ea23dc46b0e8a10a2062c47b018916f61228ec28837106c2de4b2d87260f2256ac629180d281631f862b1aae2d82501c4b91b5927f6064848893d311a421249a59aa21c0a4ccc72909c525d674084f68feb0d84744835c8f93141428189e284631fd43e482308fe718fc5a347c983361fcc3e4862309ee10d43eec469084508c64cc8231140a1f744f884bd13f908c64f482310c4239e2118c7dd0fea26640dd823113f6280c4d2876d0e5e25d24ccc7f513322b5459b4ae1860a319a56ac7dd134a18b45998c1d165926664cc8ad4850b087432986bd05092b5626687dd160526663fa84cd15aa1f744cc86410c5a2694589840515c12b563ee8ad8934b140c4d249e98fba2bd24ccc9990bb217444d4499995aa174c4cc49759c8a061c3e4cef90f9108c611889e912e9391672289ed080a284a3a7c48f0e9d3cd60e581cf01ce028a191c63f06453cc629a824c9e5b0c5c1ad4f2b899628ba785c3050c660ca277cc6210a6a25723fac7f50fe6066c5908edb0a352c8605d8b209db7118c208843e9dab348c1ad4ed389f62c0275bc07b004625723fac7dd0a261fd4008c0111be535c6319862f14b1) (q (ReplayFast.packedGroup 6 0xce631f862719521db432d875f0e46359c25e84a7101d07fe08f8338827320c403e87bd187e20842ce87be82373fac61e8feb02721ea45f3879d0f1a1f1c7f68be70f9e1e140ff8be50686046c70687c4823707fc7f68ba506923fb405e80bb00f201ec08d8bd306960dd45d447b1880a2fc23d4c7b11f1604e47f588310042004c03e81350faa1ea42c78c3f0fad1ec67c581391fd600840098dff026a1ea63e8879d0f961f6c20287968f4b12047f447958b3a1ec209ccfeb00fe04e43ca87a51be63fba3d2c07900f62f9c7f681c90f47141c28187a28f2b04e47f5807900f61e5427d87f11fda0724283879e8f2b04e47f588310042004c2d0879500f201ec0e485070f311dfe3df8dff0f7504e63bf8139002600840d7813509611e5e03f807900f62eac5ed8c43036e2ed23bfcfeb106230f43bf84c90f491e5661e81348f231ea42ce879882733fac41880790042004c03d81390392202c009802102723fc47f5807900f607243c688310c4e01f45d28bdb0f22163c3ca8c3f0f2e18fc2da874b0eda319c32d875f0e460c1c1828d67094e1f9470687e08f2b1e5426888069fe320c47f58013004204e46ff807900f607243c686270f2e2eb4405c77f09a21e8a3cbc80b09a21e5a5d6cbdb174a37fc05f80bd00f201ec31f85b70b6a2eb432d8d67064a08d463485ee97b701fc03c807b17562f6a3c8c79109a2200a7f7c50509f61fea3dec7bd10613fb65f38021002604e27f5c0bb016208527f4c07f00f2110239fc07900fa0b1233ec2d50cf9169630e86210b05018e01885a500c61cfc33648058a0e2012637c27704fe09f4637489f8a0e190c101889e9c1b01f403d8e0c9fcf01fc03e85cc9fcb01fc03d84f51fc702fc05d851a863700ac014831a9fc318fc2e8850d0e952c76014849b09ee2c742784fdf85760b8c1b081f101993f763248c918b3a3242466c5070a062332470c50711c13f6e7ec828f1da93f6601681a31cf937fe03e807f1bfd3f5e1498f09058a03a40504fd58a6a09242af430b8616045c1904fd385e217223c7c78f13f106066f781808f1f0e8c4f545538f1e184c2a94d4d89da35327e8c0fb0289239e473824311212f663198bd908753f3e309831e9f9b0d8c1dc464f8c9e3e9a755c5d71d553f2e6cd8dfc9f9302541634fc58e021bd27d1c1e31e85273e06e89ce9ed7007c278499d8b9e267272cc6331cb1219626b88649ecb01047d1439581220b1a19cc50b18cd07d631f852b1e0105361ca84e90851043619c833d03ea04340a64f1189ee3c442784eab848a08ca644c28f06c12dd65ba83db19113246121823298f711c47554c7588323cea5bbc1f31ec91d5663a875516ed31d663a827304de31ea63acc7504f2324200ec01d002e3b52072c04301c930fe29b8f6a97633f1461f8bb09cff10f40248e7e9f8f178471b4fc5836e2ec27c7cccf0ad2324a6d9c4b71f1d0e9e01b838908620e9c031c0d100c50bae17582a09a3f11841e34d13869a0d9c6d94cab98ee3214662826d193d31de63b827b04e2323263bcc7704ea31c2654c62b0a161d2a651cca31952344c2b68d1e99473f14651856519553f162b485671a292ec65dc81b1176130fe0da8c3e9f87258c486824511f9282611f8241141125c64b889c5047e25fa4b8c243048225c2199c26904ca0ccc1174fc1806202127dfc10102853ca626d81a6869f00c4030430d861a0d3a58ec1f3034919d637f867485cf011c2ad8252845708ac1738262960b3ca402380b71b29000e02280028e1303b410a46b7963a2c122d1c467071e0f2212ec56704ba1adc39f85a28ae715cc75c855e86c71c242ee432b80a2014c195423386c61824119436386c618f27dec0db05f2018a7ddc44b08f10e5e30f84f309ee0e5c3ee483d88d2108225fc83d097d3ee629b85848b7718a42dd405980b239f4085802c9f6f15b42b38ce695df2cf42ea8aee9f6b0a5c14580109f6707140d34f85806603f40d880d9031a3e140304fb1865a0f24596802b0666099a7d7c1e5096a3d0a7d6c4591dd53eae22684b71dd53ea63488d5102493e9e229838d0765388e1f184311c453e960858efa8d0b00cc3424fa3870e0f3c25283a49f4303ac22f843d014200642104f9f8a621722781cf030dd520be29b8e54902b20bc26188149f3b14143a54f038dbe3c0a7cdc11f17c53e6609784aa9e070c1c1a74d579aae3c0a194c30d06ce0ca27cbc3111ca5346668c855e9f2b39541498dc69f2717e416345818b020bba772c0391dc93e3e0ab8f8e9f23027422248f58b9e23d2400c5031001353e0fc8d4e8077035401d4c8f8c5a323a0b5c10302d53c063168f008bbf01dc2ef467d80a219f2003c051000d3e3e0eb8f42939f0f7c01b806089cf011c37442af855e139a158c9cf1b690abe32282af05621b22273c74b0cb61bac6b384e70705279631489e49d7b18a475e4d7f89fe196a6b4cd7f1ad236d272cce590c793aae1728eaa9f1b172469a858a9f1701e403f84449f1301ec03f84f681cb03940514f878c42186419d4f858d3a19925a1c1f906e9290e2db8b42945328a45214f839a1a04bc6b94f818a6a09242ae4f7f83ce0dca787cf0f15593df629a855e9ef700b40cb8e7c9ef30b1416382fd054127c614182b28e631cc44f884ff13c53dde57a8d0709622b440978e8886fb) (ReplayFast.packedGroup 6 0x1f9c036473d8e7a243c777c241048625e2769ccf71f6e327a75fc61f0b8d399625b8fa690b3215c26288588c1f183c19049159236133448a4ddf981e377c7d34e058b5a381255fc2931f3d06e60dc85071cc9135642b887309aa2afa59ec61d0c4216124dec9bd1372174c59e4ead8952187c2af46dd8406062436e49cd8c82190c4e64ea983120c3274fc17104212676314899c9d2f07cc0d446dd86ce1b741864e818c6632ba382c6270e0903b607684de9cc718bc2cb863c91a713344694e499e060dfa702ce050ab504ee01480190275381e2f68e369c0b39746ffc24b0ac137ae1f6855a9bc720941768b9c9b9f2744459811f14e9219e43388ba861b0d9c186486786ce22c2431c8630b9e219a6dfc4cd15b136be450820313a90b5616c82d519150cf61a3833c8c6f18dc52f4da9825204c40164d6b9ce635aa194c0f50651058e0ea8162963b105458e49f18ba627c26ccc1ed04292c060138b009adf141c7244c0f88a6303a3dec44d0f79000e0b68002869f03441a74b2185c62c82699c15b1f5d2ad62598fac940b071c55a41ad83de06b2273c05709cd18ae2ea8a048c1f18ac3074b01802a2c023a7c74f1b5d04762d8811c92bf166c4af4d2d81ce3bfa374c04d0dd1328e0ee8fbe98df0a9c7e04c4f89da1d0a338c0d50ce10ed61e883b4973b186c7024b97972e0f6c1ea83cf17312e5e5cb83e307ba2e725cbcd0507d22e5a625c6190c4226ba624c133025614e2134c2ed04d1310e5d782c6987b3d3c2ad861f0a6a12bc72f8f6e86b30d647ba8d228dab14040c486d4865311943fd4221865208841a6426b84d634941ad4be59532047c45d42b78106143469682b697c314c473c8f7687270c6c1c9433d86760cf4176822e84d70bb41354bdb83120c3239dc6330e3f189c6cc4675807a0e9433a80868aa318b438f864b0e761b5c7e7855097a7202c30f8e6a976b015432e4bb195a2130c5604baf849e373c1294bad9bee17325d5c1650eed058e0b18f849753125420c8f11095d1b1e2c7862f0d8d1fc622b87f087830e4c1e04ba7886611342c447d585721f525d2c7030cca0ecc0558060950f0d9c5434b7984fa152c0328be107512dbe22f842096db03f43424b69839a01240e5460d809a012c0e7454f8cb618342a74b679bd63cac1ad4b658baa174459f4afb820a069a414c04910512ad60738a8f809202824d7c3930789268629f880a931f263c4d08b6904de313a4d0c27904da2d9a4c7cc4b16ca09cc624465d876a116c32e498985260b122ddc5cf0b7521a63168d3e90cb3f1c61f85171ddd20be2f0882e90bf1794703485b8c1a34ca42ac481088d20e601480190269133e26b84ce906b117c21e842490671334432482d80fe11a475444cf898a133c57d47898f1221a425d88728f1313343c4482790b6133442f48258c36188c19d482185de172240dc6870245206673189f716ee3a02407c2930b9920361988376901710642e648078a063b4a401c43f088a1ffe075809e8ff70bc475647f7820a3eca3f8c3891d3d1f9e05b82628fcb130c2668a8e8fc3118c6fa47db8b6e1b9a3ebc22b1aee0b12117c22f04c91f560238dcc8fa30fc42bd8e97078d1f1607b87c48f9f11a46a647cb88e2146a3e3c5630b451f161728da88f8703640b480608f7f0b5c79f47bd879a38223ddc04704a614bc17347b983f2146a3dbc1d9059e1cd23dac38f1a811ece0f48de28dcf0b5c373414d88d205323d4c4ed0d891e9e26988548f4720d426688368f3f175c2ea89a08f3b2ec45d3479994ae2a941b38a7c8f2f263c4c1836713110ed61c383b48cfb01d433e4795802e0282169c0d105a51e46024813a8f1b10b47dd478588de0f2223ccdbf08f11dfe21e8bee8eab2ddc00f47238bc23ee2003c6cb000e185e00583b28b7309dc6428c9f04de2e5213bc5b904ee09c45b845b998e209f45bd45b586c207c41ad4595935e35ba28cc5950a3116862818507110d165610282011105146641c82031065046e28c8fe50199008e3aa811b18de008c3aa811b18de2dba1a5c54b15690ce653c8a4f06ce2a7208dc75504f609f41388b78804709d45b640138f86046c0118013004a3d5c3f34025817a02ec70683771ce5004e41885a10236004c01285d10fee1e943fe40259bfe20b2009c013106213ec011811b0c82189c4138c69046a2ebc3ef40239062165c08d85410efe004c2ca87b30f4a1ed420285d10a5a13ec01180bd0ac609943208627017e01fc012858d0ed61d042dc85db0792328a09cc6330c2d046e41887c30b3a2092009c1390696046c03d8013004204ec03c81cc823720c45f3833917ce04e408a87d1023604bc3d38f8b0ff6141c41886271bfe206c31f85d1094e08d42aa44a78b1a15821a5c139023620c41a5812f1fca1ffa09cc139017602c46868212869702ec0588212867320642ce87b8827304e441884c3101904e609c87df067220c45f384cd10621edc2cb8806867320c46ff807900f607245f3862718d208d419c834b0f321684760879e869718fc03c807b03921e8c5d28797175a16d408f8bb1175e0d0470687e4867320c45f38ebe827301e403d81c910621e445f3883102720ce408f834a86730ce44184139906204e419cc7950fa904e609c8797174a01e403d81c917ce1e8c41885b506720d2e401859d0f6d))) (q (ReplayFast.packedGroup 6 0xb2612c12b1805308e282850315a5254e2618952967f18fc59f4137820a04da60fc6d91e152ece04e81cc950f08ac6204a61823e32ba2f6cbb30ebd17ae2f585ed0199287e60f8a1f183e2a1c5304c1f94d20d9c518458b8b1638da60bce77067d2fee3148bd4958b165c56248418a56210245ec5070a0a22f2501cc2f171633546698bfb199e00cc5014bcb816e35122bbcce7179e33cc6788c310aee33825e4cbcb179210bc2168bc4979333742198bc897972f2c675843119bd15fe2bf81ce982b18b469c4c1388762f8c11a81150c6b3a4431a82e6902b18c438f42f9902a0be2036c81500d916a640a85a8893b205424e4c11902a30aa374c8150dd1303640a8da8981720547024c09902a3122194c8150651301640a8c3c86b320541ac4bad902a2eb2416c815105914e640a853890bf205442f47c5902a1f123fdc8150ff5300e40a8ee6980320547ef4bff902a3f6a5fec8151df12fe640a8fd897eb205472e411b902a046a5f5c8151ed12f4640a8ed49673205463d4b05902a3dea57ec81517a12b2e40a8d368627205418940c5902a0312563c8151a452b0e40a8e7c9567205474e4a9b902a3aba521c8151bb527de40a8e4092cf2054705493b902a3792066c815019900b640a802c9273205469348539566134442948778b0239522c5cd530b15216629b8f8c8fcf027416247d18b3a163c49c47bb8c822b0c7438af48167205473581a11cce10646b184850166217c14b85ca8d87205473581a31cce10641ab8bad0b96382c2428697811e110a33ec2931b8e203a32ec62313ed177e55d86c3158d16663128581902a37da26ac85909a915fe7bf81d08afb190469d4577897238c22b6c26110ed13a61c383a4895b1754196444d989a320c2908c80877309bc60f438589b61082152c367054a0d32196c6411afd0bbe1828e8085cf027416341e3815201820afcd911945051e2ea85291aad051663f856d190d0506653861f1ccd04f614c836082230a4c734835f0c420c440fc87691ca903e607c81111672167c56541118b32164c56340f99276258c2c88966816711f4242811a80db01ec0594007808e088c003806d016e3ad407c87d10f7503e60238223000e01b405b8eb50aee011c003806d016e3ad411187e71e32011c003806d016e3ad41118dd680af13a42348f3c800f30b4003857d02ee177c09e82230afe3c847978a42800f088c02382530b5a001c088845b0bbe12dc111865d05de3aec790804704ca02dc6ca82531f3e055405e83270796015c2c082e70a66397407c81450d321c2c2408fa71c120ee470785651a150446003865d1e42011c1118265016e36540aa82c9064e3cbc75d8f050bbe04f4088824d0546051c5218581028235241f7869718ca331c67c865901be0bea0a3c3f30fa234146638cf917fe32d422880e301f619f2088c0470446094c08885ad0283197479080470446099405b8d9504a6055405e83271e5e177c09e8057148616046a483ef05ce397407c815f0282078c6314111844619741778ebb1e42011c13280b71b2a094c7cf81550196031c05e8f2f0bbe04f402b86911aa237b41f78d471f5a290c6a4832d05ce187c2998e5d01f2044c2408e0f0a3604440d7877717d6147c6004007844619741778ebb1e42011c13280b71b2a094c7cf854102aa0b2406583271e5e3c142ef83cb095a0fcc3e880071a2e332c6018d011972342407180fb094a01040f1867d0282345434886f707520eb41c2842b0845001e25b8147153633fc6648cb71a22078c0718075089a001a0a3cfd1028e078c5fe4a9b870e1a4434c86f70e160ea47d58c08895b088c32e82ef1d763c840238265016e36541298f9f0a82055406580bd064e3cbc78285df027a0f2c02b8a431a920cb4173861f1cba12b47d880f902262a6c5fc8cc91996129425b8afc95372a6c6018d011a1231b4252837b17e92a6e25b81450d221a6437b870b1f4e2c1467f8c6b06f61f9454d4b05870e2ad41d48c05181613b43ec47898c623db2267c4cf0f11177e111857d185a177c3dd8223008e015c79082650292094c05e8e5d05cd290e7c382e68cbb30b42bf45df985a088c3dd8c2d1bda0fbc23f848104463c147908ebb04ca3cbc17780c70a360b241e58047049a094c1738ecd0a663e1c2118d490bbe30546068c11182e304c2b28a428bbf2c14619865d1852308c6128c270aca037c02a85de986707640ed8c32960b147c61d465d8cba147c61b465d9eb6015403a8b050b6e037c61c865d186937b6616858184460fd42c086050f763ae2616c5ad1bd930ae6d484ac8753129402083a8960b308c61685b7185516a6312849d893a126c016457f84461eea2bec0471b2a02dc75a82230afe15de2bb857d05cd15fe2d487d10afd16a658280471b2a02dc75a82230b52094a2bfc0471b2a02dc75a82230afe0b9a0afc1d702be05027d6c2231e5e3aec7d64f1984463c641294d15889a11442258d148cfb078c33e4ded808e37b27d6c223008e015c7398ed51e9e094a7c2c80f08d639527bac04b04a53dbe3218a829e7f02e405a851a9e6714fc14885c89e570a4c1614e3d8c5a142c08f85548b5316a478c4e39893a044a718c7bd1c7a38c217cc07d1e65000616680db00023ef213fc0db04fe0be471c486790ce22ca781c51115813bfe00f8e5a8fcf) (q (ReplayFast.packedGroup 6 0xa8615085f901060a8417e858d0002321c095825f095637cc41987f4895700042c680830256251c15082fd04be0bfc64380130f2a290c2da828f18722faa150c0830002251c6438ec10b1a12ac2cb812b00260a845f58baf00560a3c415899917a112ae0418001128e321c160828f00262fac150c58d1871097e311861d1dba2cf2000cc870106251c09580130b1a00042558ec10c0617dc0c088ad0456097c268418193661612000c6030001053e00b82a11b7233346588c930a9616dc1388960800304ac0a7808306e2321c760813f0682120424385630796163400081808b4b09d43584001905632f41518ab1175e08ac023859500010606095814f01060dc46438ec1027e0d0465e8481090e158c1e58c7d04f6060228cc2cd0d61060665e82a315620b1c1158e3500030004649414f990e11fc243894701063b040a7860303021eb41298baf1e6e35820c0c5f70c06004c25582c1058e0a2c14780970b4a30da0a7c083190e251c09583410c0611fc24384811d82004c2c68ab104560a2c14781811e46094c023804d150216540a741818026121c2408ab1045611fc1638c771052028471a8e75002a053e28981810a3208440a78c3d18bd06060c081848b4b004c2c68acb12720ef41cc85a50ea91fd600f8c4f0fe9231602681c8845b08ac131822d0b6922b6115826304460b0200ec0130b6a064c15d801d153607323edc58d0c0a004c0418a4305fa158c151812b0456098c116802b043216d4211813f06e2334c6688cd9196211443ed42eb85d61342000c00117151eb600b860d0f5a13447da806c800f0fbc00385868f2b11fc06585e71862181413187950fad22a60d08968912b068444a84f50c462dda44ac1a109ed222e014801517a22b0c145819d0199221600f84f4803b004c2c6801d167a0d7200ec22b003a36e23facb770fe921f62618a2290db163c43644ff93b62b4c27f8afe867b140c5494083990e020c4ab8947002639e419e861f19ca2fd23a8cae51e6239e2041c947190e1d4404148418b1e167449647518b1a39e425885350ea21582404c4cd161d1d260258cca8d6f252c35b465b89862862323c5050a0628ca2d0c503153113262668a44894318146bb85868837140c28388a883eb14142838884827f04ac3cc859d154a04fc1b3891c827f24a42ce8a7c8107020c09f81f50b3a141c44a41f58a0e21f209fcc87027e1674462858d0b2e233209fc13f03ea141c44541f5990e07d420d84a110fe143448144a18c8e091442084a10991106e4a0850d111907d62c685970b4104fe09585071101020e041841b027e07d42ce8c870b1a165c26689a683eb319447c413f990e16342e985d70b2e13345834083810604fc2ce89ba827f196c319887d11f223b447d81f5060a18fc0ff8c67022a23cc73a813f11ed196e095897f0b3a23ba041c12b0682093c64386270b1a196c52a80830e92167450589f3047e1b5c5a7864a8e9304ac1a0865b190e163452a80830e92242c4b0863f12a51d2609583410cb6321c2c68a550106093c4e287e9048a2d3a041c24f02561d242ce89711472020c45647499102240448b8913048a020e0418bbe8cb7321c313858d12da1d2c32d86eb1ace165c3a488090b3a27cc4ea8daf1b81202648787e9060a319c445811f12911d2648c87491011165e2408df31d0e165a4a9c7e912a5271626189068c1f0c1408f83a30c1d1d2631f812b0e9216744b889c51c7a22b23a4c9010e92245a52acf1f167525b631f896d167d20260958809148124660958a550b3a2462558ccb9058126566358e7493232ac44c885d113292ac62e985d9156120ce21f8d590a26007a0cfc49d033e13da29cc5390b09208604a84428f5b012c02681d083332bf40e841498292049c0cc45978d8a0fd2264c93f0a1a221a253c4cd18690cf600a84a70b1a3d3c009855b0c3e186426441359d762082095cc8712ae004c2c6813515ee0cf473c8f4f0c3e186409584ae867b31ec2cb813517ba251a09acc7b190e255c65b89471cf2187c30c833d026a12ba19ec58d0f5a0cf22cbc8330b2e133426b883a996f255c65b894798f61334261894695ef129c4ab494795ee165c4a34cdd8ba238f2665c09f0d663b8a09ac103026a01342534cc98fba007a663c9fd1af532e641582c2996f16347a78013196d321e63d8c86996f346c2ad83338a6a3032170c2e1066532d6242847d0199321e7a58ed098f73d5c4ab4c6d817203241094b3b81ca0ff2562c5d51f3925a624e84f88d6f13344b486b69297163c2ce84cd129525a62cb894892bf24dc4b28597167524de2c7859d12d11f464af87d112be2b1449b4c6b892a3c42632c5cf11f509f65c5827d18f9318e24a8624989336241fc4c418a0a27b261ec15910f130ee49c8bfc98730ff402284b0985330a42584c3788fe121c06644418136110261ac4c3128d255e261895698670db41b780cc954b24cc2ce8aa492af2c8c2ce8956981312a424b8c0d096127be289851b03e613da255c61f181212aa096c12d1c89211e22184f1011e1272268c2c11eea0b0a264c6e9095d12f625e8845099227ba25ec4bd09a2211a618c5e7077e161a43ac4c309ae21d21e0c461078130be0fc80cc985b190c4f24c2b8c46397c189412b82561ba215bc5d9056d30a60998aca8333066471c4c278256) (ReplayFast.packedGroup 6 0xb1c0408d6f030e0d74310855e8d6b003c35a80ff0d621d0c28087a68ed303fc00786b114261ad43a18501060a18cc0008797116d1d0e0078a13060a1ad431980010c7a32bc3af86cf0e861e8c08f87688f47238c31980010c7a1d7c36787a314251d0e31980010e86284a3d1c75511191e5e5308a948d631ac4000800f14262f6411a86330c7a1d7c36787970f461eb47cd87811efa31a41798341129a099c6558c070b5a1e6c16347ad801e1ad43d187a7899a233a3d1c001001e284c5ec82350c6618f43af86cf17c6045468c8797801e1e8c00786b516ca18cc000863d0ebe1b3c509879711a63e6c57c47978f2e1e8e2618ade8f2f18cc000863d0ebe1b3c5098be3022a39d431980010c7a1d84313832d162d1ad6007863300021ac431e875f0eca1b3c37886b51826284a36ac19b072d1ad6266800f0d6a2c4c7c186d48d6b003c35a8af88eeb190c38f46b5801e2bc400780ff025e18cc000863d0ec2189c5b2832d1cea2cd2358c00f15550a162028284872b1cfc521839501991a166058f76850b393447a8e4705ae0a1231bcbe71fdd003e0078637154e134c74585ad13b918de007800117b208d4756856d15e914d67bb824d9cf212042b6853515ca3064126462b8a0a29aa041c633000218f43af86cf16922f8a007c0ff0002020c5538155001e0aa2138c12f1ea2124c6064083800203fc1a08bdd0c6618f43af86cf02aa18ac13884b11d0e37cc2548481022a1b140a6801f17c60fdc3d081730c6e020a138cac9001e09c431b462b8c6618f43af862b001e2a8c31b462b8c4e235c358862b09862b6a31bc63f0b9e1cea280cf8b1faa3022263c5a307ed128e31f863689270c5c14783610b6a2bea07fc0ff09ae130c43840ff89ae03fc261884a868718fc152c7890e3d03fe31980010c7a1d7c36787ad054a18fc25f85d30e7603fc2518be3097903fe3d68001054a12fc26b84bd0c6618f43af86cf13e620ea007c6330c7a1d7c3678be317b200fc3ae86d9060a0cac35a863f0c4e173c2958e4d159e08f407f8ca90e761d5c185862b0a020e2c32a800f09261bfc26383a4854b135c1a182a50c660004108863d0ebe1b3c3cb87a70f461a14266863f0002080c2838c610e7616b4431468590863e6c42642a580020a9426b87ad0d0903fe01f863d0ebe1ad431f86270a563934567823d0eae03fc1c587750eed1a1634284cd10891a16319863d0eca1bc43af86cf0c7e304c41385d10d091eb60008797937e1e5631987438c7a1d7c3678b4717c50a9626b84c3109d09ee21d8001054a1d0c4f9827a854b23ec15289248ed32c1c4a68755848610ea3a1c6330876016c1368f0a8dcf1d0c00f46d59eee16b42b68c0b1f02092c612401d84e60072358c8a11fc2279a342c5050e7518de2e988968a130344284400787e6001a010c021111518ae3168fe081f31f4407c45e98c6218da2f3c0d118dd128630384a08adb16b42b0453b8a7615b22ddc0f51b3116960148b00855f18b415745838c861b522b1c63f1775153e314854e8703141c1c04035806a2de228cc0791801142601e8e228273189c09c44ab8c7e16ea250c64510b511460b38b6c885f037c3db43bf9ce62fe21dec1670d090166739805885d7190c76442db8a1218aa150ce7317fd09f67398bd084f70d9c4c342719d0e1e82131ccd70f32175c3cb425d8a0e233a116c4fb11c1086e27d850711b9074e2818a40829f140c282893e827f0afc74940e3899a270a057c0af113a142444d40af8a1614344f1408386e21e6450d8daf18a900060418c87128e004c0008c0b093212a2000c00112bd00761668fbc8003020c0008c871d82158c0958341003a17a4057813f06e2038a057c01d0bd2020c6438ec1029e04ac10d858d000208b42fc80af04a6074c6b0825783e21da2057cae5015d074e5d78253057a3cb2057c3410032025c0238cc90b2a2f244a2401d829e086c041800102560d046438ec1003a04fc1b880ae829f251c10d8083000204ac1a08c871d82158c12b813f06e2074c09580830002321c4a3821b04ae0dc41a08ec1027e31f41e58cd9029e324c138825d0a9633320a7c12b010616340008c87128e086c12b837106823b0409f8cd319b21144302814f05fe0bf42b182a30456098c3eb87e71962009c01582190a761f6c37380c9077e16dc0a9858319a2186c21387dd1f3213cc6ca8ed704fa280a12bc58d002600742f385e90bf23e4c160809701220a3c0668acb12720ef42578f99189100762c680130c0a0bf412f822d1862161c52183bd003908b6116822b04c60ddc796421b810600040958341190e3b042b182a1027e0dc410d80af03a717a4071c5f919a60a8c65e88ad05d6038c6498219059a1692057ccd30b1a0f2c00986050942336417e82ff1b7a0ae46bb83bf08a203345e18cb11926074c03880d705ae014c057842b086610bc5f78cfa8437086c2f4812b010600041508371190e3b0409f834118fa334c2b185f9054632f445682eb01c609ec64982190a31086e09580830b1a00041508371128e321c760813f068231f4302814f0b2e04ac041858d00020a841b88341190e3b0409f8cd319b2114430282ff0ac6004c3ca87db0142290c6498bc303a60b6c138821b00e2035c12b414f85fa336463e8ec10b1a005c0a78db91ef233442c3809b17dd))))) (q (q (q (ReplayFast.packedGroup 6 0x64608f83250a9a207a08bc36505e6016a057c50503220cac09580af06d2064409585d50692189c75582330e0a153c1238115073639d418e892506461c7c3b586310e82236c4098b291636045c142431d8e0a045473a8eab11f20c721b4c5d5122a19047438a06815f064409580af02561754648836886570dac0c8812b0baa2744551832a86d70644282836a8a1b14dc5fe436b8baa32440958705022a0dac73a8f7112510dae2ea812b06d3153c1d189508657190c48a431d9d56361c38f40af8baa02bc48b854e861717541d1854e83230c2c0c8859d147e24b44f6430b861614342ea819119222292185c5d5032216742a783a3109a32442ea859d001e17b4777892513f506464a2800f0322224447d890f0b1a2474307895112be07d67438586832307d418585d506d208cc11e82470a9e1c141d1839b022a0c741b5891d0c661cec31e86410c861d7436c832b03210dae44388811cea1cec320888886d30c2c0078911110614342ea8eab0e76183c47886431256249448f430b8616143443f430b8baa153c1d18901120a1cec3208e8712110646319863d0eca1bc43af86cf0d4a0c2c3c08e4b1aea195c32a836b06d2196435081911b3e35ba303c4c31495153e313854f0c12181c5ea460f8a1a1754307494793da28fc54688c914da18cc18283671cb21d640d88cae8bdb189c4e88f47114a17b431e4941818e0ba442b492f823e1c1638286070c2232ba0cfc015033d1f5e29e87d69153125c25448478c8238aa0cccd0d03311466058884687a30f445da43e5817622a20cfc0bb033d0d6603d8358806b0f9401a40e981d21462170c2e1067d24b61218bd88bdb14342f6492994a21c7a492c2931fae1ffc00a80191cea246431087cd1cd124664078f850841245e1d189fa922b2d3438f491396ee146a426c4a1109a1c7a3c4cd530f11155e1d1855691ff23fc4b28eab121d238626688e09217107400f490389862b7247dc56d1a0d23e632089b491ef2f944ec48f58196360a479cb5911ae2dca477cc4b0abd15fe00a81330afd23b614c8aca91c7305c1ae48e1961e2c2c47089508b0f178461f8fc70456145c2c348e19d1e26b246ecbf50b510f0e74283c30b95235e5ac8b7d04da2e122c5c5370b15233e20980cc8567191415948cd8b461e142e548b795162aa42028a9e915b16ac302413f809604fa450c9f515dd227612087f4828f0e8c0a3489b8b460fd207fce7501fd20fe26b84c3107d225e25389550976253a446cbf51cf1222e3208643130921c646884bb11b1177e1e38398873b0e742ef4863819206a23b8c6290ee1216e2e485cb0a7a10823ffcfd7009226223eccbb700921ffc04f843f01721f6242bc85f0b911e7e3cf8856898f131c7f34859805a107c5d6485197ce2142426c6090fe9131e30f8f88869b131c21f430d861a0d34140818717a50816102884c90af2bb42ec89ba90a31604631484d90a2080445c429d818e0a742da483786b616d41bb4829905220da422ce2d087d209e5b5882718ad210e0cd849b083e13da1ccc61b0c320e6241dc641160520ce3208a52873b20cc584839d07422baa419c39f07422b5a414c20310a1209e1e98c588feb18a44e9425d84ba2daa3edc511165d1f5e20b85cc8fa311a42e547ad92ea13ca358cb370a222caa152c2a512d50f9e3d683eb07c20f9c5cc43d9973e0f6435847b781f63ea47a147ad8f5a0f8c1ee8ba08f5b2e6c1f48d0e8f4f27f433f47a38bc23f1c5438c3e8f13178442c43d787ae2dea26ac78909a91e5e2548f8b12711e2642b8e8882c3058461045698f12159c2b48ce88f13325c2b28ca087af325c1eb8c9a8ed317242e5807f0b011d1e63f83d71901097612e8c5c8e871d0c5bf83d516f91d0e1ed83e919491ad66608cbf07a62e0a358cb9f170110e66908cbb0b6e347220dccad17210a964a1840512b509ee0658da284bb0f7c62b424d99d232842b48cf683a710e431e40ff9a323e2c7748bb70096300c7ea809f017203ac214843e81c70c4458e8312801f038c0078a5c81c7038c13d825d001e03fc152841b049a28a2071c27b0c92003c07f82a503a6038c6488914854b13ec2838bdd1d0e22aa13dc27b001e0a9451583438b5a3a2a152c00f0002130c1a185cf14910976007874704b909ee00784c884bb0004007825d098628d212ec63f0ba20a92041c7890c79003e041800f0d62284c31980010c7a1d7c36787650de21d7436c86df04f6262c4f9892e8107003c3588a130c66000431e875f0d9e10ec11a8305195e045435a801101063464266825c8107003c35886b5142618cc000863d060a32bc08a875f0d9e10ec11a80110e86020c3b489f3055a1e044464083801e1ac435a8a130c66000431e8305195e04543af86cf087608d4008876913e6020c3cb800f0d621ad45098633000218f43af86cf087608d41828caf022a1da44f9888c8f2f3e6c4a640838c66003c000863d0ebe1b3c50986b10d6a0c146578115087608d439d876913e619044ac800f0106284a3b4c4cd1a3226a23a1c4cd1a322a5235ac00f0d62284c18280010c6632bc08a86b509862c7a35ac0011d56133425889a88a9f18f43af87610e6e153a358c633001e00043b4863d0eca1bc43af86a514262f6411a8305195e03fc35887430a021ad408f8d750f020d941b382f314e2) (q (ReplayFast.packedGroup 6 0x235c63c46d9978e2d541e98bc48da73c5c6e1410d8c360432361ce611b860b0a360c9f7058d15ce75d82650ae602dc55846a58c3e1f4c49c46a1813e012c2b043919c02168c1e2839109e119c62d18d1f087d0cce2d68e7909623d3c199465b8c822c6a322cc4b0ab504d611181348c1f32d4223460992de164c5a246078c522b122f7cd9d069917b6283888e8bd7140c58845c78a06253a2d7c639187e34d4391459987fe15f22c7c24315a915fe41c8ee88a93140c58a410d8c3e188c08645438922211a290c8a918510c562818a9682930c540a444e99e8a27e225fcaf307462c52010cc33004112167338ca7101639ac79f81f305f10e6e28384fb098623521b5c50313590ce6281854285bf140c4fd41f583ea004216cc7891f8d0ace3b485cd08d61fea131cfc509d1082644d843e833f025c2bf412d818e03242f740f995aa284a041c375104900be007805b010602740178f2b05fa17e40cf86211ca900be02d8083013a0a8c0d7854106e204b424084851762166c2fe860305ce3b2c26f822b068203e42ca8bcf19ae327c662802f05b219c2096c05b1832020a07cc09d175e0b9a041c00f0a82020c240812d0b1a1e8c07c412d80b6003c0418481090a082401282630c0617dc096834500de2e5466283450a82093c642827911fd04b62428481025a0a6e30f826989522bd2131c5fd0105082604184811762166c131412d825a08241594083801e020c2c6801300b609a449b8c3f0bc23ed4786860515ca364c1bb818884d3003c2c6805b126e14dc61f85e10c0a329c6c982df1b9635b414d81cc8107098c02d800f0a82020c134836b0b5e30fc2f08fb51e1a0ce4572839a86d70d0402d800f04c600940fa84bf15ca15240c442698106016c0078263004a2b942a48189133238cc13485e1115909a602d8025001e06242a0824f068226641348d951c660daa25fccf10fd6266478e8e3319e6181429087fb18c1020e02d80830ebe1b3c5ee84be84c721d41318d0686d7301c47f426380b62f741a0836b01061d7c00785370bc216ac65382628a93105c21f439b804a2b1c476883684c715041b88263073515160cb83608a8713ec54844bf954e132438b8a4683eb39b430f81f4825b04b425f835887370e6c4658eab1665120e2418d80897f065c09381ca897b24e42cc4381894e3244553436b8a8235c469888e086b33c342e4829900590ce625f8eab09790ace2e485c71f6a233a0fac419194e31d444a87ca82a300ac0a841898bd62c1202ec5d71139016e0c4805b0b1a003c02e83390bc214dc4178c3f194e0a041ac84810c0a0bcc0fa8ae7045a21243f48717048a1b4c36082b283eb27240fa883306d6130c4be436b8c52175c1228d2e86b3003c02e8537194e016c2cd87bb146227844cb822d0fd10ce649b805a85df130c592418985de016c2cd8bb10b1a003c02e84810312178461f860505020bcc19c8d13098629e219cc4c31539062602e805b0b362ec4007818905de163c420833914fe1b745984339883237ca177c05b05de27220c4c18900b60bbc2cd8bb1001e01742c7858d090223a42f08c3f0c0a0a0417988bb1a2622ca177c05d0b1e166c5d888b10b1a003c314848110fa29642f0860505e6196c101889f07061524376418980ba016c4e4800f0b362ec42c7858d0902276450785e1187e181414082f31a262742074c4130b9502ce1498f0913121f5c03c809b158e09f43f580e880b702cc007805d0a820bbc1c08189105e35c431e87650de20a141b283391aea016c1798f09046a2f64458433981660bbc2a0805d07020624007882f1ae218f43af86cf144e1d54499428585261f5c7ca8e5306be17e41ac41898a82017405982ef07020ad43148f71045a0a142a185ed040606243198bd9060a396431e854506ce1d7c3ab8a7b0dbe12441b541898406294c50e84c303120ce472445ed8f2a22c22a1caa1144e22ec531818909860ce43ac4381801e3d1c31e87650de2150c1498e570fae2764452820307020e0c56382f301363caa2a1cf470c7a1d7c36f89d9140e27444528ea913910bbe059805d001e17b420c8995001e017420c8fc71ae218f43af86df016617b4177800f13a2276418689c885df003c2a184c905de0c346e74543956e2a621b5c33914f22f6c46d419f852620da059c00f00ba150c1b580b312f21e544c140b3833e2ea47f2849501650dae2a1800f00ba2bd42408d6306d517ae14c827c8a8718cc2a18f46833f18f4755875f0f42067a1b5c8010c7a1d7c367819f135a22644bc8f9b1305067e75589e50c82281a062c5370bda0dac20c8b1d1c0e38dc4058291005a067c2f580c5104117b67f283688a873aac4c1439b8c521d2c75e89cd048a222a1b5c09b1d9d0da620c880f0cfa187c36141f58a0e07d2195c507126907d627d88aa827300a40d3405d815e017419583690b1e28fc48184cd03ea08d432285430272230c56c4369815e08d45ec80af046a3aac00788a7144225ec1b48a3b105e251a1b4c6c701860c0c1838765142e0a4c1c0432b93da0176195805d015e17540fac2350466163400781f50569017605782350baa017431386070876359c19688091d0e2cc2195c32b0b3a243a195c5d5015e08d4551884c815f130c05788fb164502be057831d89862b8a142cb470e09091e72987191e11) (ReplayFast.packedGroup 6 0x3d46288c9516f600c41f187c3007619a435786651b36199c0b4804f191a02e405b8089188a06cc0ea85090bce021c042820708a238ec64c8c8b08560a8c1bd8bf708b6015c7518e4f1926013464b83530b8a09441c78deb0ae2156a044c6651b36198c64a80f7191a0b440788b7b009e03ac5e0803100e203d462880cf035610bc39a8c9303ae30840858089086232642768fa5035a06bc2f38357191502260448087054e06bc7588c8a8357115c64c84ed1ab500ee33586590cca366c3338c8d05a22dec0278c0718e23b9401d8df105562fdc21881af03660bdc64c8c4503fa041471d8efb08ba32720a7c2df055a16840a781ab0506344c17a8f62835706ac1868a1283570ab416f8327061a003c0a781ab06290ab6395814f05460c3400882df064e003c156430d9d060b7c193814f05461cac18681f5064a2d840178806864b2f84395430d8e560c345f0865e861b36b416f8e83029e10647e383390b420cf418686e10e723a3c7b142df85be0c9219ec503161d0ce62818a7485bf0b7c095854885bf3a0c0a782a30e560b7c7bb84810ea215b216fc14f0a92197c75582de85cf16b47bb41ab8bd606ac2e3414f829e3a0a119c1cf05023942088c19b052604420a7c54906d60e0c0a7872b046608d43c382e6846719241198aa6829f053c2a442b19b6a1b346d283070fce0b9c14082f306a20ac40c381fb17650ab62818a72829f1cac000814f06722a2429a809d08320cf4221859b09022ec20a7c001025618ac3238639184623ec4d587c9046a0ab421d8a11029e0d9c3668275183d18e6315859d029d18ae095872b0a6a00bc32f43838e5614d432f43258a062912157c24904962372156c5030c5506fe15781bf0d4e1aa44db8d670dde0c9415683828223044479c46258fce3b2c79185f90c062b9443b45f585160b0a2e0c1a310b116be7bb85778b5a3012277cf0f005e1e6223dc4ed1079109e2318c2e8227187c310811280eb01d470b441789b6144a1e9cfc307a62824574897687a7258c50489b8863707e455943018c961ebc38f42cd82a21082100c7210d9e32a40c8c50b0321046608c82011ad106ae17a823f13e22fb475b41a596ea0fa41ea8b72814f06942d680a711f62b42053c1a50b5a029c4f0413584960a82053c1a50b5a2b440d2858d0b4e16b40d5875f1eee23040d285ad1eee22f4367862d059a156411a87bb0b4e1d2c18f83250606045408f8301132204d40538e7513261764557430186ba394c639801e859b069411a85ad0b4e0c0418d8a6514ce248473182cd0ebd0c6e1808235034a16b42d3858d1b621b5c3b281ab15a10c060d285ad13c10b363678db114d106ae31e862f1599029e02981a50b5a3ddc03f8435084e108429880cb0172032442b80a706023bb475140a7886a3d542134053834a16b47bb85a700fe06ac20b855900a636140538b6f084e108405c80c909be215c6e6804d06823a1420d88c118da1e72029c3410546014c0d28417035616b47bb85a71d0a003c18d84df105611ec1e982cd143e219c761841b1d8e1ad436c827308be1d6c5b581b316c50f4e2fa82b91f3d0c6e029800f034a16b47bb85a7016e02d405c842100520f4c18d863b0e890f4e149881080a7069420b81ab0b4e16b474284ef01721084212843505460bfc1a085af00a617cc6a38f951e1e0b366668c93199e2e2c65e8037059a0f4c1398fbc80a716b47bb85771c6a11ec7878ccd188e324c6698ccf178632f462a803d00a60b345d345af817202d405b82350b5a07ec07a80ed13ee106c23d8a2f13be2a14787881c89df105c0d285ad09be169c742834109de15de20d8ad089df06942d6845f091106ae2d68f770356105e7aa8f488357156418084170052069c0d580b5105611ec77d801e88f72afc14985f50585105e21384211232218a180cd851c7e39c421041a59d1a069470d8426834b105c0d286050b82156a0d2cf570ac211ec6398e8d00fe069451b819b1d4a0b8418084230a6217e42e442e18496092401641a58ac204fc23d84ef18e63a3420b81a50546092c15082b91a5217e47cf8bef0aee0b842ad45778682003c75c85770ad22d120d2c56108f616bc6c98e3f034916be23d8c731c36007a2c5c20311d50b8630c862105c23e1a23dc47b0ab5161e469887088f714c41cb44179c363a3470743f981ce20aa0c0c1811cf216b429985311c1e0fe20c0cf571d0a39ec5f7410d8962060400784a9092e04bc0998347021a09846b98aca833f11ec6f04181987e067c14c85371fce060431c83110c4a24e416cc1330961067e0c08fc71b76105c31c85371fce067c6158c630b0d067e29b8fe70e3218e429b8fe70bc212540cf82d8882f14dc7f385e11f8e30fc65384170b5e067c69a87190b56162a38cce5f0a19067e29b8f33033d16be7e384170a6e17846538fe70b5e14ec0cfc19f1875060629b8719187e178411581808e3316ac2f08c3f045612a42c5c61b0b15161e2d588650c72161a38bc7db16450a7e1278be100220a7a36ece690c42203a2aac62d0aa9185e29b85c90572093a2bac5751d4d11661aa8dd287731a3c38084b908b2185c77b4279877209e436e826d11ae12dc5ae46dd96e612dc5ad427996b209e41398b8887731b7425b8c1b07722d7a1e0c3e707820f62376c0b71c291b7e1ea8b868dbb))) (q (ReplayFast.packedGroup 6 0x1a464940ab80262fdc0558b7b01b2049e2288c948157004c6108bf701fa03ac64a87770d061a3c6d987b5192d01a606f867680932ad44d28776808b00dc3e1401381d600ec0b583cb041e32540098049035e0114215843d178200f40318b7b07de01a464b8c21096e02ac04386730cde1a4c1dc8ca3193a04066398c44815705ac10780eb079601240d780450856004c21e8bc1192a00f40318b7b07de325c01d8069184212dc05580d31dd6314438381c10af205a2031c34f01a23882022c049035e083c0b583cb01d6018c5e0804507e618045bd8c8d02b61d4a022c20f02ae011462887670c06165444b4045992a04540ab816b041e004c0248063026e0fec01d815700d230840eb8c97096e011464a838700aa018c5e0803d00e20124009807f02d603ac2678897024e040c09d8d2b02023114042cc73010904ee10c8237111a094c63841379782034c01e81af0796053c0758b5307de145c5bd84db069e147c3318665193a1a6c6cd8ed9010e311421b81d5031e06341878c6702072a9c27440638092083c0098c9502d639fc0e381c5054631442fe8603188a075464f85f7191a01cc65080df05a209fc1e882ac8093004c107803b009210f4547404982ae225c0248b7b0ece3144042804916f61d9c628820f02d60fcc1f78c970076055c0348c21096e327c5e0801308be0f2c0318e1b1dfa07f435b8b4503e6164c62281b311c9018e240813b1c1d012610785fd0091017e30085f3191a32841688d9e809305ac5e0820f192a018c081804902d6017c107801309020604791410382d60f2c075834f0cc600a464f870100be083c009845f192a16542dc8481030217ec2118ca10c2e0ed42d18c9680c7017c0ab80631e3616e2031c20f192a05ac0ab8f1b0093327c1e58bc118e2152c24080af00c5004e09b801303ee07a41038c9c8027004c5e08157026e040c024803b041e04dc034816b07f611840098bc1038e314428f851b1939040e08187908027012464f80130076055c09b806902d60fec5bd8c9519320e2410783cb01d614241a780d1086206bc33182d317e61bcc15185410a9631c4026821704a2314464581b3054e1fc46228c8d194207bc172867e809300ec09b806916f6325464c8389041e05ac1e580eb07da325c229804917820d3c21881670cc612cc3798c9d0812118c0fb8e2e809332640b5820f07da325c2298c95007604dc0348b7b006e013c03b83cb00f201240e381c518a2311406c87c30a3e07543318c9d0e6a118c0fb82c90199012602481571bb204de64c8c95041e05ac1e580eb0076308409b83ed07e6325c5bd84b7006e057c0b38fa717821c1c3858a8f0af219b42158ca30f86377c6228c5109b6079c3fb4137993232540b583cb193e04dc0248045009a2f045bd8c710b72152c1d341379842083c0b58157026e12d425b8c9d192e0fbc10684cf1e0e060a106cb7b193232540ab80eb035e14245e081c705bd04de6108c99192a083c0b583cb01d608341f78c971f4e1c0c3838d9b0af2328c6228137035e07040e28c51178200f40698d7c826f03ac0b583cb041e0fbc64b8fa70e0e15e46518c45192a055c09b817318a20c3421584311c6a2f02186c16b0796377c26d8afb03e60212106cc21193232540b583cb02ae03ac5bd803702be0c34331868f19460832186cb7b01d601941a785950b721acc5e0415f992a00dc0b583cb01d606bc2848bc1038e07146288c4502be1f0a16fc183099d083e1078c9482871c0434783b30016050a107cc9b019e0c54628876700760c5462881ed19362dec18682df041d0c562918c9a861b03ac0d781c71c4a2f0216fc51309b603ac5bd89cf0cc61bcc7788c9908d237d46e2851a841b2d2c622416b95ea055e0ab8c9b02d6325c74382aa82db11bc302416b82ae326c1ea816d02d62b020b6c1571936127c1e58c951d0e0aac64b83f702da098c1068bc082db12dc16f816d184108367438157193608341558c96841b055c64d83af07ee148c28e8c51193a05cc0f681c7041905ae25b8c2102d60bda131c7bd007a10cc13142f78a46314216fc4b3096e32746e88c208557148c28e8c511aba327214fc9cf085a0e245ab866482af00ec0ab8c95053e1de474a8c9d192e0f3c2598ac0853f325414f8c990712055c24f80eb00760f2c155812f151e2f0401e8431074a1bd437f87010cda0d3c5bd83ef0006325c7328c2085573a1c15542ad992e0fbc5bd42ab81d6144c43c8c9c853f055c22f8e8705073cf425442078a3e31420fec5b10026325c01d80cd10be0b24650856908b63f320edc603191906ae1ed816682d3328c62241678c9e0d3a0abc8a9192a3a1c2408dc9192e0f3c56084b70966308464e81f71a8503de437886d10e503ae0758c5102ae03dc5bd41658bf632320b0c5f31941056e15182a70556322c14f8c7082af03ac62881570ece2fda0abc0eb18a2056c3d98c2082ab035c23c808681ef059c5fb816b02c103ae0aa803b02d22dec0758c2102ae1d8c5fb40f1886619d2075c0eb02ca2fda037c03b00dd03ae0b48b7b00d200ee79f803b1936033e28e8c9c8113326c64b83cd192900ee01d85f71941021628f8c9c8077325407b8c8d05a203c45bd804f01d62f04018807101ea314406783e30f86198c01d8c9d08ba076c39a403b819e03dc07880eb1782) (q (ReplayFast.packedGroup 6 0x3464c807703b20b740228b7b0712004c5fb84a5008203ac33d86791c861a1c37c86bb0d5a0e9421584311782010c71a80e5035e0a8c0348777191a002475987bf1915011602783e301b2363c0224075993a07ec0068c9900262fdc01d81f9062a118c5598c8b192a01042528389010a2dec0c2804f07c6036402286630cca199c37986f7074a10c45e0807912ce328403a840d03aa075c26d8c45184206b40858c331c3d02160098bf7192a129464e800d193203ac01d80851942353c4b38bc100f610c43be80a181fa3112042c01317ee32540208c9d03f200ec18a84631566322c0fd800d19320b5c042893b00f601e462281c90f3a2f043bd84310b1102160068c99191616dc64a803b191a02141f98d4718e20b2c35f871319ea1fc2042cc8b05ae003464c85b70bb6004c5fb8c95094a327c1f08085192e0fbc25885cb157102161da856506c501ce3cd8bc080db004c5fb81b70015018e38784171de1015e336871d0f19012677b84b90d321c2c704400d992a02140d78049071e119c031800d188a015c64e81e100262fdc07e806d178203ac3bb86830d1e1a6c699818d1842136c210843d1936148c039408580da2f04031804300ae327401d80a1087a03c2024c06d1782018c0218057193a004c5fb803b192e12cc02480a1085610f464d8c950f7a3f147b2404980ae327464b801317ee003462280fd01d606bc0248c9480c7015c64e83ff16f6018c06780db03b6326a039cdab18a1015e02b806d178201cc04e801317ee0034622803b014606c404240a380da2f0402b8073013a325401d80ab010b31445e5882c80e7004c5fb806d1782015c64a84a5008210f464d83dd096210ac0068c4501fa03ac01d8073013e06bc3bb868d0dfe0eb42a0824f002601b45e080570962325401d8bf7001a311407e842b087a326c039809f035e02ac628814f01d61ddc3448669139e2dec02083dd094a1a3437f83a507163d9464b83ad0d061a6c28783ff16a231c42a6854b193e15f41f8818d02ce0774610407380262fdc252804107ba03ac021804b16f631c44e786650dee35441d687ab1de9015e234801317ee003462280fd00da2f04075803b192a015c05280a301ca06bc00c8b7b0eee114421086830152136c6f4405780262fdc64a804108d2003462280fd00e601b45e080eb00760a8c02b80190086012c21087dd16f631c426d85b1009e0f8c0b18c51105a0b241468c8b043a0a1c35e86670ca6273c03083871936056c64b4057992a015c234801317ee003462280fd00da2f04075803b014206bc3bb86830d3602ac6288085084a16941cb84db031a02a40ee81df077a30846498b7b066a2ef2055c01317ee003462280fd01d61ddc3438523193604ec0fb80aa810b16c40d7805708d2311403f80130076072c41681ed051a322c7098c9312ce1eb442d4071802a0c64734809e801b01b45e0807f0076034464e846909da07cc066800d035e3bec0d48027002a00a4087809f189e394c145896705c63b34268400d80e2326c0368bc101a2327423484ed192a0f740098bf7094a01040f9803b00fe03340758085184203ec3bb86830d1a1ae438086ff1f56325c28b87a908560e9400680d71d2e070c17b40d78b620b241a482970512322a042c06d1782034464e8fa50386021462840d180e203c2067cb7b01ba018a038c06d17820ffc01d843d00e2327406781af1c6a2dec03180d91e4a3142067c0d1002639d401d806d178210f45fb80cf1056325405784a511a1033e01d806d178201c40678c9c81a300ec0368bc100e232747d080cf8386081a038c43d09da07cc23d88350052006429e83730146369c72a406d80da314428f8c9d020201b4628851f193a004c5fb81b7001602ac0fb813b0d0e055a036c01317ee01b45bd80d100e231140da812680e30ffc036815f0f9e3272036c071071e35040388c9508ce004c5fb8c9b001610cc0d781b5188a352c610806d1a9a3272036c0d7089e12d40364071992a325c0a58167184212dc0098bf703f62d445a984a5070e0f3c0b4826302d6033c0388eeb193e116c0b0414b992e004c5fb80eb0796033c23a83f3192a327c2528071184205bc0c08c9d09662ad438187071aa21c9467184d9188a04ac0a5418182de16ea038cc97070e004c5fb84a500aa07ec01c807101d600ec5a88b5301f612dc0b48c9d03da05ac77583b7015a15a47a187b71a560be434886990612322c37b8727043a0ea436384d882d7129401c87030dee0e9428284370a4905a669986951569033e0098bf71936002c0da8c450f9e033a0b3c16f00dd057e5bd80d100c5056e0098bf7087a1dfc28b8e751aa60fb41f78c95193e386c5bd84a501b6323409f8c7104ee152c4a440639932018c078c51d1935018e0098bf716f600cc075803b08be018c24483cb00c2198c380868f0e1a34cc610845f192a2ad464b8bef040e16c403f803b1bde0b242f28ca108ba1f1c2ee406380262fdc01980eb007610ac21e8bc1192a0f8c03181af036e06d46288f251889002e64d80d700262fdc01c80eb192a0f742528dd501e219cc005881a80db01c40098bf701d600ec07d81e50d963d0c164869100da366c6fe8c5082af004c5fb81b101fa03ac3bb8c948277004c5fb80fd03aa1a7c0c684db08be147c28a8c9c826f03ac17282f1191a) (ReplayFast.packedGroup 6 0x260028c51007e326c020800900d1010664a803907c62dea004c03f1936004c5fb803916f603ac021800d193211540048c950712198c3798f030811002601f8c9b001600ec004403f801a326464a803916f603ac1ef89cf0cc6199437980631de23c0c64e40398072326c005800d1932004c5fb8c9500820f742528edf09b60aaa01cc00b07de11840028c51007230840f4816f066d00e664a800b07de00ec01c84df18e201cc0098bf701f60144252800d19320e24020807701d610c401f83ab008a195c32a86590d120494121805e808b003464c83890862004c5fb84a5008200fc1d580fb01d608f411c81250d16196402f403f80262fdc07d8051094a003464c8389008201dc07586fd0dea1bec32c864d0d12049411b805e807300e40098bf7192a12940068c990712010400583ef000a314464f83e10f362f0421883a50dea1a3c6998f07193900e60098bf7192a12940068c990712010400583ef000a3144075803b035e00e40b78c210ef203ec21581230d1a17f437f8c9f07c20e9201cc00b07de01ba005c00518a2004c5fb80eb007200fc005816f192a12c425288608017325c5bd83db00262fdc005803f001a326464b80eb1f4e1c2c33680439de6036c0ed400b8112010c0028c51035e002c5e08c9b0072012406e80448093003464c803f192e3e9c385866d0086001462881af00162f0401c801317ee03ac77980459b562dea021c03f000a314401c800d1932325c1c6801317ee03ac01d8d4b16f600cc0d583db17823e9c5d287070dee32543928f65094a10ac26c882b015d00fe64b84b3193a00fc5bd8c9707b600e40028c5103d238b464d8049192900fe0028c510f6600e664b8c21096e308464b8039193a004c5fb8169192900e66108043009e1a446cd869d007e01b40d78039008a311201cc1af000a31440098bf700f6070c59c8bc1191a00e406a8086808b001462881ed00760be4645801317ee03ec075818b1c220d243b98c92807f325c0068c99071a114c610804300ae0eec02786910e1e102c2968c0f1f4e0f2c022801317ee03ec02a807700762d445a98ca10ad616cc26f8c71007e194410f806b09ba3112036c00518a207b401d821280d701540068c9900ee004c5fb80fb071a00fc328800518a207b401d821300262fdc01f8d511b36001462880eb035e070c0908bc10476022a030c3571e81013e0068c99192e308402180571f4e0f2c1c68453008a004c5fb80fb00aa01dc075803b1fa23bdc6518fa3064e32746228c9309be31c401f804f08161c44329821d06f2322a027c03b00f6259c006804e80af004c5fb80fb001a32641c6845301d600ec38187070e1e15e42058fd11dee328c7d18327193a3114649807b12ce013e1bc8ec4808b308464b800d1932004c5fb80eb16f600cc0228ec7009e3e9a022cb7b0086308464b800518a212e464e81ed008a38b41eb404580262fdc019800d1932325c22980eb008a326c06e871b00c101260068c9901d6273c06e8056808b00143f08c508087004c5fb8c2101f6003464c8c9708a6001462880eb0856011464d8c9508622f040218ec7009201a63f08c9c809f1c1c38585790cda078c7a1404380262fdc07d800d1932114c0028c5101d6010c71a8d2d035e31140ee83cf096e1ddc0a18682808b003464c842d192900262158778800b147c64a8c9d001a32640028453192e112c64d8457194200240098bf7008a2dec01987c30cd21abc33286f70cc61ae40568449007612941c483a5085610c420184011782058c03c8c4503e60be406687c5191604dc64681af059620ac6384045993a003464c800508a6325c2258c9b08ae3284004801317ee0fbc64a84a5008a07dc6e4857500523ba464f8abb0256054a022c01317ee12940fd800d193203ac610817f01f601ac0518bc080130f2c64a83e10089001664a8009194200141e583cf07c2325c022c575193d00160048ca100ea324c0ec8c9d001a326403b801317ee00ec0028b7b0066036402282d505f207cc62281b1024d00160048ca100ea324c64e800d1932004c5fb803b00d2001402782cf05aa323417c87d503e631c462280fd03620c543008c9f192a152c1c48bab07521bfc3464005801a32640098bf700a20014610806d19363254252842d014901b602a8c9700262fdc1f78dc9192a3ba425287ec80d3038406f806c809f32740048ca108e201d464981d9001a326403b801317ee00ec6db87350cb21ab40278bc100f2010c03481af0362027c62282a303e6033417282fb191901a60ec800d193201dc39a86ad01d601a4291806d991a17ec64d404f83b2004c5fb80eb036e01b403481648013002464a4045809e363c3e1400980ea324c16e81d9001a326403b801317ee03ac252804516f60024028800500aa308464b80a317820214052842d193612c41f787ec814b003464c838900262fdc02080eb074a1bd437d86f30d12102409184db035e06c473b8c44814710c43be4009801a326403b80751926076416e804516f6004c5fb8009010a2f0406984311f9619e2042c3cb0f3500260068c9900ee01d464981d905ba01145bd801317ee129400480e101a6037c64d8bc1191a3c5464f80850dea1c041da8c9707de03bc638856109620d2a042c00d19320e240098bf7094a01041d483a50a9610ac09f8c708013)))) (q (q (ReplayFast.packedGroup 6 0xa40d38eed101a2f240008af282cf26ac0b2c5ad02ca2b442608b2a82cb169c00682350b5a16345938a150ebe1b3c6d884d314d1058e0068249049616b43cb8af48297002c01c801f081e2ddc28a40db82c6036a078c2ff1f9100362d685a70bfa17fc1608f77058e3aec3cd88fb11de2d14006816501e2052a0b2c93d150a2b04603820304f23a7c4c74163968a096c5128203115d040649882a50201058600085870206208c66e8a0c82bf02ac3af86cf099a336a085c5350215056e59284c3168905660cb868482af055c3af80ab1629055e4d5886b1626053c56c85d10e9618b44fd4051868201420a9c4df0abd053600780e4829713044aa4147892e37e2084c3410211050e055875f0c4e1d2c0a0c641026d02ae00080ab0c5e18c468382b510ea205c59285ab0bc214ec604413f82b205ec43d405180a22d1209dc6a5095104e63f587b8809301243308634826f28b459b41278b3e163a028ca4d00a22552092c2930b8239a2091c5350c4904865f08010821f1ac43c98b44821b10d401c410b8b4a1a12080ccd118b60dec66140fd98be148c67740f7852619f436e82570b95030e26180c30fca030c02d8bdd09ae213a061c05b018603dc2618bdd09ae212a07bc0fd098603dc06089b081ef14142ea805b01860404007854117ba0444086865b09ae03dc39d4101898629e42618a4f0c8603f42ea800f0b62030431386330a0a181c325817d0e3e1b6c372859d044103f602d80c3005e130c5ee84d710b9030e061859d094d030e0a7800f00b6030406185d50a9e0e8c08580fd148e044441d40fd8baa153c1d180fd19220402085c14f0e761322080c643124503f67a387751395030e0178dbe81830304017812b1d562b9a060c0fd0182016c0958eab1149030606082ef021a0ad2060c229056a175c151862701821f7c4f680c30ebe1d8461689d1002204041968a068183175c0608c40820f15041274101892a210c40c8e5f158d03f60d7805b0256175c75580fd048204ac2838aa71d0e24243208815120d03f60d7805b0256175c283884c81f7231c1018a8a81f316344ce40f1834a1d0c136826f0dbe23ca077c27d02720d7a075c7c100a21f8a072c341168a2f244a18051147903860168ac71911037e4cd825281bb097441386ed0f4d036e4988203111d0366102882880bb14a42c9805c81af17a459540d584463dd2069c227044a1f346b040d1829e00ea03dc3d90bfa2e5a000c0d30c2a035415480d7020618fc068800100f608d447d40d795ea17446df8ec1090216b410440d581a618542e7838081a73d64258811501a2000431f80d30b9e1c7c3828b4c81a73d7431f8d0710ea03440008ead046a130c069807b1401034e2e883330f4a1fe2068c0d107363a1c0a740d1829e13ec5ee8e870e9d033e2d585ee816f192c3b886d71f9d015e0cd8056815b065c3eb858104fa095c2e440ab825618f2054c00b0afe03fc01c87d90f16200a052c41913de399a051c7370486154a050c235072900e601c8cc8813f11a4485408f9fce215a045c1071e3502260f88458810f18dc0a740858c52051a03dc627060101de79181a680eb30cc7cb406f829e1dba032c5d10b7d018e3a38b7080bf0bf42fa404f986e22b201cc00b0dcd008e1158d8b05810066619800e802b0c44471400d911e013c479400b80160064037800d002e0c444ae8015003201bc00b800b001a0c4414e8fe503ea10fc22284810bfa180c65a8d9d00962e8c6b2802300be211401c405f8c360f0449e40198832017c44a8844801b002c0fa8fe500de01dc006843f112a11142fe82130d42012c032400d9fca01bc03b8019002e003c00581f50822007c0a68c4f12ba1884006824f00ea2f2c0314077816e02d4047860e80eb046c0fc8d6a801b3d5c006855e80df002c0fa806f100501ce2b48ed280df007c7f284190822105462787b9158e0d7202fcfe50832017c0a08895053217dc28c885e8073399c7b5400d801e3c8401c8341168a01bc12d800c80df003c5128a5b138e2604457862d05ea080c25186c88073003c48d896b11fa243431f85d3007101b639e8965137608fc5054065801e018e1a083d300d6313202fc419098e2f4c4d085cb0b8206842f2885f196a1a5a00ac4ed003d002e0058fe500be0194031809d0136005427589ee80d7162c55640639db6019200ac4f70c46322424e400b88220194276841900fe00542fc82fd148617fc0fc8b771dda0d7c12f83410456003c2d1800500162d1200ac015082a0194276807f00d23584016809b1502018c2234069858e0b0404d828f0059005603284150822009c00a87b9077d01965eb8369003e10fc72d806389022bd202fc89508863d342fa8cb480af19741b04055830e0d94776405184b60012027c8d9076222fa024c09d04661f9a022c62f03a615ba021c5811281010604b82c2807f176c2b1403b8aa203e201cc88f060a17b40ff8ae1157a253a01ac00f068200265a28f0f001100ce237846507e9004e01c800b9f6e0932004cf8f19ad001664a80090796004c5fb803916f600cc005800d193203ac252829f19360fb4002866500ca180c2ca400580262fdc25280eb00722dec0068c990712002c004803307960a7c64d83ed193e00d4638800518a200ec37b8d51074a10ac2188bc1105606bc0e180a10eed) (q (ReplayFast.packedGroup 6 0x20e06089ac80e70644285892e80c317542ab4059826e02ac3b08627065a050c27f873109fa3f7449f405383d62a6c36040518182291a024c8e71149011616180610391006e0138c02801f2e5c1fb8bb080070d0c00180450186003c00d4045801e21ec02c80491d0e04dc2628044801f003c2588059000621546ce8d971b1a0422007c48100063a1c7c58c091faa014464784a909160164024843f07fe003c799805306e2144c09b88df1e1e2d042be8cfd0a8e17c4681400f887e000c7438f8b18123f540288513096222a402484290d8a09ec1fb8177001e3c3c66a405980b23e2c2bb40599d0e01240018bdd0a2601441b8805880a301443584059868a13bc66a405181861c5a024ce87009201442418f8b000612bc774861f093201646018073013a00440c4801d04ae0d62039cf8b03a22edc0c48299056501662418bdd013239140e78193042901460248f8b1d0e14840998f8b000600ac0288bb7053202b400e4051813a071400e801080933a1c28981370c82000c7c5804911be1ac40288059096204c460484a90926122c40183ff09c21cbc0398c8f0ed901ce02d89bc80b30d1406c821118bd0146001800900e5012600180c3001e39ec02c40038902000a022c9ff11b2046453b4003888e000c6fd834d0b560ff2001cbdd096204a425481310c36187c31180831fce12f42408447087e000c14a85c3052236746c688b5009e0d32001c0830902111c2588131115204a45ee8769000636741fb805107f9000e04184b1025204c43b485db090210fc1ff84470952186c311848b022a22a47438bdd04e2140461f834d041205dc00187670b1a0cec5ce8de31686096406a80c9018e11340228d5f01f901166da83210c2601140248b40808b130c0228b2481930cac46f87a11fba086a063c1370d9a1b5c394876509c202ac35840838902020c5ee8855019e165a041cbdd0952188c45484b11d0e09c40638481087e0d3421481770006032c0648082818f3a1c7c58c090952188c30f861b04c2067c6f940bf9c1a3e5c149807512ce1f4205dc00d1c35016602c8a56817300d479540b1806a2622054c9ab002900de01b82b0814f005408680a901fe04c440140738b5a15b42408e791d8214c43a4844680b714fc0138299062e007440587cc80b30c9c029c05b1eb901462378da08093090c493403d8486225a01bc115009100d604880971f2e0c446198e691f0a065c2c040338526048a010c12f033100260068e1b0011007618b813c801300347c080091eae099a004c0150682003c00683711e1e0024760852f001a0d0466b8ad1003a054c1f58b8a803b0d0466b800505fe008465e400986e2002431d8393000a2d141b88f0f0012335c3c2801c804309d44b7401d8ace336200cc00d1f02006406381f903ee0074019800f1eae099401040339eae006406480bb00660f1c7018029181500ce0068019025a2d147c080c704ca07e40fb801d00e60d04010c33f0c32156a00cc01d002a00347c087330a263f8c28d8e2d019611b423885270216099400c861f0c321eb4694833f006900763108018802b003400a85130016007405f80150a26002c0068e6f003a027c27b81a30042188430c82af0ac100860d1800d0aba3d3c170401d9cde3d4c4f74015801a00542ad4019801a156a00ac01f0c3e188430c85330a5e3d4400c835d06b60a2c00e80211816068c0ce822f002a30dc0198037057a183c07240378ada008600e862100320d6c145852f0a66186430f822f004200ce0078015026a23ea010c00d1f0237fc5a283c500b20a8419f86b10682014458c8ad0803b188400c835d1ea2056200cc0190c423d440068f81003a008409d8af480430034019401d8c3e007c278832300321fac06486211ea214bc006801d0c8a118421f8c0b0c0a15b411a86d3032e0414258816102ad0076239847f053500663108f510a5e186430f801f001a3e045b38b2d09e200645218605003a0db461b8268803b003c00e401996ce3d4405a836f00320076135810e801b05940b3800d0ab2092412585ad0b4e008400e8e0d062216a4029803706620a841c88398806f00340b38021003a0c442ac8e0d0496092402985a70b5a127401b85a905ce058c01e80a71c02244c1cc8c6d08c604d4743841b066a055c0c18852814f059c2d68eff15e900f62fe803c80a7027c489801e807b00f44158bc8807b3cfc278403789be3cfc7b5401d8b4e058c006824905ce15cc0b385ad0682003c00280db003a351c3cd84df01da053462e899918ae3a1405383cd18b100760068167001e169c0b1824905ce15cc1a0800501b6008412582a3003a017c01e837703f2007c1f2401d85460afc1fc8c5316d6315c01b801c807b0d042d685a7007a331c0a68e850836029a01ec00f0b4e2d141a0800501d6036c2d68bb916d6315c01e801d18a6180406e80a7029900761f1801c8043008405c85a70b5a02c41e3816302ce109457a800d049216b4352814718221352010c5a702c6003412482e70ae6059c2d6882b00a602ec06489fd084a05341b78021002a177c170405382c60034173882b00be16b426f85a7049215cc0b3824b042605a41a0800f06ee0014077805301b60ae45b58c5304e604020b4c5fd001a059c70683110a26007c0b182e71056017c06685ad0be2169c23989af078a) (ReplayFast.packedGroup 6 0x173c647828f05d201f41408005001a00dc0a7800f06de30dc01f8604801f008c1a08134801b0af4129804d0089001e0068293006e053c2c68015000e3d7a006c58d052600547af8b0d000f3d6c2e7863f01ba00ec1218a6e800b07ac0028893001a07ac00282fd05fe001c70680cd03f60d9477080a9001e3d7c64780e31eb603f401b85cf00dd00360f5800505fa0bfc0038e0d019a0bcc1b28ee1001a003e1888e0d0526217c7348f850162172c0cb8581008e117c233800e801b02a47af8f5b01fa00dc2e7814f10d20362003cb21000b07ac002802f000a001c0f5800d00a616347af87731cc2040476582c109a208d4799810f006e0342006cd55000a001c7af81eb065217f4730810106e23b2c160823509a214ec799815b021e00dc537814f018900160028347000a00641618357001a05d40e7401980320db4002800d1aaa001c7af81eb012227dc01a809d042a3d6c01b8179029e006c014810307f900a60a78f5f1762042c07c83e6803730dc230807b176100661a08004801b35540f58bcb042631b407a8030800f02a4006800503d6014c07a8215042605d40b885351aaa0ca47bb837506e223d43618c0b05da3b3419881c30052169408980190b0a0f24083879302b500160f58007000a014c00681eb000a006c017cbcb06e9006e033802f03d600146aa86c306ea3a8401b8041140a006c0214067800a07ac1ba8e611d962f2a017c005005e01060f583751cc201045e5402f829e3d7c0f58007000a0dc4029858d1ece0dd47308ea111ea02f45e582c1046a2b547ad8043029200ba029c7730c09001600381eb1aaa00145e5821318da00c6073805305863cac11a82811eb600547af852b0b9e323c31f80310fea158c2c688a2806304ac0a74005825e001c0f5800500ce08545f480e71e560b0c1a98d55015200dc01e8f3f1eb606bc00f89a3026e049c1e5810719da33bc5c98bcd080e1014018815480cf355457e87eb0172001c6aa820b01522bf43f58311007a3d6c01b814f00ce047479d8137020e33b420280d4824f2ec40858cdf07d22e3208ecf5f1aaa259c30281038b1a29bc2c780dc80cf20b408e403d8066052c60e400583d635543848afd01523d7c0b9800709622bd40338127027616ac0ad85f11886070c70c8e291d7600140a2803d020504ee09383f4826b32ac06e412787e205b2003c1eb01ea08541098d55000e049c0b9812f186e0df2097c0a9025d049e0f580f50426001c0548127025f0ba402f82c10082070c714412783d6355461b8cb501ea1de45c78bb0800f001c0f5837505da17f4009c59501b9001e0f580f50426355419483751cc223d41768ecb05821d6c6a3800707de004c0ad40c58aa20bac2c980c48183049c060412b80a2323c0348e87020e032c09b812b1eb501a602880370016395c289801f088a026c21f860317d6009c01580d300d100de09780370267002c289801f1f2100de09780511eb63d7c06c80cf14de173c01b823505d613ec098ce87026d04be06a8051191e3a1c0658f5b026e041c6f3412d84860372095c4911a7a0352094c203037d0006000813e81af000406b40fb800203ea035c00100d5048e0008476823300043044117800212fa08ac0010f1d043e00088a0821b000445b410b80020e72084c0010919041e00086b0820300047b740ff800208c207ec0010fe503be000883081db00044ff40eb8002267a074c00113d503960008a8a81c700044eb40dd800225ba06dc001138103660008aac81ab000457940cf80022a0a065c001165503260008a5e818f000445c40c58002249a061c00111d503060008942815f000448640ab80022362052c001129d020e00088d080c328dc09b4059892a04da017c28d0bca216a000c00100b200bc7ae40598a6239e46834051801a3a2a017c62700c2030c055876100b200bc24a8050805f00bc0614051895a04da017c00100b212bc02880a5005e02bc39f80b101561d7c08a812b00c21754282870501050296055875f0256018411a84a10c0d01ce74d850c80c300bc18e4059818604ac055875f0e6e016411a802f014a0184546802f00b208d409580ab0ebe1cdc05280610f061c8436780510ffa27b457880731b620c7c4648a6d0c1600d47cb81171e55029609580ab0ebe016411a84a1005e181c56c4059829e04ac0178059154e32444a8830b1289016602c8051005e02bc055875f0d9e173c2ea89ed15e225140ae811114d90166028802f0e7e02ac3af86cf0ec21504313813700b212b405289ed128a057453640a58b9e014405780b115e102567c58c0280f33834417829300ea02fc3eb83c30093104c2f1847d08e500be683800100a221540638003005e1504024807902be0a4c02d84d080f3025403c82bb02be01d42098e1c809300040288855013601e4063800315ce00bc05587650de21d7c39086cf025608d412180c505761f5c61f831312a201cc0248883026e091c06080a4818b00bc028885500f2000411a8f090136031c06480c5026d03260018ae7048601244a840c581820312024c641005e02ac0638ae70ebe15041008048818f25cc02840c5818a0296071849d1cd6399c24280a51a521ccc30c80cb045e0cfa060c2911341026642f80e88107189c7b9874a80a3030441f84cd0106014408380af0006341a028cbdd00a1))) (q (ReplayFast.packedGroup 6 0x8426a402f804a1482016c00f004a004461f82990a4100560a7800f002213ec0438014803300b414c87690b9a11ac1c2401580b2397c00c8015003a309c79a4029801e036a011c00f0a821e7c003864109fa002c07583a300da00f2005c5d7000e190427e8245007a12942aa40078032009400780110016001c0118031005e11c475f400b9f6a0d841af86211fa5001e0078011002a00740038b69160a2b1c016836100c23cfc18d4007800e37d40184007801e00440218afd002a0074014803301e603d40038ac7005a244c0304007816a053c00780110d0218347aa8f5f0f3e011470c85c30c0a1634003815b0a520d1c036800a800f013c1a3806d000d011600e835f06ba170c2e2861d062218141a280451a4a15ec4c64045980e0372019c0cd105a07ac5ef8032802b005400d802e80873e0c00c8059005e007472f801b159500de01c80cb01ae150a007c045001e00640548f5f0a0a00141af835d05020a4c3118f5b005e0ffc5f8400f81523d7c32084fb006e3d6c149804301aa17540028e531f2a0d7c18185e30bca064c050800e806f00dc022c04301a900de2d880a91ebe00dc31487ef091e00e469e4031803200c2021c005050a04ca020ca6f023e030a01fc151070900f631480b680731444065403589822ec2019c4f3026d00c627a8136805f13dc09b4029883204da011c41d026d007e0d081368037107c09b4019833604da00ac49b026d004e0dc80551009003628380c280172d3c3fa400980da1dc2003cbb10c0a320403181230af6301a002c0050256001c002800d001630fc0ad80091c1a0dbc18883611356061c7af852900263cac4c482ff14863ae411a80bf011e217c29e85cb119a0ffc20e81370dc6041c27287930e5a16347934013800e0014006800b00120c441b0836d06de383401a89251c6a0afc0258015034604944288769044620342f88012802b0014003800d001600247068035124a26ac1b6836f1bb900260038005001a002c3f589990272002400a8111050603da00ac82b1249002600287eb000e0034005805f131220dc31083550b9a3c4c00482cc801730fc0ad800b000600540a08bb1005e01e411a80f700fe00247af85290b2200cc11687f4801b0014003800d00061f5c017801500f203dc03f80090066016c00c805f106e188c06f401980b601fc04d802d012a0414038401585fe3a62006c9ab00763d7a002c00d000a00547aa8f5f0076001400a8f551ebe0d9400c8039025a29ba00cc007002a30fc0ad80051eaa0b0417981bb001a053c1b2801b003e044400c401f9ebe06ec0a780dd0b2602140114019800e005461f815b000a3d547af852905820bf439f80b1003220da00acf5b0c7e0054006810f000e001416082c501020bf417f82f30e7e00c401488370272188c1aa801f09f100a66198029013e015a018cf5b002a3d7c295863f001a043c003800505820b1404082fd05e6006441b8029020e001c00a800d021e3d6c31f8f5f0a56006400282c105fa20dc28989e9058a1cfc01880970bf217fc6598439065e0cc429c8118803304240a783110192035c7808a6e800b00340038365000a02ec11a80391ebe006401dc5d501a900e6308814114de0364368811100d5006661f815b1ebe14a411a814f022e1dc2007c74d14dd00161b2800d046a3d6c00a80fd021e0064002819b1ac218341294005800a0224007401b9a7e0392002c365001a08d47ad801501fa043c00c8007000a0d8400d8097118900c618c854480333d7c0dd814f00320b6c011401b802a0c5c129400f826e0054006810f01fa053c0038361030e041c07f84e3182a29ba006c00b000e001400680a917663b2c72b80890c0600f2006c00f0902006c00680151cae002c791815101a600e4220802c801b006c7ad80151ebe173c0dd800b026e19040a7800706ca0b04179800c805306ec0a7836506220d843258d3f030e1aac06388f70379006e00780071cf6395c00d80f101660dbc04c80748037003c73d8e57000e1f5c002801b0c46187431083110632022c2e48f851332139c1788e2700030d04000401b9cf6002c2da807706c1003e00780a91ebd003e5d8800706ca003c7ad8c3f02b6164400d84cb005100be0788079016500a654c8083032a080c1bf86eb0146029200dc3a10fdd003e1b285b10051001e007800705760a4c1a9814b1e99003e00382bb06ae00140e68293002a043c00382f31eb60d9431f8c8f161a003669f80d8800f0a4c7ad863f06ae0a041b28007176200bc00a8f5f191e043c295800d026e003c5868019073e12ac5f88bfb0bb60ffc2c68605112a3d82007c00d026e00bc1ab800500360732006c293005e00540878c8f1ebe001c5d88f5b051e0a04002836509b61b8c0188f5f1eb60a0400682c70102003c06080e88063136c371863f0f620062017c00717620a4c1ab800506ca2ecc014cf5b0c7e00540348f5f0b9e323c265802395322014041401b85260d4c147835705d201f436a85a50122025c44280e10b5207e408d846908da0e6200cc0fb0ede0392007c52b0b9e1014032839f0e29001e1498353000e12040a5843e800f0a4c7ad80151ebe14ac2e78c8f06ae0ba403e8281000e003c5868f5b0c7e0d942b186a30bb618142438427110a04dc086840501f61dba007c00705263d6c00a8f5f0a56) (q (ReplayFast.packedGroup 4 0x12ec3f74001800204ac008800f01523d7c0008f5b0b9e03f4006800514dd004606c800f018602a47af80011eb6173c07e86290025001600880148003001473980a9001e0a4c7cb867d1f2a394c1af85e30c46187418c80190036005c0f381ef003e00fc3eb84e70001005e7ca85e31ce6217c52180171e55006e1498d78803302a47af882f02b614a40028f971ca60c64007867d1ce618a400c80b30ffd006630e83030c460ffc00686e9006e006a00bc29306b60c641af867d016a0234794801b158d004e0088012802b2b84064401180821fba005c505168e319a004c00f0242001e00882d9001e001c320800b002a00a47af85d7003200243208613002d00663f7800b1ebe008c08a40178bae16f45374011801e004400c800b000e009400b801d0c3a0c445638537187e3f1c2f08fb5071e263200ec00f00523d7c2eb80110016005400c8007004a005c12a841700723d7c314806d1f8e320c1ff83410afa122c039401982b6002c00a80291ebe001c320805d01b9005e013802b0a7e0062005c0070072005c3f7848f029e003c00880291ebe175c314800b0b323f1a005c15b002e1fbc0a780070c823d7c014805d001602ba00bc003000e003c0088417005a19c40248003001e0094008802f002e14fc00e8299032602b45d1808f0126) (ReplayFast.packedGroup 3 0x800300a20012001c0d9000604c40024003800e000c06d85d901a9001e00380db001a19040028009001603b40558b470251002e0058491000200e453780d50c5a34f47ad8e7b00690036004800c8017001c004800d0002001432080a71eaa08d45378b470aa9001e0008005019e03bc0658a6f007216bc248862d0b06030a000c0031ebe00ec002800114de003c18380070202002c06a400f8002001c067400194de000c00680011ebe03542ea812d05d5000600080030186036c06a806d01b23d7c314800f056e0bd406e400f800a19040984003800a000c01a80ca8003000406740058196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23386 : (runProg 6 (evenMask 217) (s23386,get4 s23386 0) p23386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s23386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z771 48),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1873,Z7155,Z1873,Z1873⟩,(R u120 Z2923 120)⟩,⟨⟨Z247,(R Z4906 u84 84),Z247,Z247⟩,⟨Z1023,(R (R Z5583 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u120 Z2068 120),(R Z7526 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R (R Z5073 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5766 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2358 62),Z7781,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3642⟩,⟨⟨(R Z596 u108 108),(R Z5220 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6816,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2658,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5432 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z7217 u28 28),Z1919,Z1919⟩,(R u121 Z2962 121)⟩,⟨⟨Z295,(R Z4946 u90 90),Z295,Z295⟩,⟨Z1075,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1075,Z1075⟩,⟨(R u44 Z2147 44),(R Z7596 u28 28),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3446⟩,⟨⟨Z461,(R Z5103 u84 84),Z461,Z461⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5805 u107 107) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 Z2463 48),Z7852,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3708⟩,⟨⟨Z641,(R (R Z5267 u63 63) u127 127),Z641,Z641⟩,⟨Z1726,Z6876,Z1726,Z1726⟩,Z2686,Z4082⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4782 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z877,Z5467,Z877,Z877⟩,⟨(R (R Z1973 u98 98) u118 118),Z7298,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z5001 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z7690 u28 28),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3531⟩,⟨⟨Z514,(R Z5144 u84 84),Z514,Z514⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5862 u63 63) u124 124) u127 127),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,Z2560,Z3801⟩,⟨⟨Z679,(R (R (R Z5312 u63 63) u124 124) u127 127),Z679,Z679⟩,⟨(R Z1813 u107 107),(R Z6961 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2757,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4859 u107 107),Z163,Z163⟩,⟨Z958,(R Z5509 u96 96),Z958,Z958⟩,⟨(R u71 Z2010 71),(R Z7451 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341⟩,⟨⟨(R u7 Z343 7),(R (R Z5035 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R Z5723 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2316,(R (R Z7746 u28 28) u98 98),Z2316,Z2316⟩,Z3593⟩,⟨⟨(R u44 Z555 44),(R Z5179 u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6754 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3860⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1832 44),Z7069,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u120 Z2852 120),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,(R (R Z5406 u90 90) u124 124),Z785,Z785⟩,⟨Z1893,Z7166,Z1893,Z1893⟩,(R u57 Z2939 57)⟩,⟨⟨Z270,(R Z4913 u84 84),Z270,Z270⟩,⟨Z1049,(R Z5598 u96 96),Z1049,Z1049⟩,⟨(R Z2078 u112 112),Z7547,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R (R Z5080 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5777 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2365 62),(R Z7802 u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3649⟩,⟨⟨Z609,(R (R Z5234 u63 63) u127 127),Z609,Z609⟩,⟨(R u1 Z1666 1),Z6837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2664,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4714 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5444,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z7236,Z1923,Z1923⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z304 7),Z4956,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5648 u96 96) u124 124),Z1082,Z1082⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z7621,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,Z3456⟩,⟨⟨Z470,(R (R (R Z5114 u63 63) u84 84) u127 127),Z470,Z470⟩,⟨(R Z1363 u28 28),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨Z649,Z5273,Z649,Z649⟩,⟨Z1736,Z6892,Z1736,Z1736⟩,Z2695,Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4797 u90 90) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5475 u107 107),Z897,Z897⟩,⟨Z1977,Z7398,Z1977,Z1977⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5011 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5697 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u44 Z2252 44),(R Z7711 u98 98),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3547⟩,⟨⟨Z522,(R Z5151 u84 84),Z522,Z522⟩,⟨Z1447,Z6111,Z1447,Z1447⟩,Z2573,Z3809⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1817 u107 107),(R Z6995 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2767 u118 118) u125 125),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4866 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5531 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z7465 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u71 Z363 71),(R (R Z5050 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5739,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,(R Z7753 u28 28),Z2332,Z2332⟩,Z3614⟩,⟨⟨(R u44 Z564 44),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1558,Z6782,Z1558,Z1558⟩,Z2623,Z3868⟩,⟨⟨(R u71 Z736 71),(R Z5369 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1836 44),(R Z7074 u98 98),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u120 Z2858 120),(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4614 u107 107) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5413 u90 90) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1899,Z7195,Z1899,Z1899⟩,(R u57 Z2944 57)⟩,⟨⟨Z287,(R (R (R Z4920 u63 63) u84 84) u127 127),Z287,Z287⟩,⟨Z1056,(R Z5609 u96 96),Z1056,Z1056⟩,⟨(R u57 Z2095 57),Z7586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u65 Z431 65),(R (R Z5089 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5784 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2402 48),(R Z7811 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3665⟩,⟨⟨Z625,Z5247,Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z6843 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2669,Z4028⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5453 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z7255 u28 28),Z1931,Z1931⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4965 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1095,Z5659,Z1095,Z1095⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z7643 u28 28),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z481,(R (R (R Z5125 u84 84) u96 96) u124 124),Z481,Z481⟩,⟨Z1374,(R (R Z5831 u63 63) u127 127),Z1374,Z1374⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨Z653,(R (R (R Z5284 u63 63) u107 107) u127 127),Z653,Z653⟩,⟨Z1773,(R Z6922 u28 28),Z1773,Z1773⟩,Z2719,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4836 u96 96) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u84 84),(R Z5486 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z7413 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319⟩,⟨⟨(R u7 Z335 7),(R Z5019 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2258 44),(R Z7735 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3566⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1472 u30 30),(R Z6409 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2582,Z3825⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1821,(R Z7043 u28 28),Z1821,Z1821⟩,(R u62 Z2780 62),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4872 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,Z5547,Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z7491 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R u71 Z367 71),(R (R Z5060 u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7761 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z578,(R Z5193 u90 90),Z578,Z578⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6796 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2642,Z3876⟩,⟨⟨(R u71 Z745 71),(R Z5374 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1854,Z7079,Z1854,Z1854⟩,(R u128 (R u120 Z2909 120) 128),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5422 u107 107),Z811,Z811⟩,⟨Z1905,Z7202,Z1905,Z1905⟩,(R u121 Z2955 121)⟩,⟨⟨Z291,(R (R Z4936 u63 63) u127 127),Z291,Z291⟩,⟨Z1067,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z7591 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨Z452,(R Z5098 u84 84),Z452,Z452⟩,⟨(R u121 Z1280 121),(R (R Z5794 u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7830,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3689⟩,⟨⟨Z632,Z5258,Z632,Z632⟩,⟨(R Z1706 u98 98),(R Z6858 u98 98),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2676,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4755 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z868,Z5458,Z868,Z868⟩,⟨Z1948,Z7281,Z1948,Z1948⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4989 u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5668,Z1103,Z1103⟩,⟨Z2207,Z7672,Z2207,Z2207⟩,Z3517⟩,⟨⟨(R Z490 u90 90),(R Z5133 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1389,(R Z5855 u124 124),Z1389,Z1389⟩,(R u121 Z2547 121),Z3778⟩,⟨⟨(R Z675 u30 30),(R Z5301 u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1790,(R Z6936 u28 28),Z1790,Z1790⟩,Z2740,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4847 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5502 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z7446 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R (R Z5027 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2266 44),(R Z7740 u28 28),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3572⟩,⟨⟨Z548,(R Z5168 u84 84),Z548,Z548⟩,⟨Z1490,(R Z6738 u28 28),Z1490,Z1490⟩,Z2590,Z3837⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1826 44),Z7059,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u62 Z2792 62),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4882 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R (R Z5558 u63 63) u107 107) u127 127),Z982,Z982⟩,⟨(R Z2053 u56 56),Z7515,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3384⟩,⟨⟨Z387,(R Z5067 u84 84),Z387,Z387⟩,⟨(R Z1205 u56 56),(R Z5757 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2347 u125 125),(R Z7769 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3635⟩,⟨⟨Z589,(R (R (R Z5207 u63 63) u90 90) u127 127),Z589,Z589⟩,⟨(R Z1605 u127 127),Z6807,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2647,Z3881⟩,⟨⟨(R u71 Z751 71),(R (R Z5380 u90 90) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1867 u98 98),Z7127,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u128 (R u120 Z2913 120) 128),(R Z4520 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z774 48),(R Z5393 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1874,Z7157,Z1874,Z1874⟩,(R u128 (R u120 Z2924 120) 128)⟩,⟨⟨Z267,(R (R Z4908 u84 84) u96 96),Z267,Z267⟩,⟨Z1032,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1032,Z1032⟩,⟨Z2069,(R Z7528 u28 28),Z2069,Z2069⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R (R Z5077 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5767 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7794,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3644⟩,⟨⟨(R Z597 u108 108),(R (R Z5221 u63 63) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2660,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4690 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z5434 u96 96) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,Z7227,Z1920,Z1920⟩,(R u121 Z2963 121)⟩,⟨⟨Z296,(R (R Z4950 u90 90) u124 124),Z296,Z296⟩,⟨Z1076,(R (R Z5641 u96 96) u124 124),Z1076,Z1076⟩,⟨(R u44 Z2149 44),Z7612,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3451⟩,⟨⟨Z462,(R Z5105 u84 84),Z462,Z462⟩,⟨(R Z1312 u28 28),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u48 (R u44 Z2472 44) 48),Z3713⟩,⟨⟨Z644,(R Z5268 u107 107),Z644,Z644⟩,⟨Z1729,Z6886,Z1729,Z1729⟩,(R Z2689 u56 56),Z4084⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4786 u90 90) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R Z5471 u124 124),Z879,Z879⟩,⟨(R (R Z1974 u110 110) u118 118),Z7301,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z328 71),Z5002,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5686 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z7691 u28 28),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3534⟩,⟨⟨Z515,(R (R Z5146 u84 84) u124 124),Z515,Z515⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5865 u63 63) u127 127),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2561,Z3803⟩,⟨⟨Z680,(R Z5317 u90 90),Z680,Z680⟩,⟨Z1814,(R Z6992 u28 28),Z1814,Z1814⟩,Z2761,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z164,Z4862,Z164,Z164⟩,⟨(R Z964 u84 84),(R (R (R Z5520 u63 63) u96 96) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z7454,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u7 Z344 7),Z5043,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2318,(R Z7749 u28 28),Z2318,Z2318⟩,Z3595⟩,⟨⟨Z557,(R (R Z5181 u84 84) u124 124),Z557,Z557⟩,⟨(R Z1499 u125 125),(R Z6769 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5363 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1833 44),Z7070,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u120 Z2854 120),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4576,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,(R (R (R Z5407 u63 63) u90 90) u127 127),Z795,Z795⟩,⟨Z1894,Z7171,Z1894,Z1894⟩,(R u57 Z2941 57)⟩,⟨⟨Z272,(R Z4915 u84 84),Z272,Z272⟩,⟨Z1051,(R (R Z5606 u96 96) u124 124),Z1051,Z1051⟩,⟨Z2083,(R Z7568 u28 28),Z2083,Z2083⟩,Z3418⟩,⟨⟨(R u65 Z424 65),(R (R Z5082 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2367 62),(R Z7806 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3651⟩,⟨⟨Z620,(R Z5243 u96 96),Z620,Z620⟩,⟨(R u1 Z1668 1),(R Z6839 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2665,Z4010⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4718 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5445 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z7242,Z1924,Z1924⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z306 7),Z4958,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1088,Z1088⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7622,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3458⟩,⟨⟨Z473,(R (R Z5117 u84 84) u96 96),Z473,Z473⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨Z650,(R Z5275 u124 124),Z650,Z650⟩,⟨Z1737,Z6895,Z1737,Z1737⟩,(R u120 Z2698 120),Z4106⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4804 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5476 u107 107),Z909,Z909⟩,⟨(R u7 Z1981 7),Z7400,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),Z5013,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5700 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z7717,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,Z3550⟩,⟨⟨Z540,(R Z5152 u84 84),Z540,Z540⟩,⟨Z1461,Z6151,Z1461,Z1461⟩,Z2576,Z3818⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5330 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1818,(R Z6996 u28 28),Z1818,Z1818⟩,(R (R Z2769 u118 118) u125 125),(R Z4272 u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4868 u107 107),Z189,Z189⟩,⟨Z969,Z5532,Z969,Z969⟩,⟨(R u71 Z2019 71),(R Z7467 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5741 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,(R Z7754 u28 28),Z2334,Z2334⟩,Z3615⟩,⟨⟨Z573,(R (R Z5188 u84 84) u124 124),Z573,Z573⟩,⟨Z1559,(R Z6783 u28 28),Z1559,Z1559⟩,Z2630,Z3873⟩,⟨⟨(R u71 Z739 71),(R (R Z5371 u90 90) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1838 44),Z7075,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2863,(R Z4454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1900,Z7196,Z1900,Z1900⟩,(R u57 Z2946 57)⟩,⟨⟨Z288,Z4927,Z288,Z288⟩,⟨Z1058,(R Z5611 u96 96),Z1058,Z1058⟩,⟨Z2105,(R Z7588 u28 28),Z2105,Z2105⟩,Z3425⟩,⟨⟨Z436,(R Z5091 u84 84),Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5785 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7821,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3670⟩,⟨⟨Z628,Z5248,Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z6845 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2670,Z4030⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4733 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5454,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z7262,Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4978 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u30 30),(R Z5661 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2194 44),(R Z7649 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3500⟩,⟨⟨Z484,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z484,Z484⟩,⟨Z1376,(R Z5833 u124 124),Z1376,Z1376⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨Z654,(R Z5290 u124 124),Z654,Z654⟩,⟨Z1787,Z6923,Z1787,Z1787⟩,Z2722,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4838,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5487 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7434 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321⟩,⟨⟨(R u7 Z336 7),(R (R Z5020 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5711,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z7736 u28 28),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3568⟩,⟨⟨(R Z545 u107 107),(R (R Z5159 u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1484,(R Z6411 u28 28),Z1484,Z1484⟩,Z2584,Z3830⟩,⟨⟨Z705,(R (R Z5342 u90 90) u96 96),Z705,Z705⟩,⟨Z1822,Z7053,Z1822,Z1822⟩,(R u62 Z2781 62),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4874 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5549 u124 124),Z976,Z976⟩,⟨Z2024,Z7494,Z2024,Z2024⟩,Z3375⟩,⟨⟨(R u71 Z368 71),(R Z5063 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7766 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z583,(R Z5197 u90 90),Z583,Z583⟩,⟨(R (R Z1602 u96 96) u127 127),Z6799,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2643,Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5376 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1863,Z7080,Z1863,Z1863⟩,(R u120 Z2910 120),(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5425,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,Z7204,Z1908,Z1908⟩,(R u121 Z2956 121)⟩,⟨⟨Z292,(R Z4941 u90 90),Z292,Z292⟩,⟨Z1070,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1070,Z1070⟩,⟨(R u121 Z2126 121),(R Z7592 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨Z453,(R (R Z5100 u84 84) u124 124),Z453,Z453⟩,⟨(R Z1282 u90 90),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7831,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3691⟩,⟨⟨Z635,Z5262,Z635,Z635⟩,⟨Z1718,(R Z6861 u98 98),Z1718,Z1718⟩,Z2680,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4758 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,Z5459,Z869,Z869⟩,⟨Z1949,Z7291,Z1949,Z1949⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5670 u124 124),Z1105,Z1105⟩,⟨(R u48 (R u44 Z2243 44) 48),Z7685,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3519⟩,⟨⟨(R Z491 u90 90),(R (R Z5136 u84 84) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R (R Z5856 u63 63) u127 127),Z1390,Z1390⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨(R Z676 u30 30),(R (R Z5302 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1791,Z6937,Z1791,Z1791⟩,Z2741,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4849,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z5504 u124 124),Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z7447 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3327⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5719 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R (R Z7741 u28 28) u98 98),Z2295,Z2295⟩,Z3574⟩,⟨⟨(R u44 Z550 44),(R (R Z5170 u84 84) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6750,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3854⟩,⟨⟨(R u7 Z714 7),(R Z5353 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1827 44),Z7062,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2825,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z983,(R (R Z5565 u63 63) u127 127),Z983,Z983⟩,⟨Z2057,Z7520,Z2057,Z2057⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R Z5069 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R (R Z5759 u107 107) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7770 u98 98),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3637⟩,⟨⟨Z593,Z5211,Z593,Z593⟩,⟨Z1614,(R Z6808 u28 28),Z1614,Z1614⟩,Z2649,Z3898⟩,⟨⟨Z758,(R (R (R Z5381 u63 63) u90 90) u127 127),Z758,Z758⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7128 u28 28),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u120 Z2914 120),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z777 48),(R (R Z5395 u90 90) u124 124),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1879,Z7162,Z1879,Z1879⟩,(R u120 (R Z2927 u118 118) 120)⟩,⟨⟨Z268,(R Z4910 u84 84),Z268,Z268⟩,⟨Z1044,(R (R Z5596 u96 96) u124 124),Z1044,Z1044⟩,⟨(R u120 Z2072 120),(R Z7529 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R (R Z5078 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5774,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7798 u98 98),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3645⟩,⟨⟨(R Z598 u108 108),Z5227,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1659,Z6832,Z1659,Z1659⟩,Z2661,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4692 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z5441 u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,Z7231,Z1921,Z1921⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z297,(R (R (R Z4951 u63 63) u90 90) u127 127),Z297,Z297⟩,⟨Z1077,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1077,Z1077⟩,⟨(R u44 Z2151 44),Z7613,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3452⟩,⟨⟨Z464,(R Z5111 u84 84),Z464,Z464⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R u48 Z2478 48) u64 64),Z3729⟩,⟨⟨Z646,Z5269,Z646,Z646⟩,⟨Z1734,Z6889,Z1734,Z1734⟩,(R Z2692 u56 56),(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4789 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R (R Z5472 u63 63) u127 127),Z882,Z882⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7322 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z329 71),Z5006,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5693,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z7695 u28 28),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3545⟩,⟨⟨Z517,(R (R (R Z5147 u63 63) u84 84) u127 127),Z517,Z517⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5868 u63 63) u124 124) u127 127),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2567,Z3805⟩,⟨⟨Z683,(R Z5321 u90 90),Z683,Z683⟩,⟨(R Z1815 u107 107),(R (R Z6993 u28 28) u98 98),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2764,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z165,Z4863,Z165,Z165⟩,⟨(R Z966 u84 84),Z5527,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z7461 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u71 Z361 71),(R Z5045 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5726,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2319,(R Z7751 u28 28),Z2319,Z2319⟩,Z3596⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1553,Z6779,Z1553,Z1553⟩,Z2619,Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5365 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R Z7072 u28 28),Z1834,Z1834⟩,(R u120 Z2855 120),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4592 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u96 96),(R (R Z5410 u90 90) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1897,Z7190,Z1897,Z1897⟩,(R u57 Z2942 57)⟩,⟨⟨Z285,(R Z4917 u84 84),Z285,Z285⟩,⟨Z1053,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1053,Z1053⟩,⟨(R u57 Z2086 57),(R Z7578 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3420⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5781 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),(R Z7809 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3661⟩,⟨⟨Z621,(R (R Z5245 u96 96) u124 124),Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R Z6840 u28 28) u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2666,Z4012⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4720 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z5446,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z7247,Z1925,Z1925⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z315 7),Z4960,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1089,(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),Z1089,Z1089⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z7630,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3469⟩,⟨⟨Z477,(R (R Z5122 u84 84) u96 96),Z477,Z477⟩,⟨Z1369,(R Z5826 u124 124),Z1369,Z1369⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨Z651,(R (R Z5276 u63 63) u127 127),Z651,Z651⟩,⟨Z1738,Z6900,Z1738,Z1738⟩,(R u120 Z2704 120),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4828 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5479 u107 107) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z7401 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317⟩,⟨⟨(R u71 Z333 71),Z5015,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R (R Z7733 u28 28) u98 98),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3563⟩,⟨⟨(R Z541 u107 107),(R Z5153 u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),Z6159,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2579,Z3823⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5332 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1819,(R Z6998 u28 28),Z1819,Z1819⟩,(R (R Z2770 u118 118) u125 125),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4870 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z971,(R (R Z5541 u63 63) u127 127),Z971,Z971⟩,⟨(R u71 Z2021 71),Z7473,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R u71 Z365 71),(R (R Z5057 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z7756 u28 28),Z2336,Z2336⟩,Z3616⟩,⟨⟨Z574,(R (R (R Z5189 u63 63) u84 84) u127 127),Z574,Z574⟩,⟨Z1590,Z6793,Z1590,Z1590⟩,Z2632,Z3874⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1850,Z7076,Z1850,Z1850⟩,Z2864,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1902,Z7200,Z1902,Z1902⟩,(R u57 Z2947 57)⟩,⟨⟨Z289,Z4931,Z289,Z289⟩,⟨Z1062,(R Z5613 u96 96),Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨Z440,(R Z5092 u84 84),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7822,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3671⟩,⟨⟨Z629,Z5254,Z629,Z629⟩,⟨(R u65 Z1703 65),(R Z6846 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2674,Z4032⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5455 u107 107),Z864,Z864⟩,⟨Z1942,(R Z7266 u98 98),Z1942,Z1942⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),(R Z4983 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),Z5666,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2196 44),(R Z7660 u98 98),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3505⟩,⟨⟨(R Z487 u90 90),(R Z5128 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1379,(R (R Z5834 u63 63) u127 127),Z1379,Z1379⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z657,(R (R Z5291 u63 63) u127 127),Z657,Z657⟩,⟨Z1788,Z6926,Z1788,Z1788⟩,Z2729,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),Z5495,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z7444 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323⟩,⟨⟨(R u7 Z337 7),(R Z5021 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5713,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 (R u44 Z2260 44) 48),(R Z7738 u28 28),(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,Z3569⟩,⟨⟨Z546,(R (R (R Z5163 u84 84) u107 107) u124 124),Z546,Z546⟩,⟨Z1485,(R Z6721 u28 28),Z1485,Z1485⟩,Z2585,Z3833⟩,⟨⟨(R u7 Z707 7),(R (R Z5346 u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1823 44),Z7056,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u62 Z2789 62),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,(R (R Z5550 u63 63) u127 127),Z977,Z977⟩,⟨Z2030,Z7499,Z2030,Z2030⟩,Z3380⟩,⟨⟨(R u71 Z369 71),(R (R Z5064 u84 84) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z5755 u107 107),Z1193,Z1193⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7767 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3632⟩,⟨⟨Z584,(R Z5204 u90 90),Z584,Z584⟩,⟨(R (R Z1603 u96 96) u127 127),Z6801,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2645,Z3878⟩,⟨⟨(R u71 Z748 71),(R Z5377 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1865 u98 98) u108 108),Z7081,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u120 Z2911 120),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5430 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z7205 u28 28),Z1911,Z1911⟩,(R u121 Z2957 121)⟩,⟨⟨Z293,(R Z4942 u90 90),Z293,Z293⟩,⟨Z1072,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z7594 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨Z456,(R (R (R Z5101 u63 63) u84 84) u127 127),Z456,Z456⟩,⟨Z1296,(R Z5802 u107 107),Z1296,Z1296⟩,⟨(R u48 (R u44 Z2459 44) 48),Z7840,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3696⟩,⟨⟨Z637,Z5264,Z637,Z637⟩,⟨Z1723,Z6864,Z1723,Z1723⟩,Z2681,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z5462 u124 124),Z873,Z873⟩,⟨Z1954,Z7295,Z1954,Z1954⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4991,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5671 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u44 Z2245 44),(R Z7688 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3521⟩,⟨⟨Z493,(R (R (R Z5137 u63 63) u84 84) u127 127),Z493,Z493⟩,⟨Z1391,(R Z5858 u124 124),Z1391,Z1391⟩,(R u121 Z2550 121),Z3784⟩,⟨⟨(R Z677 u30 30),(R Z5308 u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1794,Z6940,Z1794,Z1794⟩,Z2743,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4850 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R (R Z5505 u63 63) u127 127),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z7448 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨(R u7 Z341 7),Z5030,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5720 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2304,(R (R Z7742 u28 28) u98 98),Z2304,Z2304⟩,Z3589⟩,⟨⟨Z551,(R (R (R Z5171 u63 63) u84 84) u127 127),Z551,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),Z6751,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2608 u118 118) u122 122),Z3858⟩,⟨⟨(R u7 Z716 7),(R (R Z5354 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1829 44),Z7067,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2848 u56 56),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,(R (R Z5576 u63 63) u127 127),Z986,Z986⟩,⟨(R u120 Z2059 120),(R Z7522 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3386⟩,⟨⟨(R u1 Z392 1),(R (R Z5071 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),(R Z7773 u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3639⟩,⟨⟨(R Z594 u108 108),(R Z5213 u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6811,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2652,Z3974⟩,⟨⟨Z761,(R (R Z5382 u90 90) u107 107),Z761,Z761⟩,⟨(R (R Z1870 u98 98) u108 108),Z7144,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u128 (R u120 Z2921 120) 128),(R (R Z4552 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,(R (R (R Z5396 u63 63) u90 90) u127 127),Z779,Z779⟩,⟨Z1885,Z7164,Z1885,Z1885⟩,(R u57 Z2938 57)⟩,⟨⟨Z269,(R Z4911 u84 84),Z269,Z269⟩,⟨Z1046,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1046,Z1046⟩,⟨(R u120 Z2075 120),(R Z7530 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5775,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7801 u98 98),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3647⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨(R u1 Z1663 1),Z6834,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2662,(R Z3998 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4708 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1922,Z7232,Z1922,Z1922⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z298,Z4955,Z298,Z298⟩,⟨Z1079,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1079,Z1079⟩,⟨Z2161,Z7615,Z2161,Z2161⟩,Z3454⟩,⟨⟨Z467,(R (R Z5113 u84 84) u124 124),Z467,Z467⟩,⟨Z1341,(R (R Z5812 u107 107) u124 124),Z1341,Z1341⟩,Z2507,Z3732⟩,⟨⟨Z647,Z5271,Z647,Z647⟩,⟨Z1735,(R Z6891 u28 28),Z1735,Z1735⟩,(R u120 Z2693 120),Z4092⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4790 u90 90) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R Z5473 u107 107),Z884,Z884⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7353 u28 28),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z330 71),(R Z5010 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5696 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2250 44),(R Z7705 u98 98),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3546⟩,⟨⟨Z518,(R (R Z5148 u84 84) u107 107),Z518,Z518⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5871 u63 63) u124 124) u127 127),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2572,Z3806⟩,⟨⟨Z689,(R (R Z5325 u90 90) u124 124),Z689,Z689⟩,⟨(R Z1816 u107 107),(R Z6994 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨Z182,Z4864,Z182,Z182⟩,⟨(R Z967 u84 84),(R Z5530 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z7463 u98 98),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨(R u71 Z362 71),(R (R Z5046 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5731 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2320,(R Z7752 u28 28),Z2320,Z2320⟩,Z3613⟩,⟨⟨(R u44 Z561 44),(R (R Z5185 u84 84) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1554,Z6780,Z1554,Z1554⟩,Z2620,Z3866⟩,⟨⟨(R u71 Z733 71),(R Z5367 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1835 44),Z7073,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u120 Z2857 120),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4600 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1898,(R Z7192 u28 28),Z1898,Z1898⟩,(R u57 Z2943 57)⟩,⟨⟨Z286,(R (R Z4919 u84 84) u124 124),Z286,Z286⟩,⟨Z1054,(R (R Z5608 u96 96) u107 107),Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z7581,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,(R Z7810 u98 98),Z2401,Z2401⟩,Z3663⟩,⟨⟨Z623,(R (R (R Z5246 u63 63) u96 96) u127 127),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z6841 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2668,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4730 u63 63) u124 124) u127 127),Z35,Z35⟩,⟨(R u65 Z853 65),(R Z5452 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z7248 u28 28),Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z317 7),(R Z4964 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1092,Z5653,Z1092,Z1092⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7631,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z479,(R (R Z5123 u84 84) u96 96),Z479,Z479⟩,⟨Z1372,(R (R Z5827 u63 63) u127 127),Z1372,Z1372⟩,(R u121 Z2535 121),Z3739⟩,⟨⟨Z652,(R (R Z5283 u107 107) u124 124),Z652,Z652⟩,⟨Z1765,Z6920,Z1765,Z1765⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4829 u96 96) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z7412,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨Z334,Z5017,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5703 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z7734 u28 28),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3564⟩,⟨⟨(R Z543 u107 107),(R (R Z5155 u84 84) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1470 u30 30),(R Z6363 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2581,Z3824⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5336 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u44 Z1820 44),(R Z6999 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u62 Z2777 62),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4871 u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z973,Z5545,Z973,Z973⟩,⟨(R u71 Z2022 71),Z7490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨(R u71 Z366 71),(R Z5058 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5748 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,(R Z7760 u28 28),Z2339,Z2339⟩,Z3618⟩,⟨⟨Z577,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z577,Z577⟩,⟨Z1591,Z6795,Z1591,Z1591⟩,Z2635,Z3875⟩,⟨⟨(R u71 Z742 71),(R (R Z5373 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1851,Z7077,Z1851,Z1851⟩,(R Z2877 u127 127),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z5420,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1903,Z7201,Z1903,Z1903⟩,(R u57 Z2948 57)⟩,⟨⟨Z290,(R Z4935 u124 124),Z290,Z290⟩,⟨Z1064,(R (R Z5615 u96 96) u124 124),Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R Z7590 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨Z446,(R Z5096 u84 84),Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z5792 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7826,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3677⟩,⟨⟨Z631,(R (R Z5257 u63 63) u127 127),Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z6856 u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2675,Z4036⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4749 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z866,Z5456,Z866,Z866⟩,⟨Z1943,Z7275,Z1943,Z1943⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),(R Z4987 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1102 u30 30),Z5667,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2198 44),(R Z7666 u98 98),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3506⟩,⟨⟨Z488,(R Z5132 u84 84),Z488,Z488⟩,⟨Z1386,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1386,Z1386⟩,(R u121 Z2544 121),Z3776⟩,⟨⟨Z663,Z5299,Z663,Z663⟩,⟨Z1789,Z6934,Z1789,Z1789⟩,Z2735,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4840 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5498 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z7445 u28 28) u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325⟩,⟨⟨(R u7 Z338 7),(R Z5023 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5715 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z7739 u28 28),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3570⟩,⟨⟨Z547,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z547,Z547⟩,⟨Z1487,Z6733,Z1487,Z1487⟩,Z2586,Z3835⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z7058 u28 28),Z1825,Z1825⟩,(R u62 Z2790 62),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R (R Z5557 u107 107) u124 124),Z980,Z980⟩,⟨(R u48 Z2041 48),(R Z7512 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),(R Z5065 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1203,(R Z5756 u107 107),Z1203,Z1203⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7768 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3633⟩,⟨⟨Z586,(R (R Z5206 u90 90) u124 124),Z586,Z586⟩,⟨(R (R Z1604 u96 96) u127 127),Z6804,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2646,Z3879⟩,⟨⟨(R u71 Z749 71),(R Z5378 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7097 u28 28),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u128 (R u120 Z2912 120) 128),(R (R Z4512 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4678,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),(R Z5431 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1914,Z7216,Z1914,Z1914⟩,(R u121 Z2961 121)⟩,⟨⟨Z294,(R Z4944 u90 90),Z294,Z294⟩,⟨Z1074,(R (R Z5630 u96 96) u124 124),Z1074,Z1074⟩,⟨Z2136,(R Z7595 u28 28),Z2136,Z2136⟩,Z3445⟩,⟨⟨Z459,(R (R Z5102 u84 84) u96 96),Z459,Z459⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5803 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z7842,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3703⟩,⟨⟨Z638,(R Z5266 u124 124),Z638,Z638⟩,⟨Z1724,Z6867,Z1724,Z1724⟩,Z2682,Z4076⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4775 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z875,(R (R Z5463 u63 63) u127 127),Z875,Z875⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7297 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z326 71),(R Z5000 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R (R Z5678 u107 107) u124 124),Z1114,Z1114⟩,⟨(R u44 Z2246 44),(R (R Z7689 u28 28) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3525⟩,⟨⟨Z503,(R Z5138 u84 84),Z503,Z503⟩,⟨Z1393,(R (R Z5859 u63 63) u127 127),Z1393,Z1393⟩,(R u121 Z2551 121),Z3800⟩,⟨⟨(R Z678 u30 30),(R (R Z5309 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1797,(R Z6949 u28 28),Z1797,Z1797⟩,Z2744,(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4857 u124 124),Z141,Z141⟩,⟨Z956,(R (R (R Z5508 u63 63) u124 124) u127 127),Z956,Z956⟩,⟨(R u71 Z2007 71),(R Z7450 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨(R u7 Z342 7),(R Z5034 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5721 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2313,(R (R Z7743 u28 28) u98 98),Z2313,Z2313⟩,Z3591⟩,⟨⟨(R u44 Z553 44),(R Z5178 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6753,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3859⟩,⟨⟨(R u7 Z719 7),(R (R Z5361 u90 90) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z7068,Z1831,Z1831⟩,(R (R Z2850 u56 56) u63 63),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,(R (R Z5580 u63 63) u127 127),Z989,Z989⟩,⟨(R u120 Z2062 120),(R Z7524 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3388⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5762,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2356 62),(R Z7775 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3641⟩,⟨⟨(R Z595 u108 108),Z5216,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6813,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2655,Z3976⟩,⟨⟨Z770,(R (R (R Z5388 u90 90) u107 107) u124 124),Z770,Z770⟩,⟨Z1871,(R Z7145 u98 98),Z1871,Z1871⟩,(R u128 (R u120 Z2922 120) 128),Z4560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23386 ok23386)
