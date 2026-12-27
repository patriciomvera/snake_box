import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s16822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633995070778330677320) (lf 90117) (lf 90117)) (lf 120410416455883) (lf 1153054011597586608) (lf 112158239719452)) (node (node (lf 1812127763) (lf 1026943867054456916) (lf 1812127763) (lf 1812127763)) (lf 135254830145734) (lf 3162407) (lf 125351037141032)) (node (node (lf 97318390292621) (lf 96765278355504) (lf 97318390292621) (lf 97318390292621)) (lf 6913040483) (lf 3506553) (lf 963864884029325356)) (node (node (lf 15235342531) (lf 5906235424) (lf 15235342531) (lf 15235342531)) (lf 131957033582820) (lf 983047) (lf 15033172022))) (node (node (node (lf 4630814725) (lf 8412724213885960978504) (lf 4630814725) (lf 4630814725)) (lf 1062962225558880396) (lf 958565) (lf 1008926169741606940)) (node (node (lf 14966579355) (lf 983124) (lf 14966579355) (lf 14966579355)) (lf 122610245066907) (lf 3162439) (lf 123153356161064)) (node (node (lf 11745452199) (lf 96760244764680) (lf 11745452199) (lf 11745452199)) (lf 107598678076771388835266596) (lf 123151744991239) (lf 8855464070661142249516)) (node (node (lf 1026932878649893058) (lf 7305703377987562766374) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7315742821) (lf 94562295316508) (lf 981896874993221696))) (node (node (node (lf 614411) (lf 1008918473160163404) (lf 614411) (lf 614411)) (lf 62127843418185) (lf 1007677) (lf 131949449314332)) (node (node (lf 88858040197222780681601030) (lf 8855464099248444571744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6241820749) (lf 3391835) (lf 94562295398444)) (node (node (lf 131953275027628) (lf 891820483057057800) (lf 131953275027628) (lf 131953275027628)) (lf 131407277777063) (lf 1105974) (lf 126450682822710)) (node (node (lf 8486466157489704943750) (lf 1044931877553242160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 117653515976732) (lf 981902372551442496))) (node (node (node (lf 1695889) (lf 1026932873280389196) (lf 1695889) (lf 1695889)) (lf 12544308438262711230546) (lf 3514795) (lf 117653516058664)) (node (node (lf 10920940892388331929608) (lf 131956697071716) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1008928926440472734) (lf 3457387) (lf 11543248940)) (node (node (lf 1564735) (lf 792724797103849494) (lf 1564735) (lf 1564735)) (lf 66527500754985) (lf 1106004) (lf 119852807913526)) (node (node (lf 57729259970569) (lf 1071965570348023878) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913796782) (lf 8053587996) (lf 1035953265466703936)))) (node (node (node (node (lf 155659) (lf 1008916274136907848) (lf 155659) (lf 155659)) (lf 129207314800843) (lf 974947) (lf 123151745450012)) (node (node (lf 84023517546408279781031942) (lf 123153356161108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66526426882133) (lf 3391789) (lf 8053751848)) (node (node (lf 129754184654988) (lf 96760244649992) (lf 129754184654988) (lf 129754184654988)) (lf 15772459235) (lf 3375485) (lf 1080958476085788716)) (node (node (lf 55531042021443) (lf 1044957166320730144) (lf 55531042021443) (lf 55531042021443)) (lf 1925227) (lf 4295295004) (lf 15704342582))) (node (node (node (lf 319495) (lf 8486529204579442917448) (lf 319495) (lf 319495)) (lf 5436465223) (lf 8121147447) (lf 1026943867054456860)) (node (node (lf 53330676293661) (lf 1008923972329013334) (lf 53330676293661) (lf 53330676293661)) (lf 999920078253867162) (lf 3293511) (lf 1080989262411497512)) (node (node (lf 16040452263) (lf 127550328438792) (lf 16040452263) (lf 16040452263)) (lf 129757943210210) (lf 4295294983) (lf 8855491092258906521644)) (node (node (lf 1630279) (lf 8560081975002093977638) (lf 1630279) (lf 1630279)) (lf 7584194637) (lf 963864884028997660) (lf 1053954470104891456))) (node (node (node (lf 1663115) (lf 1080976068271833164) (lf 1663115) (lf 1663115)) (lf 101553310987325458780586000) (lf 14020074998952721350716) (lf 94563637493800)) (node (node (lf 126455045701766) (lf 126458870415456) (lf 126455045701766) (lf 126455045701766)) (lf 14832853197) (lf 3490145) (lf 1080958476085542956)) (node (node (lf 30239992635415) (lf 108857020432392) (lf 30239992635415) (lf 30239992635415)) (lf 8781695141208057757862) (lf 1105984) (lf 963880277192015926)) (node (node (lf 40136939708425) (lf 1044939574134636606) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929895) (lf 126450682740764) (lf 1053959967663112256))) (node (node (node (lf 1433735) (lf 128656551526476) (lf 1433735) (lf 1433735)) (lf 1761367) (lf 3162383) (lf 8053588008)) (node (node (lf 11611234467) (lf 1080990362460094566) (lf 11611234467) (lf 11611234467)) (lf 53332690018337) (lf 3408241) (lf 8633977040986658373676)) (node (node (lf 35738356162593) (lf 108857557303318) (lf 35738356162593) (lf 35738356162593)) (lf 62129454227497) (lf 14630469643) (lf 131948912214070)) (node (node (lf 57730333745161) (lf 1044957166320730200) (lf 57730333745161) (lf 57730333745161)) (lf 1974385) (lf 1008916274136809500) (lf 15301640256)))) (node (node (node (node (lf 548899) (lf 109959216529480) (lf 548899) (lf 548899)) (lf 8634058124478159274122) (lf 811091) (lf 131948912214044)) (node (node (lf 51129505521677) (lf 125352379449428) (lf 51129505521677) (lf 51129505521677)) (lf 53332287332425) (lf 3178801) (lf 117655797940264)) (node (node (lf 7449468971) (lf 84668301131784) (lf 7449468971) (lf 7449468971)) (lf 15504007363) (lf 3473789) (lf 8412679162496524402732)) (node (node (lf 55531042086981) (lf 1044926379994693668) (lf 55531042086981) (lf 55531042086981)) (lf 109412288167125515646877738) (lf 119852807553052) (lf 109956800512064))) (node (node (node (lf 9740061023700435124228) (lf 1035937873511891016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449731143) (lf 13872496543863466164312) (lf 15033171996)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 1810525) (lf 3457357) (lf 126451891093544)) (node (node (lf 62125695672361) (lf 91265370996744) (lf 62125695672361) (lf 62125695672361)) (lf 1892455) (lf 131950455947304) (lf 131952938975276)) (node (node (lf 98531217821735768159698950) (lf 91265371340838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315497005) (lf 1053936877918584860) (lf 119852807913536))) (node (node (node (lf 94567664820362) (lf 8855401037858544992332) (lf 94567664820362) (lf 94567664820362)) (lf 5704933443) (lf 17181802716) (lf 11543085096)) (node (node (lf 57727112241189) (lf 15033368672) (lf 57727112241189) (lf 57727112241189)) (lf 53332690034775) (lf 3457381) (lf 94563637657644)) (node (node (lf 12819194011) (lf 5906235400) (lf 12819194011) (lf 12819194011)) (lf 1908841) (lf 13422878792) (lf 112155823800374)) (node (node (lf 57730333745223) (lf 107758045757508) (lf 57730333745223) (lf 57730333745223)) (lf 13503516619794991923246) (lf 5637668892) (lf 1053962166686400576))) (node (node (node (lf 1695919) (lf 1026938369496236116) (lf 1695919) (lf 1695919)) (lf 52232641372183) (lf 3162391) (lf 1080973869248479272)) (node (node (lf 15772016811) (lf 131957099724906) (lf 15772016811) (lf 15772016811)) (lf 12986944728738600517664) (lf 3359091) (lf 7896125292435443646508)) (node (node (lf 1441187618913386528) (lf 891797394520850458) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 66528037642313) (lf 15301640203) (lf 1026938369496236086)) (node (lf 13490503876) (lf 13577312604388730732592) (lf 112155823800348) (lf 128650914381888)))) (node (node (node (node (lf 1335435) (lf 963880279473832008) (lf 1335435) (lf 1335435)) (lf 112713566560397) (lf 2023635) (lf 1035945568885194780)) (node (node (lf 4228128799) (lf 1080992560946430036) (lf 4228128799) (lf 4228128799)) (lf 1794139) (lf 3440961) (lf 1026943867054456872)) (node (node (lf 11879702699) (lf 108856349032456) (lf 11879702699) (lf 11879702699)) (lf 1876069) (lf 9060220939) (lf 8634085127377715462188)) (node (node (lf 125907571876035) (lf 108857020432420) (lf 125907571876035) (lf 125907571876035)) (lf 1071986469458493610) (lf 131948911853596) (lf 1035937872303685696))) (node (node (node (lf 1138699) (lf 131954818023496) (lf 1138699) (lf 1138699)) (lf 16040714439) (lf 1007723) (lf 1080990361923141660)) (node (node (lf 55528088969251) (lf 125358956118106) (lf 55528088969251) (lf 55528088969251)) (lf 6241869853) (lf 3424597) (lf 15704342568)) (node (node (lf 91882494649641645491159056) (lf 96762929217544) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 108203214782563847118798886) (lf 11543085063) (lf 5637668918)) (node (node (lf 127008023060679) (lf 855780692129726512) (lf 127008023060679) (lf 127008023060679)) (lf 15906726061) (lf 4295409692) (lf 128649974677568))) (node (node (node (lf 1187979) (lf 8634085144969901506636) (lf 1187979) (lf 1187979)) (lf 14430134467) (lf 3227907) (lf 131948911968296)) (node (node (lf 26940786647049) (lf 8855491123045232099428) (lf 26940786647049) (lf 26940786647049)) (lf 123710025162911) (lf 3457383) (lf 1035922479140831276)) (node (node (lf 1392794) (lf 127550328864776) (lf 1392794) (lf 1392794)) (lf 57731273498665) (lf 117656804573268) (lf 1026932871938015286)) (node (node (lf 57729796874309) (lf 108857557385286) (lf 57729796874309) (lf 57729796874309)) (lf 132507192058063) (lf 125351036977180) (lf 1053965465221333056))) (node (node (node (lf 5436088337) (lf 117655797940308) (lf 5436088337) (lf 5436088337)) (lf 1108007568553951430) (lf 3391773) (lf 112158239719464)) (node (node (lf 26941055131685) (lf 792724802137096230) (lf 26941055131685) (lf 26941055131685)) (lf 15101313244) (lf 3408249) (lf 8633995055385167888428)) (node (node (lf 14161584323) (lf 91265370996768) (lf 14161584323) (lf 14161584323)) (lf 132506789404901) (lf 15704342535) (lf 1026943867054456886)) (node (lf 1663051) (lf 1153054011731837160) (lf 1026932871938015260) (lf 983104))))) (node (node (node (node (node (lf 155653) (lf 918844283200045128) (lf 155653) (lf 155653)) (lf 120410282221763) (lf 958563) (lf 13690830876)) (node (node (lf 10256632915856606773254) (lf 1035951066443415636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1108007568553951430) (lf 3309863) (lf 126450682986536)) (node (node (lf 129754184655018) (lf 1071953476190060592) (lf 129754184655018) (lf 129754184655018)) (lf 7181475939) (lf 3539321) (lf 1008900880974118956)) (node (node (lf 15235375299) (lf 127550328799264) (lf 15235375299) (lf 15235375299)) (lf 128108541542600) (lf 1106040) (lf 1080989262411497526))) (node (node (node (lf 1105927) (lf 8634085142770878251080) (lf 1105927) (lf 1105927)) (lf 1062970472097464460) (lf 958549) (lf 1026940568519524380)) (node (node (lf 14966841503) (lf 8412724221582542372950) (lf 14966841503) (lf 14966841503)) (lf 122610245001371) (lf 3211591) (lf 15033172008)) (node (node (lf 12819226795) (lf 108856349065224) (lf 12819226795) (lf 12819226795)) (lf 128108474425541) (lf 123151744991243) (lf 1026915281094344748)) (node (node (lf 125357748953282) (lf 792724799251415078) (lf 125357748953282) (lf 125357748953282)) (lf 7315742797) (lf 900814488306286620) (lf 1008918473160097856))) (node (node (node (lf 1155211) (lf 1026932871938080844) (lf 1155211) (lf 1155211)) (lf 62128917192781) (lf 893021) (lf 16107044892)) (node (node (lf 88859811084653856798556166) (lf 1026943868396666976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6241820701) (lf 3473755) (lf 918828887084285996)) (node (node (lf 131953275027600) (lf 107757508788232) (lf 131953275027600) (lf 131953275027600)) (lf 135805324288167) (lf 442379) (lf 524342)) (node (node (lf 1646665) (lf 1071953475720118320) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 119852807667740) (lf 1008923970718318656))) (node (node (node (lf 1302667) (lf 125358016593996) (lf 1302667) (lf 1302667)) (lf 12544308436063486623812) (lf 3178761) (lf 123151745286184)) (node (node (lf 1400875) (lf 15301804132) (lf 1400875) (lf 1400875)) (lf 1004422578034032798) (lf 3285391) (lf 7527172396562072010796)) (node (node (lf 35738356211759) (lf 891809487940616214) (lf 35738356211759) (lf 35738356211759)) (lf 57731273269289) (lf 688139) (lf 123151745450038)) (node (node (lf 57730333810761) (lf 127550328864848) (lf 57730333810761) (lf 57730333810761)) (lf 1080995317913600174) (lf 524316) (lf 1053967664244621376)))) (node (node (node (node (lf 548875) (lf 1026930672914825288) (lf 548875) (lf 548875)) (lf 129207314768067) (lf 974931) (lf 125351037141020)) (node (node (lf 1269787) (lf 15033172052) (lf 1269787) (lf 1269787)) (lf 53332287348809) (lf 3440941) (lf 688168)) (node (node (lf 3288719399) (lf 108856348950536) (lf 3288719399) (lf 3288719399)) (lf 15369789635) (lf 3391869) (lf 94566053740588)) (node (node (lf 46734412161093) (lf 792724797103849508) (lf 46734412161093) (lf 46734412161093)) (lf 109412288176133265261609034) (lf 112155286634524) (lf 16107044918))) (node (node (node (lf 581639) (lf 8855464086054305038408) (lf 581639) (lf 581639)) (lf 7449747535) (lf 7986798647) (lf 1035951066443415580)) (node (node (lf 10625612834976808796176) (lf 123159664394326) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 999920078253801626) (lf 3457353) (lf 125352379449384)) (node (node (lf 16040583343) (lf 792724797103849480) (lf 16040583343) (lf 16040583343)) (lf 127558718603460) (lf 117656804573224) (lf 1053936878858616876)) (node (node (lf 56630687899719) (lf 891803991053746214) (lf 56630687899719) (lf 56630687899719)) (lf 7584194605) (lf 1008900880973791260) (lf 1080976068271767616))) (node (node (node (lf 1155085) (lf 112158239785036) (lf 1155085) (lf 1155085)) (lf 1728595) (lf 2105581) (lf 1008900880973791272)) (node (node (lf 126455515504774) (lf 8855491120846208843872) (lf 126455515504774) (lf 126455515504774)) (lf 15101305037) (lf 3514795) (lf 11543167020)) (node (node (lf 34638307581975) (lf 108857557303304) (lf 34638307581975) (lf 34638307581975)) (lf 9076843046387410583718) (lf 524299) (lf 1008916274136809526)) (node (node (lf 48933703852103) (lf 1071961172301512766) (lf 48933703852103) (lf 48933703852103)) (lf 62129856929871) (lf 442396) (lf 1080981565829988416))) (node (node (node (lf 1695879) (lf 1080976068808933452) (lf 1695879) (lf 1695879)) (lf 52232775721031) (lf 3244303) (lf 524328)) (node (node (lf 129204227498147) (lf 131956831289446) (lf 129204227498147) (lf 129204227498147)) (lf 53332689952801) (lf 3441009) (lf 900814491527741484)) (node (node (lf 35738221944865) (lf 5906235414) (lf 35738221944865) (lf 35738221944865)) (lf 66527500738633) (lf 15033491552) (lf 8053751862)) (node (lf 99135754527527676485861384) (lf 13577312605488510992432) (lf 1026930672914726940) (lf 1053968763756265536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422461000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1679437) (lf 679987) (lf 688156)) (node (node (lf 10478164998020239958042) (lf 15301640276) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 66526963769429) (lf 3359031) (lf 14362001448)) (node (node (lf 4228243495) (lf 2416181256) (lf 4228243495) (lf 4228243495)) (lf 15504007331) (lf 3506557) (lf 8855401020266358947884)) (node (node (lf 55530505150469) (lf 891809487940616228) (lf 55530505150469) (lf 55530505150469)) (lf 131407546245291) (lf 123151745089564) (lf 963880277192015936))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 13893198023) (lf 1693419988264583272) (lf 1053967664244621340)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 6510321755) (lf 3490125) (lf 15435874344)) (node (node (lf 62126769446957) (lf 1044926379994693640) (lf 62126769446957) (lf 62126769446957)) (lf 61029942616135) (lf 9060679720) (lf 11543707692)) (node (node (lf 118210990497987) (lf 1044926379995103270) (lf 118210990497987) (lf 118210990497987)) (lf 16175177963) (lf 1080958476085461020) (lf 123151745450048))) (node (node (node (lf 112159850864778) (lf 963882478497087564) (lf 112159850864778) (lf 112159850864778)) (lf 5704933395) (lf 17248952545) (lf 4295409704)) (node (node (lf 26940786663433) (lf 8855473108646722584676) (lf 26940786663433) (lf 26940786663433)) (lf 123710025195735) (lf 3506533) (lf 963864884029161516)) (node (node (lf 1556650) (lf 122052099571720) (lf 1556650) (lf 1556650)) (lf 62129454243941) (lf 13422362635) (lf 963882476215304246)) (node (node (lf 48933166964745) (lf 1044942872669454404) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090855) (lf 117653516058652) (lf 14630469696))) (node (node (node (lf 7600842271574581133446) (lf 1035945568885194836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 103367511405016791359471638) (lf 3227927) (lf 109959216431144)) (node (node (lf 15771984035) (lf 15704457322) (lf 15771984035) (lf 15771984035)) (lf 12986944728738332016672) (lf 3391859) (lf 8265060173910305767468)) (node (node (lf 5033746499) (lf 91262015537184) (lf 5033746499) (lf 5033746499)) (lf 66528037642281) (lf 15301959780) (lf 1080981565829988406)) (node (lf 127556839325892) (lf 132507192107241) (lf 963882476215304220) (lf 15704342592)))) (node (node (node (node (lf 1597603) (lf 117661166649416) (lf 1597603) (lf 1597603)) (lf 121509793849485) (lf 1859795) (lf 1053959967663112220)) (node (node (lf 4228112411) (lf 15704342612) (lf 4228112411) (lf 4228112411)) (lf 104576584825608357357961290) (lf 3506497) (lf 1035951066443415592)) (node (node (lf 11879702695) (lf 5368971272) (lf 11879702695) (lf 11879702695)) (lf 59930430971973) (lf 3624108039) (lf 1008900882584829996)) (node (node (lf 125907840311491) (lf 108857557303332) (lf 125907840311491) (lf 125907840311491)) (lf 1062978719843958954) (lf 8053391388) (lf 109959216431168))) (node (node (node (lf 106507) (lf 13422755912) (lf 106507) (lf 106507)) (lf 16040845519) (lf 1007707) (lf 15435874332)) (node (node (lf 55528357437477) (lf 128657491050586) (lf 55528357437477) (lf 55528357437477)) (lf 6510321749) (lf 3490133) (lf 131949449314344)) (node (node (lf 132503030849709) (lf 1044931877552914440) (lf 132503030849709) (lf 132503030849709)) (lf 108203214755541699262988326) (lf 11543085067) (lf 117653516058678)) (node (node (lf 7896134315035445444742) (lf 891809488611885104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177957) (lf 109955995058204) (lf 131948912214080))) (node (node (node (lf 1187975) (lf 8855446073854818779212) (lf 1187975) (lf 1187975)) (lf 14698569923) (lf 3260675) (lf 442408)) (node (node (lf 57727649128485) (lf 1053967665184194660) (lf 57727649128485) (lf 57727649128485)) (lf 122610245099727) (lf 3359083) (lf 1053936877918748716)) (node (node (lf 4362575917) (lf 130849266401288) (lf 4362575917) (lf 4362575917)) (lf 66528037642343) (lf 117657073008724) (lf 1080976068271767606)) (node (node (lf 44535120437257) (lf 1044943972181082182) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031) (lf 126450682822684) (lf 1080987063388209216))) (node (node (node (lf 5436219409) (lf 14362001492) (lf 5436219409) (lf 5436219409)) (lf 122060220809414) (lf 3490077) (lf 13690830888)) (node (node (lf 90673421238059478307651620) (lf 882798993707925546) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 17181712606) (lf 3424633) (lf 8855355984270085161004)) (node (node (lf 15235326147) (lf 96762929217568) (lf 15235326147) (lf 15235326147)) (lf 128108608659657) (lf 15704342539) (lf 1035951066443415606)) (node (lf 58829979623499) (lf 1085498367919587504) (lf 1035940071326973980) (lf 918844280784126024))))) (node (node (node (node (node (lf 286725) (lf 112163608428616) (lf 286725) (lf 286725)) (lf 129206375243971) (lf 958547) (lf 117653516222492)) (node (node (lf 10256777031044682629126) (lf 1053965465221333076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 53332287348821) (lf 3457321) (lf 128649974677544)) (node (node (lf 1062946280693907596) (lf 107760394633284) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 7181492323) (lf 3187075) (lf 1026915279752036396)) (node (node (lf 1613893) (lf 127550328864800) (lf 1613893) (lf 1613893)) (lf 131957033582792) (lf 983051) (lf 15301640246))) (node (node (node (lf 73735) (lf 1008916275747618888) (lf 73735) (lf 73735)) (lf 8707854107422429315212) (lf 8121147495) (lf 1053962166686400540)) (node (node (lf 35736342749213) (lf 8486511197877514797142) (lf 35736342749213) (lf 35736342749213)) (lf 120410684874907) (lf 3227975) (lf 1035953265466703912)) (node (node (lf 16040452267) (lf 5369004040) (lf 16040452267) (lf 16040452267)) (lf 130307766132933) (lf 229383) (lf 125355869110316)) (node (node (lf 125358017388738) (lf 792724799788285990) (lf 125358017388738) (lf 125358017388738)) (lf 7315742765) (lf 918828887084204060) (lf 1026932871938015296))) (node (node (node (lf 1269899) (lf 1035940071327039564) (lf 1269899) (lf 1269899)) (lf 62128917192777) (lf 892989) (lf 983068)) (node (node (lf 95668720124038) (lf 125359358771296) (lf 95668720124038) (lf 95668720124038)) (lf 6241755165) (lf 3318163) (lf 94563637575724)) (node (node (lf 131953275011216) (lf 107758045659144) (lf 131953275011216) (lf 131953275011216)) (lf 9076870068535266394310) (lf 9328820288) (lf 918844280247222326)) (node (node (lf 44535120453701) (lf 891817185730150462) (lf 44535120453701) (lf 44535120453701)) (lf 15906480301) (lf 123151745204252) (lf 1026938369496236096))) (node (node (node (lf 1695883) (lf 8855491109851092566092) (lf 1695883) (lf 1695883)) (lf 12544308438262509879364) (lf 3227913) (lf 126450682822696)) (node (node (lf 10994466657705893576714) (lf 1053968764695822438) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1843297) (lf 3309935) (lf 900814489111822380)) (node (node (lf 35738356211743) (lf 96762929217558) (lf 35738356211743) (lf 35738356211743)) (lf 66528037642341) (lf 1008923973335646294) (lf 125351037141046)) (node (node (lf 48933703852041) (lf 130849266401360) (lf 48933703852041) (lf 48933703852041)) (lf 1080995317645164718) (lf 109956800512028) (lf 1080989262411497536)))) (node (node (node (node (lf 286739) (lf 1053952271081701448) (lf 286739) (lf 286739)) (lf 8043708269824413548682) (lf 1007715) (lf 126450682986524)) (node (node (lf 14698143899) (lf 1053967664244621396) (lf 14698143899) (lf 14698143899)) (lf 66526963769431) (lf 3457325) (lf 1008923970718318632)) (node (node (lf 4228259887) (lf 5905760264) (lf 4228259887) (lf 4228259887)) (lf 15369789603) (lf 3416479) (lf 11543412780)) (node (node (lf 55530505183301) (lf 891803990382395428) (lf 55530505183301) (lf 55530505183301)) (lf 109412288176133265261609002) (lf 5637472284) (lf 983094))) (node (node (node (lf 1368199) (lf 1026930674257133640) (lf 1368199) (lf 1368199)) (lf 5302214727) (lf 16577781975) (lf 1053965465221333020)) (node (node (lf 10625756950164884652048) (lf 8855464093750886432854) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 990912328639266970) (lf 3195211) (lf 15301640232)) (node (node (lf 1450033) (lf 891803990382395400) (lf 1450033) (lf 1450033)) (lf 129757741859012) (lf 123154362794024) (lf 128654404042796)) (node (node (lf 98530627489893313900199942) (lf 891803991590617126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693645) (lf 1026915279751708700) (lf 13690830912))) (node (node (node (lf 42334217805837) (lf 13690896460) (lf 42334217805837) (lf 42334217805837)) (lf 5839167571) (lf 2105565) (lf 1053936877918584872)) (node (node (lf 26940786663461) (lf 1053965466160939104) (lf 26940786663461) (lf 26940786663461)) (lf 123160135155916) (lf 3391845) (lf 900814488306450476)) (node (node (lf 11437512784544503578662) (lf 1044943972181000200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9076870068535266164902) (lf 963880280480464968) (lf 109959216431158)) (node (node (lf 57729796874311) (lf 891820483728162884) (lf 57729796874311) (lf 57729796874311)) (lf 62129856929839) (lf 109955995140124) (lf 14362001472))) (node (node (node (lf 1433759) (lf 13691191372) (lf 1433759) (lf 1433759)) (lf 52232775720983) (lf 3293455) (lf 1026930672914726952)) (node (node (lf 15772000427) (lf 15436021862) (lf 15772000427) (lf 15772000427)) (lf 53332287299617) (lf 3457393) (lf 109962706092076)) (node (node (lf 1441187619047702576) (lf 127550328864790) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66527500738601) (lf 125353654681700) (lf 688182)) (node (lf 128106595147973) (lf 13577312605488510795824) (lf 109959216431132) (lf 1080990361923141696)))) (node (node (node (node (lf 1335431) (lf 8265105225299742343240) (lf 1335431) (lf 1335431)) (lf 100344827939107644646129676) (lf 111830139851395718072385586) (lf 1008923970718318620)) (node (node (lf 10478164998020239958028) (lf 1080990361923141716) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 66526426865737) (lf 3350935) (lf 1008926169741606952)) (node (node (lf 7449468967) (lf 91262015504392) (lf 7449468967) (lf 7449468967)) (lf 15772442819) (lf 3539325) (lf 117659287601196)) (node (node (lf 55531042021381) (lf 96762929217572) (lf 55531042021381) (lf 55531042021381)) (lf 1071986469458690250) (lf 126450682626076) (lf 1008916274136809536))) (node (node (node (lf 79791760605864921497911300) (lf 128656283091016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 14966972619) (lf 1693419988264583256) (lf 1080989262411497500)) (node (node (lf 15235113123) (lf 1080981566367072342) (lf 15235113123) (lf 15235113123)) (lf 6241869909) (lf 3342673) (lf 1080992560946429992)) (node (node (lf 35737416572945) (lf 891809487940616200) (lf 35737416572945) (lf 35737416572945)) (lf 57731273252903) (lf 1105960) (lf 109955995140150)) (node (node (lf 127007083520195) (lf 1071947978161979430) (lf 127007083520195) (lf 127007083520195)) (lf 15906726117) (lf 94566053412892) (lf 125351037141056))) (node (node (node (lf 112161729912970) (lf 8855419052257054507084) (lf 112161729912970) (lf 112161729912970)) (lf 6107619411) (lf 17248944352) (lf 117653515976744)) (node (node (lf 57727649128487) (lf 1035953266674679908) (lf 57727649128487) (lf 57727649128487)) (lf 123710025195727) (lf 3539301) (lf 1008900880973955116)) (node (node (lf 1556634) (lf 127550328799240) (lf 1556634) (lf 1556634)) (lf 66527500755045) (lf 13422911560) (lf 981896874993221686)) (node (node (lf 57729259986953) (lf 1044942872669519940) (lf 57729259986953) (lf 57729259986953)) (lf 132507192090831) (lf 119852807749660) (lf 1026943867054456896))) (node (node (node (lf 2214731785) (lf 1053959967663112276) (lf 2214731785) (lf 2214731785)) (lf 122609976631495) (lf 3277079) (lf 13422362664)) (node (node (lf 8633859947400709554314) (lf 16107110512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12986944727638820388896) (lf 3252619) (lf 8412634126500250615852)) (node (node (lf 13356277955) (lf 96760244764704) (lf 13356277955) (lf 13356277955)) (lf 62129453998121) (lf 15435874315) (lf 14362001462)) (node (lf 15570903238) (lf 141303419363561) (lf 981896874993221660) (lf 131949449314368)))) (node (node (node (node (lf 106663500660870) (lf 8634058121173113978952) (lf 106663500660870) (lf 106663500660870)) (lf 1062970472097464516) (lf 16510632146) (lf 1080981565829988380)) (node (node (lf 4228112407) (lf 131949449314388) (lf 4228112407) (lf 4228112407)) (lf 104576584816600607743361050) (lf 3522881) (lf 1053965465221333032)) (node (node (lf 12819243183) (lf 5905842184) (lf 12819243183) (lf 12819243183)) (lf 107598678076773038304280644) (lf 112155286536203) (lf 123156845821996)) (node (node (lf 125907840344261) (lf 1044943972181000228) (lf 125907840344261) (lf 125907840344261)) (lf 1941613) (lf 327708) (lf 13422362688))) (node (node (node (lf 221195) (lf 963882476215369804) (lf 221195) (lf 221195)) (lf 53331750412361) (lf 1007725) (lf 128650914381852)) (node (node (lf 55528088969221) (lf 14630715482) (lf 55528088969221) (lf 55528088969221)) (lf 6510321741) (lf 3359063) (lf 16107044904)) (node (node (lf 132503030833297) (lf 104459510726664) (lf 132503030833297) (lf 132503030833297)) (lf 131407277777123) (lf 126452897726518) (lf 123151745286198)) (node (node (lf 8486430125394151096454) (lf 891809489148756016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177933) (lf 112155286749212) (lf 8053751872))) (node (node (node (lf 1302673) (lf 8634103159368411021388) (lf 1302673) (lf 1302673)) (lf 51133264076869) (lf 3318163) (lf 112155286831144)) (node (node (lf 57727112224777) (lf 128658162139236) (lf 57727112224777) (lf 57727112224777)) (lf 122610245099679) (lf 3391851) (lf 1080958476085624876)) (node (node (lf 4362575901) (lf 1071978764487606280) (lf 4362575901) (lf 4362575901)) (lf 62129454243881) (lf 123154631229524) (lf 13690830902)) (node (node (lf 57730333745221) (lf 999907975236354118) (lf 57730333745221) (lf 57730333745221)) (lf 131407411994799) (lf 128649974513692) (lf 123153356161088))) (node (node (node (lf 11879456909) (lf 1008926169741606996) (lf 11879456909) (lf 11879456909)) (lf 135254830145746) (lf 3178785) (lf 117653516222504)) (node (node (lf 90673421238059478307651596) (lf 891809491497566256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 17181712604) (lf 3449251) (lf 918828890037256236)) (node (node (lf 13624729795) (lf 108857020432416) (lf 13624729795) (lf 13624729795)) (lf 132506789404873) (lf 16107233392) (lf 1080987063388209206)) (node (lf 99739700883462732043010058) (lf 1153054011731837104) (lf 1053954470104891420) (lf 7896125307828606435400))))) (node (node (node (node (node (lf 548869) (lf 963880277192114248) (lf 548869) (lf 548869)) (lf 129207314784459) (lf 1007735) (lf 119852807913500)) (node (node (lf 10256777044239291965446) (lf 1080987063388209236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 48934106603593) (lf 3244331) (lf 131948912214056)) (node (node (lf 129753983303820) (lf 1044943973456347206) (lf 129753983303820) (lf 129753983303820)) (lf 15504023779) (lf 3219847) (lf 1053936877918912556)) (node (node (lf 55530505150531) (lf 130849266401312) (lf 55530505150531) (lf 55530505150531)) (lf 131957033566408) (lf 94560953106460) (lf 15435874358))) (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (lf 1062970472097415308) (lf 8121147479) (lf 14630469660)) (node (node (lf 35736342732817) (lf 8855446079352376918102) (lf 35736342732817) (lf 35736342732817)) (lf 999920078253867210) (lf 3260743) (lf 1053967664244621352)) (node (node (lf 12819226791) (lf 5905874952) (lf 12819226791) (lf 12819226791)) (lf 1062977070778040516) (lf 1105948) (lf 126455380754476)) (node (node (lf 125358017413317) (lf 8191147093527231856678) (lf 125358017413317) (lf 125358017413317)) (lf 7584194661) (lf 94563637493788) (lf 1035940071326974016))) (node (node (node (lf 1400971) (lf 1053954470104957004) (lf 1400971) (lf 1400971)) (lf 53331750363153) (lf 761917) (lf 94562295316520)) (node (node (lf 1035923583015338118) (lf 8855473106447699329120) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15101305051) (lf 3440993) (lf 1008900880973873196)) (node (node (lf 3691405331) (lf 1044942872669356040) (lf 3691405331) (lf 3691405331)) (lf 9076870068535266394278) (lf 128652189450304) (lf 109956800512054)) (node (node (lf 48933166964805) (lf 104459510874174) (lf 48933166964805) (lf 48933166964805)) (lf 1957999) (lf 125351036895260) (lf 1035945568885194816))) (node (node (node (lf 1302663) (lf 1053954471044661324) (lf 1302663) (lf 1302663)) (lf 12544308438262711230532) (lf 3293449) (lf 128649974513704)) (node (node (lf 11745468587) (lf 128658296356966) (lf 11745468587) (lf 11745468587)) (lf 53332690018385) (lf 3342703) (lf 8265042159511796252716)) (node (node (lf 12819218590) (lf 108857020432406) (lf 12819218590) (lf 12819218590)) (lf 62129454227529) (lf 1008923973604081750) (lf 126450682986550)) (node (node (lf 57729796874249) (lf 1044957166320730192) (lf 57729796874249) (lf 57729796874249)) (lf 1076488969238724782) (lf 963880277192015900) (lf 125352379449408)))) (node (node (node (node (lf 548883) (lf 1080973869248577608) (lf 548883) (lf 548883)) (lf 8634004080183119200394) (lf 1007699) (lf 128649974677532)) (node (node (lf 119857371897994) (lf 1080989262411497556) (lf 119857371897994) (lf 119857371897994)) (lf 66526426882121) (lf 3522861) (lf 1080981565829988392)) (node (node (lf 3154468903) (lf 122052099096584) (lf 3154468903) (lf 3154468903)) (lf 15772475619) (lf 3441021) (lf 8265105209906579554348)) (node (node (lf 55531042054213) (lf 91265370996772) (lf 55531042054213) (lf 55531042054213)) (lf 109412288176133265261412394) (lf 117653515862044) (lf 918844280247222336))) (node (node (node (lf 1630343) (lf 125357748158536) (lf 1630343) (lf 1630343)) (lf 7449731147) (lf 16577773782) (lf 1080987063388209180)) (node (node (lf 2617548835) (lf 1026938370838528086) (lf 2617548835) (lf 2617548835)) (lf 999919527894007962) (lf 3391821) (lf 1080990361923141672)) (node (node (lf 35737416605737) (lf 91264834125832) (lf 35737416605737) (lf 35737416605737)) (lf 129757943210180) (lf 126452897726504) (lf 1080958476622889004)) (node (node (lf 98531217785703672605851654) (lf 8560181054193896308774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693613) (lf 1035922479140667420) (lf 117653516222528))) (node (node (node (lf 112711552868493) (lf 8412679180088710447180) (lf 112711552868493) (lf 112711552868493)) (lf 6107603027) (lf 1941725) (lf 94566053412904)) (node (node (lf 22542605918217) (lf 128657893703776) (lf 22542605918217) (lf 22542605918217)) (lf 1826911) (lf 3424613) (lf 918828887084367916)) (node (node (lf 11437512780695877238806) (lf 111056580591624) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9076870067985174806694) (lf 1008916276754251848) (lf 13422362678)) (node (node (lf 44535120453641) (lf 891820484265033796) (lf 44535120453641) (lf 44535120453641)) (lf 13503521126143666798638) (lf 112155286831132) (lf 1026940568519524416))) (node (node (node (lf 1695903) (lf 1008923970718318676) (lf 1695903) (lf 1695903)) (lf 48934106488855) (lf 3326223) (lf 1035937872303685672)) (node (node (lf 11745452195) (lf 1080992561483350122) (lf 11745452195) (lf 11745452195)) (lf 12986944728738600517712) (lf 3482023) (lf 918828887621337132)) (node (node (lf 1441187619047702560) (lf 130849266401302) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 57731139051561) (lf 15301640199) (lf 1008923970718318646)) (node (lf 127556839325892) (lf 13577312605488242360368) (lf 13422362652) (lf 15435874368)))) (node (node (node (node (lf 1597575) (lf 8634040106774604464200) (lf 1597575) (lf 1597575)) (lf 100344827939109294114897932) (lf 2023651) (lf 1026938369496236060)) (node (node (lf 2214846487) (lf 15435874388) (lf 2214846487) (lf 2214846487)) (lf 66526963769417) (lf 3408193) (lf 14630469672)) (node (node (lf 7449600047) (lf 96760244731912) (lf 7449600047) (lf 7449600047)) (lf 15772442787) (lf 3383707) (lf 119858310889516)) (node (node (lf 112713432342723) (lf 1044931877552914468) (lf 112713432342723) (lf 112713432342723)) (lf 1071986469458690218) (lf 128649974317084) (lf 1026930672914726976))) (node (node (node (lf 9740205152082650513412) (lf 1080973869785677896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16040714443) (lf 1693419988130267224) (lf 15301640220)) (node (node (lf 124256223805603) (lf 14362280022) (lf 124256223805603) (lf 124256223805603)) (lf 6241869901) (lf 3391829) (lf 128650914381864)) (node (node (lf 62126769446953) (lf 96762392346632) (lf 62126769446953) (lf 62126769446953)) (lf 61029808136231) (lf 327691) (lf 112155286831158)) (node (node (lf 127007486189767) (lf 891806190613872682) (lf 127007486189767) (lf 127007486189767)) (lf 15906726093) (lf 11543085084) (lf 126450682986560))) (node (node (node (lf 81605370723245044590002182) (lf 8412724216084984234060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14698602707) (lf 3187075) (lf 125351036895272)) (node (node (lf 57727112241161) (lf 126459138850916) (lf 57727112241161) (lf 57727112241161)) (lf 123710025162959) (lf 3359079) (lf 1026915279751872556)) (node (node (lf 12752076954) (lf 122052099637256) (lf 12752076954) (lf 12752076954)) (lf 57731273498697) (lf 13690830859) (lf 1008918473160097846)) (node (node (lf 48933703852101) (lf 909835982286176326) (lf 48933703852101) (lf 48933703852101)) (lf 132507192090799) (lf 123151745286172) (lf 1035951066443415616))) (node (node (node (lf 3288604689) (lf 1080981565829988436) (lf 3288604689) (lf 3288604689)) (lf 135804653068487) (lf 3293463) (lf 112155823800360)) (node (node (lf 1417261) (lf 76974069055500) (lf 1417261) (lf 1417261)) (lf 140752589668572) (lf 3375481) (lf 8486421102795223040044)) (node (node (lf 13624713411) (lf 792724797103849504) (lf 13624713411) (lf 13624713411)) (lf 66527500509225) (lf 128652189565034) (lf 14630469686)) (node (lf 15570903236) (lf 141303419314353) (lf 1008918473160097820) (lf 16107044928)))) (node (node (node (node (lf 2483101701) (lf 119860189937736) (lf 2483101701) (lf 2483101701)) (lf 990904631520952460) (lf 991349) (lf 14362001436)) (node (node (lf 12819095707) (lf 16107044948) (lf 12819095707) (lf 12819095707)) (lf 122610379350171) (lf 3547567) (lf 1080987063388209192)) (node (node (lf 16040468655) (lf 91262015537160) (lf 16040468655) (lf 16040468655)) (lf 107598678076773038304280612) (lf 5637373959) (lf 8634103141776224976940)) (node (node (lf 112163609419970) (lf 5906235428) (lf 112163609419970) (lf 112163609419970)) (lf 7584194667) (lf 94561624227868) (lf 112155823800384))) (node (node (node (lf 352267) (lf 981896874993287244) (lf 352267) (lf 352267)) (lf 53331750395977) (lf 1007709) (lf 15704342556)) (node (node (lf 56628540153895) (lf 8634103170363527299168) (lf 56628540153895) (lf 56628540153895)) (lf 6510321693) (lf 3359067) (lf 983080)) (node (node (lf 97318457409680) (lf 999903577189629960) (lf 97318457409680) (lf 97318457409680)) (lf 135805726957799) (lf 442375) (lf 125351036977206)) (node (node (lf 8486466157489772093574) (lf 96762929479728) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177901) (lf 5637586972) (lf 688192))) (node (node (node (lf 1433745) (lf 8855464088253328293964) (lf 1433745) (lf 1433745)) (lf 102762974726248130400632900) (lf 3482023) (lf 5637668904)) (node (node (lf 57727649128457) (lf 1080989262948466788) (lf 57727649128457) (lf 57727649128457)) (lf 1008928926708908190) (lf 3441003) (lf 94566053576748)) (node (node (lf 4094009373) (lf 96760244764694) (lf 4094009373) (lf 4094009373)) (lf 66527500755017) (lf 9060679764) (lf 117653516222518)) (node (node (lf 48933166948361) (lf 1044943972181147718) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796814) (lf 131948912050204) (lf 15033172032))) (node (node (node (lf 11812348044) (lf 14630469716) (lf 11812348044) (lf 11812348044)) (lf 135254360342726) (lf 3244321) (lf 123151745450024)) (node (node (lf 90673421238059478307602444) (lf 909823890007081008) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1859683) (lf 3473785) (lf 112161729380396)) (node (node (lf 14161600707) (lf 108857557303328) (lf 14161600707) (lf 14161600707)) (lf 132506789388489) (lf 16107044875) (lf 123153356161078)) (node (lf 99740291233317385788735498) (lf 1153054011731804336) (lf 1080976068271767580) (lf 8265060189303468556360))))))
set_option maxRecDepth 524288 in
private def p16822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c253bc4f109a20c7253ac4bb0a0227c2251c049008a128a539c46104c112e625c845a94e3107c21884f914df1334257840d063d27ae09080b3018d07fe23481fe92a705d44f541b1845e05cc19b81b084730ba41768952837f08e40df4a6d93f210ca0c0c25904ee060420e4a6b86060c82534c41f13e2056c2604a6782b604cc4fe44df89be0e32532c3eb14c7117c27f4033806606b2530c02f0501015e0138056837b08cc0de4a5f82c2051607181528283051402f814094bb0c0418f4a5b849a0a141304a5984ae0aa2091c12302cd295e1d98450837b05f40de4a5587761002529c4f108be0fc2528c4bb0a1d0bc615982f0949f081c50b4a2d874228b2526c465099a0c74208825e94970b040c8821494930614506403f8886111c01d803f1469291e1bf8326948b114c17e4a4389e213841c84a4186120e5251fc2c9040e0a9a23dc47b0a1d28f6186801c897312e41304a3b861a0c2c00e4a3988320a9a108c13b0421286e15a8a1a944328840b74a3788fe27c251ac13301f928ce0768396946313042184a2f81da054a516c041007e287226fc47f09bd28ae23f8434943b0c0c1c84a1b849e0a72235c2c9055900d60d7846b00690bee1878394806711ac01942db85b6095c1534225878a0892150c2a1011d0be617d844d05f1285e12b82c705a60a9a285c3b50a1527be05182e08a0f0c5c283417f830205fc20e43358596087201bc1d5066a00dc50d80c293d707b40de45b3876e0e6a28bc309064d047e08f813e8a2b0c3c1cd451387aa01ca288c2c10891143611d846c8a170c241cd450587660e6a009c475002513160ba819e815b120c056446d82560f921e7c46d098a0f3a27ec23902ea06f227ac449093a05ba279c17b02f21072277c12b02cd115e015845684fb025c50b427b84f609f2006c10d00190226089808883a30d440e844e7812e13ca09cc0970271138e0f284e2806b009401a4031804a00c201bc025006d00ce0128032871f10e41c7439188720e421c6c43907190e2e21c838a853710ec14d432188420c82060c029018106be01581ae835b00ac0d641b1805606c2061c029018502160138084810f009c04341fd808207f2131c42304c5099e211826684cb108c1324261884609820ffc04103fd10ce20f8432853b10ec14e4437883e10da12fc42304bd13964f785b2899f056c4f5431d88420c7218fc421063d132e27e84ce895f1434285449f8a1a12ba244c50d091111e6286847888b313d422c44838a0a120a24ec49f0939123e24f848e8993132c26444bb899612ea259c4cb096511ee265847a89c313bc27044d989de1362258c4ef096112ae27784aa89a313bc26844158a2e105226dc51709b5135e28b84d6892b125427344b5892a12d2262c4c509c9112628a84488a1f144c224450b8a161122284c509089113c6288844888b7143c224441589e21052009c45b0025116622c8012815701d401280aa941f011c507420d8092083202ac04300a9031601680c4841f012410740c9805a0322063c02d018d032e01680ca81eb011c07a41bd805e06f2029c04300a501460218050811f011404741bf805e06fa0ddc02f037528060be8a00815702ac0184507862a0072256c3c50205070601781c0894b0b7c17084a384ae0ab2082c3b9020911f60dc827e88e704941f3446b88fa118a234c4a30a0e12b2108c13d00e5015e02b84730109001e02b846908d6141427a8463094a00cc00381ac813701241084089813600f404440038296000a044c08102960222237c46f00ad13ce0128084890711a402b44778a1a13cc20a4467804a033c00f8030827301d4069810b000500360b481388007009400184c50906030400680051439000e012846708ee000a514c11f07cd289e08f83f888bb28840b840ab88ba02aa072c03f01c928960ad812f02e1288623f849889f710cc260c44909f21434285448589de1212230c461097512de50582f0895314342604481826e05b223fc4fd09f511b6236805688cb143425b445d88fe13d42324089804e015c239808888af1204241845708ba118c2548a20944711ac02b4a21944200d2041c4f50949000e0188003010511ce23984f508d5288600381ae88e314142384a17804e007c03a803100ae285c2314a1b94361202250c505090111f628284a0815b11f40564a1f80ba04fa50ec083006211c450dc50508c508d6024823489bb143426e4a198906015c22e846c942f141423444ed87d6117e22f84ec88c311842804a15884a0d7c2184a13825a05b2249c517092510d620f843494230b2422844b989fa12e225fc517097d12f628b84bc87e70fcc2284a0f824203d2506c3b70592081c10e4a0b89f613f42634a0988460a1c126825e940f0124119817d042107460e88951039a252a0e8c4e312aa07444a44a0580ba018416f44e383c6072c4a6447589c611d2501c449099e13f4287427b885a09ec0178233037928060178233037508d611a821093ff0b2c11142818502106413d49fd889205b4285850d092d27ee20f8433063e27e627c84cd8a1a13324fbc0fb091b112424684ef0a2127d6165845093e710ec15b81fb0539229e4f988870512229a4f9c28d052621da4f8c41f085210d24f7c15d02be1b722d9c5df02b616ca4f6c3ab02660fc24f5c133075603ea218c41f0861) (q (ReplayFast.packedGroup 6 0x10e4182842508ee2062201c265072312ec269429d88c6100c202839109860a72231c5090abe12fc231482385260a54411490f833a2a1a486c1850659242e144806490bf0d941f5481989f210ca403c4af09f210da0c1c183013517d60c2826481130a3414b88068047008c04445ad8526099a2b2c2f5141610da2afc439148515661d384488a9f0e7c46f454d85220a4c416453d89f210c2299c12507f5132621084c88a5b02a4049451985220a4c14288188a030e7c1d0863489cf0e7c1d088c089c70e7c1d0888e899310e41d083031485129e47783a711b50f8e09283e289430a34032403781ae00da0e6c355039909ce213827284730ee411c449b87422a4a246c4530801003603b800c83fb01f40fe4475874229aa238c39f151911a605184ee88cf0aec52d4337876a2902150c0a10541001619b800488c7104414e44578476049403942ef84860bba20bc47f08650f8624680fc80670d6405d83af14b9001e08d80ca8003001c000800b00650f7e1d3831c869b0c241da832886930fc45318436800b001422b4283856a0a0a192c32506920ea41d3885c86930c9446c83ad10c90c961cf83a30742217a18ac70707562262139c289049a09ca141c2c3058217d20e8c3670505008e01181d08113008c4aa84e312b1008e011808885e70a0c41683730cd90a0e1ba83710d5509fe2d285ad0322169a13ec41d09e609c6189801c84d702cc5074169931a034c0b44205876e0c541028394848f114c0d8423d87be01c41f0423981da040a0fec10100a107561d6831c839b10941808a97086507260b882f50992126a0e3c3f702850716099815b02e10686164822282d3033c4c9410b87ea1142061c02f005a10b41a540c1829604e2043c4270869000e00182cf14c200bc17c810b0182030c0b489d912fe0bac0434169838600bc2a681e512ce09b42ac410b859e0be453081c302161534135855882170b3c530802d0216073c4d8896b04e2267c067852a8047074c011410b859e298448e8951121a0bac138856481830b3c530802f1232252c11c890b04da1592011c1cf03aa278a001c1c30006008c08581cf0392074c06081cd13a10306011800301820bf2085c003004603040e1802f0216077c0f281fd1399042e01781c313b2076c0fe89ce8183114c060810b005e044c4dd81e51379042e22981cf03a6044c4df40c1805a03040e781d3136201a4033898112d604e40a58167138d030606180d30a69008e00181c3005e008c4a580c31292075c4a0892303fa114c089823d1269008e0e181c712a207141148945039a249c17e802d126202bc486806900ce114c089891d127201e406681a10216025c011814b02d2030428c8a18838f070c01681cb038e24bc4a1892503fa114c0898937047b033429a41fd85fa073600b82cb033d06c61df8450822701a402d814281570ad453c4003800615aa043c0870155030e017802d135a153c4d540ab933607944cc4089811207940f389de811327640f489da810f033c296408388c210c2004c4a7010611d451180090109000e172800280230c0c1d0831e8007000c00840758836105c13f406b927624ca008c01101122542018c387070a0c1c196400380d60d44008808703a606c421b85010a06132424e82f305de111c15f802d021e01d4016896b1362267c04b801f015e00c405584630942030c0b681130005030e01689b112d6042c09c893f018506c604381d3002200b4299810f933e033c4d8408781120044087406b802201ac04381e9021f00bc4ec4087805e276a035c1d303aa00444f14035869a105c1a44011802201ac033803503ca0b844ee4081840e0e52008c03503ca004411e824704d200bc4bf802f12d2025c01689ad1336033c233846308e2139c04380090102052c13e8971138a043c0a889b6806b00d4044c2970522157a01ac011005e252a008c2450afa00440e681cf03962562008c1cf039601ac033801105c2255a008c23f047a072c0e7801107ea00d404481b1005a24c20d8c25704d20a640fe82a312b606c44a741fd80d2019c017895d05060cdc2168167121e14f20d8c173036211a40fe4089848e08f40e581cf12ae019c03582e104d201a4016890d1262244404481a182ce24f201ac06b00ce0b7c4ab4011838a073c0e58945002e070c0cf8011039601ac03389dd14220b7a008c017077a0c940d040058022001401a49dd805e255c0e789dc9547093412f4aa1826e05c24c6c98d01b226822a7c02f005a072c0f2892c8a9b153c14282910a99153e2a782870ac9279606680cf127124fe033802f12d627640a58337138e13bc4f2490f921e052c49f493b819a24ea54fc3070695115e22b80c2953b185c146862887ff018402f83e6841b08640bb820c830709640c1841c87f70fec22583fe95370b2410082da898713842614a9983f20e2a54bc4f9099a0c7254ac42508612a3e1d68a8e9527063c548c30306392a3e0c6836b06392a1e1838a86951b0f24182838a8333066400e4a8b875e056c05d812f01fd145602480470a292a2620f8297057e0192543c37b064d2a1625d825e95070eec2284a81860e0ca253fc043008e0f0c08340659456116a031c06500c6012402284a305c20aaa260c41f098129f6181831e8983130453dc373086529e61278260867b0cf420e44ed89da) (ReplayFast.packedGroup 6 0x32e09480ca85e30b44178414d88c2021a04ec365074e10845388409080e24e2042c14d029e02740424adf84160a9a548c4e11521201e20f82c502ba201a433c8db075a219a569c309072d28ce1878a3285df0af41774a15852e12dc50a4a6394c610ca539ca7308612a461c680e3020528ce1dc8a328a5b05742964969876625a243ec3a115a50e361d0838c8c43188443e4a6f87422a42110c3c315b500260138008843f0884227821e943b108450e4a21884229ba4fec49507a127a609b89fc93270b044f448ef944210ca411c99307f12036411880d052e2212435c86b11de0ea4433486b873e0e8c4354add808a01241564a29916e20ec14388a08f4328a43d082c10f611dae19783290616067a145c28b0ed52b6e18683288dd70c3437547a7817e1e9a567cadb05120a543c94a29856a0adc3cf4a1f835622da4c2c1ab0d2125a61e983968dd70eec3754177809205da0f5c0a302a9043e08781ea902b00d41a38a0086bf0ddc1af86b2901301c4404406d80da287a08fc3ff023d2026030813e82ef05dc00e46eb803625a2145c28b052e1baa3eec15b10111ef602e8ace8f3704ac1f34139930a25644e0896d027226ca3cac28101111dfe20f88068e9b0c24196474b86160cb238dc20304391bae3a3874b05261d32372c83306c219d2294c6e705261b92032c41f0f0e0192148c6eb0e360a443854405883e1012070c3610d710096014802501c214a2015ca29005620523b5c77f0ed5146628c879b0f7a0a443ee45198a320a541498794945320ec450829111a100ae14a8293104d000601580009167109c21288b290eb0a0c5144017802e00bc0d281f0902f21d414a8289102d21d6406828f10e92b6e3c8828f0f5d2b660c78a02868f10b41a34a8f86062a3a56bc4290f152b5602f805d02cd2b4e181838a8ce30dac1b683650ce12b461be81ee8f83093c12687c0959b06445664acf80c20b8a566c18f10052b2e3f48ac982b61c92563c3a50e4921c614688708943107c2504ac594be05b2188c42d083a09c6188827091570a2445549d988522762561c36d0d452ade1d080bb156d276618183a113b12b0614682930e0127e61d089f8957f0db434949d986da276255ec36d0ca107be0dc81ee844f0ef41134abb84b20c445284ab9875e0e843954ab786da27e253ec3af07421c1a4fcc43113f229f2543c13706d20faa390ca87073e0e941d08720871b0c0c1c64a038872280c54844d5891e135237ac30508560f2419cc0bf067112ce25986f49277108449d4ab580c20b82559c2b5049e17d62fa832c956305840a94449825e11244fe848f01f705840a280fa86930dcc09b8348955f125c5124aad87760ca2555c13107d52aa6232826089db04cc2764aa783320c9a552c1fb08e1048e0ac812302a9291e09983ea93e710e447949e9831628224a4c439095d242e18388a890f30eec5234487885a21e21a2c34508b304a406240e5837207d2058c0b108b2121c072432b860e0caa454c1b906892226213890a90f306e41a5486f87762522432c86507620e8c3834865908e0e943774859849e27ca412c43910c91bce41283a3074a1bca412c85907621c6226fc4df08650c5618a839f074a1c2240ac88b052e204a3bfc77f05221d3228cc5190f652026097816c8a330a5c3c8428b8ec60a543a5408990121464044828a8b5b0aec2d642eb93c6261417589e8802b005405b80ef00e520264048815104920264378889051e202240ac289052a2052412c825050e22a2145c879051620423c3c429084a1e1a54ac41f00c9055e022804702ad2a4e18680b6951b10a4213873a8e531ca41d1890f874a1bfa394c72d076221a237dc729074a0e7c39846f98df20e8c1d2839f0df51b261d2839f0d9122ee1e0890e90cb10ec45d472991e20eac39646f98df221941d887288df30ea41d586f8950f2a1c1d583a70e3d2a1e46c83af0e512a1626a831e8a5b0afc2964a79860a23522c8c2b30b2128c620f8a3094d70db42ce4a6193f210c252ec7dd057e178252dc3bb060e0de41934a51885a10724e7c3a1139d290e52187a3058a175a521c2bd057e173a520c12f13f928f64408703006619fa514c87f056e2132513c3a30742210a43ec87d05660ae4304487d90fa0afc3034a23874229b45484a1d875e12ba50cc4d31521284e0c7849b09a72a14269462185861882507c0c5069d282e186832c8c430ad415d862093bb132c24c49db832229324ecc0bb13f51de61498778939f0e9436b49cd85960bda4e3c2bb0b89135e26b84f6937f28f419449bb82c2284a4dbca270801264e5148400854b0a9420e498d80fa0fea04ac04b012909e621681b904f125c61b5849a928310944a0496b85120a4c45144b3874212ca37ac6f5075e0eb437c46f58e3e0ec442e44b3874a0e8c37a4215809a143c259821492d30cb4194837f033d259e4b389690be20af43044969857e0b14420496785820aec16185f692bb1e7c16285d089eb02a427a4957825a040a4a7c3551529252e1d183a110c125261838379065125061aa8432927f29441334345885a0d1249ec17d0466083a30ac2890c2924ee21c8303074224e6501831e92670ddc1af86a4922301bc0b3455180061542250c4270941206612c801c88bb117421a44c38742287225fc36d0d71118e2168278880b))) (q (q (ReplayFast.packedGroup 6 0x12740b68143134a052c4b240678b0615041448535002e044c0348067005a26944b2814b02ce26e229ac0170a6a152409b857c802f160c2a0802f002e07c40c286a9131615aa358c18503e11aa61498a750b5915961d68564802f00bc0fa837f002d0536144814d06af0b0c1ab467186a207d21b1c081083628fa1abc2891545036606c893085e70bcc1ab88d506de20c21abc36306b220b2179c6730d560d5c358429995821c3c144870283a3074433882f310560ddc35441d183a220dc14c86ba83a3074417983690ce50bb64c482ed13cd2c6609781370e5d2c5e210842311211dd62138774962b04dc099858696270efc24647b184aa1ec2588cb0d08392c3e40c847c961b096c00e4b0b85261a1a300c5f10c0217cc14188888d1b0a24149868c93071aec32781330cd1137e21284de8dcf0ee418b80eb072d0416076810489f7107c27d4457808e115a174c29505261b9a173c2e913060b9c17542e985d20baa380c28f052a1c02200c1970e35088e22982cb0802088c03e8b08865f0f0c1bf832f0442066223dc52d057e11ea584c05104452c1e583886107621c8a583c3af075a1bf255ccab90e460e9446d4a038842280a28bc19d0a2d2c1614980aa960710941b0843296030dec540489991320e8c4244aff8c620a4c3094a6b94d618da57ec613052a17ba553c221154d2bee2c483730bbd13d615f84f485bf109416f4af991ea1afc09b87f895ef184c57ac2bf11152ba657482c30576175a579c847073e2122578c881074222124e6c2d313992bbe47883a111c11dd62148774948f0eac52349db875a276a23ec42d08f9002603c8008810b10940424ad9878a284219ac3bd0669145e1da851685f70ecc17d48898846222214ec43b053928661d08a188e370b2438d493386d624ca050ca010445025e165809705f9002e050800a846b0a8c11a499785960f040ce821c87230c041aa82890721159615e81910526265a0b5c16b0ac9035e05480d685eb0af417a4ac3817e0cea25bc4b7010d0e461c88aa2953f06e40f849dd8066277451244b9884612e2532ca650865276e16089da86730c0419c49e982ba27a21c8c3910639273622989cc94a323b447a83c911e521e61d083af0db50f960ce8878824b0e6c1ca812507c90e1e1c383850e9b0c1c52846f586ba1bd2093c0f3016d027e062815302b2049c04f81668a0f0ed43a645058a0e14121b3c36706ca20ea1a0c3a115b1032e1a080ca94cf067435746d582be057436a493f884624fa0bfc17f037527d61bf834c8f37116c206831c85af0b5c17c447388e61e6c0a94977875a0e8c46e49759476247a4b9c67506da20ba11bc45314ad08361cd8107046e0832040c3b70101245e1498a30922b0c5c0d649139226245448b80cf12ed245606c80cd1229244e4ba891301a625ca4d9c3b901da041a4c5c3bd08a627d2289c3d314650f5e1eb851292db06440ea4941881a27ea495c4290eed24860dc8a9e842b057c1d88214923f0f0c19647df9366052c4b6448386da1a32226c289049a0644160825e853f056c50e426f95862312107c3b901da0e6a0d6c2070b650456226809788960872007c28d05261eba005c29f011d00261148097039609bc004800b001d00260e5809704de002204dc09b041e0b241544009801206b2086c4b50491026604c810d090501ee02f806107c9001603d811501a6073c002433d867e0cf2362c3af075a1bfa2d1c7d505261ed226bc2930d890b7e4a084d7010b0c0404241c98f7e1f7c14987f881bb19441b0872681af057415f81c880af02340aa400f80ae002400781ac81ab056404f815281a30b7c031807280d701ac06880d701aa01ac06880d71241034603580db01ba034449540d581aa247a2b3c15b02ba168a2aec049008e14122adc55b05120a4c2b3455b8ab60a342ae42f584860bd22bbc24d051209822b6c3a7073e15b45708576842f0eac53340df809a085a06bc0d701be03744c54aed808e01140ac49bf878226fa193c3c1064d2bae21c83a3058a12ba574c7b3057e1742530ca6114dd25a61b5896895cf040408e8159013e01ca572c2bf0576182a571c01d01d2054a570c0470092142a569c0ed04722a46083807d00a529ee21c839f152929c60af82bf095d217e0c88a6e89ab0e9c42f4321875e03fc26a832085ef0b4c17b4a63860229da501c3a11405293621488ee8a9b22442a688c290430a54526480b904215344054a4d852e2202215c30f072d0ce6215833889bf0c141e4835b09bd26ee08189bb02a5255e0718956935304b45484999817600424cbca4d0a79249649281d3133126461e18a8092530f0c19441eb814207aa035c99100d624a24c8c99101a6033c4cb4991932203644d449718c9204dc384496992e20a5453042a5854a0562474c42914f5234e18789688d5f0f0419742fb87a60bea002c231000911be04c807908dd11ae21182c3095d0d4e357846b0d561aec1a986b087e3298c1f846af91a61abc354835b0d491abe1aa83650d5d234e1b0836d06e6234a235c46b11be0d7446a446b86b20da4474429986de237a119c36d0b31070614c808e835f05cc11681ae824310a42138748818b02cc09080c482fb08cc0be81c0829f0ed45694027804e00a40a744618896040a042c3550675004e0a78085004e004a094c20708d5) (ReplayFast.packedGroup 6 0xaec318469b8586271a011c17500450f6643783d88d1f1ed414a8796864f066c19340c793d6031a346caf3075222622f7c5ef06e60d843f6468385122292340c43911cd19f621c88f088971a1c144868e85fb2a04227844b05f919c633b82c50b1919be160858a8ccb2c2c34f461586c223aa2f7c6bd06b619922f6c4390d71031e063811b0205179e2f3837306c2225415d88c68bcf179c1ad869b05761a0a2f3c69f05761a1a2ddc8a706e614be346852e8a6716741b0863a823310e42578aeb121d03d607a81190a6516ce46483610d45160e44b83610d1515f6445828d10f5003e00787c305121eca2b5c6f3052621922b2c6150c110d7e1af86e484470acc1de8223078e2a622b0c28d052621ca2aac2c51085102e1aa86ad06c2235a1aac35506da1aca061c933018624cc205866c8aa318dc392804d10c5152615b86068a83017455a42e385c20b8c22984d48a7b057457545358d160db44494483890614bc1b6853190e22202297c67d051a19fa241c96b05120a4c241452b957a1c92293c66b06da1fa2286cabf116114161de822289d70b241fcc3c9054d0f664b9837706d61ab2159c453077a0fe20dbc3d9036e00d2116c2b3045912e625c836d06ca1af226ac2c705f9134e21c88dc897323841b986ac896f2b941618628894b223c1b9868080d301a439a85bb0e8e122e0ae846a84b3096417a43678e9e01a441788390bde0d9c3ce83a702ba04a4161881288d30b2c17e4457818a20521b3c82f06ce20e21f7c3ef0bc911362108a76845b0a34116440b86c220a21f7c5ed0512179a1efc42709f50006000845687af000458843c980022c321c9c001161d0cbe000832e8723000455343878002141219fc00112e90c46000881884e3000413842f580020c42177c00107ad0b560008ae685a3000457142a3800228ea068c00101a105de000817684fb00044df427b800209f20ccc00103310846000821080e70004039401d8002007211dc0a9038908b616884b68453109c1448a2a83ff159c2e6815f0d9907ce3c7844d0f2507561b284470322052c204840b09a60f7a0ddc3bd142105ce16081910aca102420584d303a9052e4ed853c8287117c1d389a907d504a621484fa81870db41aa866e813b093450c40698876207c09482c7102610e441a8069061202741d980c2825302740348439106a0ecc4098309087e0ca41a8883b006e08dc0154069887220d404e843b103e050c10382fb106620bc5068185025220ec0158068825310ec40f8439106a02740a18a0d030a081c17d8833102620bc21f843d149e052c40d4125800204a4103812482970e4441d41438876207c0a58439106a027411b814282970b1c0a1c02b02e504960a88504815f03cc0a9409d813a02bc21c883506120ed440980c3887e103c203883b00560ca41a88a72815f027441c882f102620ec0158142813b20e421c88350876207c0a582d505a607cc1da83090f3a027410385b3041e0494376833113fe283409981fd033623fc0dd80af11f9027641d843b103e052c169881b10260a244028439106a07cc3ce809d145e17bc376804d018620e40998439106a10f4220850b01c603f43a78a37091507ce21d881f02960b4c40d8813107220bc41d82890285052e0008839087220d421d881f0aaa07cc184814b040e28fc2d9841901e62c420a5c83903e610e441a843b103e052c41d8439106a0c241da8813087e0ca41a8803705120e1c40d41f38876207c21c8835105e07cc51f825b034628320f9c813100a101c206883b06ce29b44b641af834e054409441a7876e081c0d68399061e1432089ca3f0836044a0b9c82f102620140d381911209027604e802b02e6027441d843b103e0b4c0cfc81b0512204a0b9c09d0056204c21d881f013a20ec21c88350512206c12b8a17041609ea04ec09d107205cc40980a3059e209c41d8439106a10ec40f84071456050c263882f05de0c2440282c9040e02040d6823b02a212920b9c8130876207c21c88350bde0274413883b1072101c5158143098e20bc1848113100a0bd4054879c813b204c04e80a3107620e421c8835028620bc234814f01e2059a04ec43b103e0b1c41c809d102610ec40f8439106a20ec0a1882f0612053c089815102960aa204ec43b103e0b1c409843b103e10e441a883b107202742258143105e0c24089814b054e10741048329067e11b20a5c25b033e141a0a1c43f06ce00da04ec43f080e28ac27583c7087220d421d881f0882019c2288805076a0ee41c9882f034e1bb404e84d5032203e447d41138592081c0d681510555030e1518154815f10e421d8173035e08b40ff40a590222b34416407580022c3456f801c80d310f4206894f06aa2a5a033c3b71421016e22983f8806f101c2078a72805f093425c402d858e2a0a00fc2c7046d005e1e48a4680070d6c0014009870207ca001c425073e0f2453240018aa215842a080170b0614d40338527005e044c2a4842902ba00040b8849908fe19c42194001885201a402d802f005a050c000843306a201ac298852b06b601d4061852e800301a402d81430a920294053815d000600bc01684ff0a06117c24e816d02c600044b089a10012268a000c02f029624244b1895f0002033c057801f046208a4298803707dd044e2a4815d00d2016c01689f10a06)) (q (ReplayFast.packedGroup 6 0x9ca2e7c15d02b6167a2ddc3a514e114a64c586f685e7262c2f94173852605ca061c0c305e50266203809889bf0e7c26f427d864e09f21dcc37b12150b6616c82f8864f0c2c1934397883e2c5a106c20d072d0b56210879a82d7111c0b54215858a0852021c2bb122d006602182d4802b006400a4099887a250203bc0770131055e0ab801c85d30ee4569429185d20a4219fca7f067d0b460ab82d085d314a417482970e0515962b28293051a18122dcc5b902be1b022d9c6d50bad16be369815f0ba5169630785770c3516561268aa8813b14c404e8a8d02961586368815f0ba1027618c844702b605742d4827f013a169a298c5270b9e057c367452782b605742d244cb889e178c25fc15f0dc1120e24186db02be1772241c15b02ba16c2220c5f102ba1e7a0eac05b0882075451182330322120a0eac4a502ba1efc0ea87ac894b180c0a586128883016c22084a502ba1ea40a587be894b016c2fe814b0c1d120e3d5815d0bfd112e31b815d0fd11106222844100b6217431988070fc50d863f2888f091618d20cfc361033d10d6251825705e90dce44282bf0c1d0dc6161863686c30a3c14a887a843f0714099816d02c2054c07184c301fa07e40258091043e180a1afc35f05860ad42e1435f8ec20ae42df435b913611ac31f432b8f5e11ac2e9431b8f621eba084c77509f5021e20f845b09f6132c204842708520c743b8405b8212021c02d831b06a226442f7815d06c10c6e043805b09ca0dcc323858702b62bea119c61102ba1eea084c23302110bf63d2815d0bf109ee317815d0fb508ee314815d0fa905160cc833e810f05141b9835b010e1aca0a2c08700b6185435e410980b6149c35e4095886a117427c812d08f2025408440e5828a03f2043c08701ca0d4417e40e581ca08ce1b983650d59039602d80e504660b0c447836d0d0d039602d835f0cfa0d44072805b15ae08ec2258a948477016c577408786be0d44072805b06be0c6c2dd827b06e622ec1a889910df2158420f80870932116c21c869d0b2e199c11d864c810f11fc04389f10ca909ee1af831b06a226445768371085a06e425f826b065609ec14082a102b10dc602d8371114e0d7c18d88bb06a2264437c85610cfa2a5218dc56100b60c6c1b983650d321a9c2528657052614c218dc56100b6120c21485af08720c6c2ca8a9486370c6c332829306da223a18dc31b118116be02d88d906da1ad22cac35f06a2039402d84830b2a230425288a7115a27c427c846508cd165602d836d07421ad21b0c36106b60dcc2ca41b78b5e06dc3b145af85260a343af45998d1a0a4c46583a310b515f63be82930ed108ce11986348a6b0a0c29a82c5057220fa2b0c05b06be259c2f384c711760d9425b45558aaa0aec161862a8aab220c15f860c8a93152430782c10bf9152616182c5108d14d621f8447050615243004531885229ea1b0c59906c218e2295c3a310a1120e3c1836d0cb1112e225836d0905149e1b688e08a1b182c2bb8616829b06440a644c7898e184415f8886898f0aec161862e89431d9414487708907223c14488ac87cf109c214877086e3109c2148772868b1f1c0ae861886370db434f42f1837208841838345097d08a611a855483eb054c06a8166836f0a243b7406f8afa0a4c455405b80b60efc037813d036e013c08441b786be01bc02d8351027a018402f83fb07ce0b8c0fa81f7036a0692037c05b06be01bc171840a80df0d7c1a8822900de01c40b381b7018a054a171caed065d0ab604681eb055509be04682ac8453016c1af8aed065e016c1df835f06a208a458985610a5508a620585310906016c1b8835f15da0b8c1ed807314d61b5c29a850d0a4e09bc114814d02ba02a424c84c709420bc40b7831b02c2015c45c42e385c61586576835104220354074801d036a07d22aac1eb024514c602d835f15da0cbc1af86f3081514ae2298822823f14ac2aa406d8ac21a0c441406592d614c202dc35100da0194229875714aa0eec08f805a8aab1554305458391260a4c462406580ca01b42c145338c8e16240ad858680cb01b41af8351081614cc2d982bf14ce019208cc0e10b5e056c2ed40e182ba057c36c40dd8ef60a4c3b340658a6601940af80dc80cb1ca43c380650232038434045838b660a4c2c1475780da102a15ec2bd0eae0b043b142bd857a0aec3a847818f020a4c3b647358e6a184c16086028e6b0b0c162884c8e0b257416182c10b9d1a6e34d8763057e16fa036c86f00da1b5e53582c30a6914ae16182c10bf101b6437806c889f05740ad85b680db29ac1a8806d0a5612342278a448a571b5c1b8852704de14ac29a829301521c1420f84af14d2125c512865a85c70d441fd406d8dae0d7c404806d0e6a0be437982e28daf057c0ae864706da1b5a39ac12d06e2149c137852b0a6a02a4149817108ba125c214829f0f091c3e43c89cf0fc51c161d783a511b91bce1a880e48dd329f438283a5111919c63388751058a16fa338c2c3058216f2337c671058619ba25fc42d124112de57284b711010dc621c84bf09a50d7e1b8835e8dcb02a45124119883e10d408c84f88dc71fac1d286d887b30f6437183a30dd10f661d283b110010dc61ec837110720dcc33a437187b20dc41bb86bc8d77103c12f46a985860aec2c9464782be057432346a38586) (ReplayFast.packedGroup 6 0x110c0c98429001e016c21984f90872047c530827f13f102760c982430852003c4c5843900b612cc04e4193801e064c0ea826302361cd2131c42900b610cc27c84650692046c13143498786071a131c3c30852016c21984ff09b210e434684fb080a0574220858d06921bd4120860d160217920eac00f00b6064c12182e303aa21bc08d8429086613e41e18465038e098a0c9c429001e016c0c9844705621cd41c882c306ae18da1c8c42911260d5e1e284330a06127427c84dd14c206144dd80e309860cbe0fc821c83ab0ac412341938486003c02d819313160e440ea83a1073e23820eac429086613e421c848b065d064e1218429001e016c21984f90872064c19284fb02ba07542258595029617ca0eac00f00b610a421c832509f60754246419381ee016c32681930852016c21984f908ca10e420f835702ba2bac245850d8742218a1abc50d0aee052c1794193885210cc27c84dd0872107c51384fb02ba110430586050a3e181c1818a6113f209540fd8477030e064c133c1470161090e007824304ce1a8c1ab805b023610a421984f9083e1c3430985bb1115099e02d800f04860d5c08d83c1085210cc27c84650872132c27d83a50e1a071e57682670546243208dca7f078209f419f82a3033600740748665095a041c05b8ad900fa046c0e3435786ae016c2958447088612dc2d086a905860aec4ec85aa8b4310e42c486190cfe276438145898b1a27642d3452b8852016c21c84d515922b1c27d44d5885210cc27c843907420a7c094815d065616542d44357878a10a402d84330a0612745768357088e12dc3108a61097f06144dd80e90e360072246c43909c6182c0ae8128872310e4271812906f705743094357878a10a402d843309f2119421c835709f60e84286809501522bc42bb88a286af10a421984f902ba184c197c5950c3d005e00b86f5065e0aec325432f802e1bd43244243801e0dec12189670852016c21984f908ca10e4197872909f50cbe0ae815b065616ac23385a8848729fc4b3842900b610cc27c846508720cfc0c28267065e0d5c222815d088218242c6824308090cbe197886f04c5090e121834886af10e4214805b09f614ac346409d86ae027427d437b801e016c1bd896708720e4419d81288723057431b437b92ce10a4007805b08720e8427d815d094904464b48a8f0be102c6516887d09860444058435780b612cc56484fa86770e8c43143358c0a0a3c1f7431b80b610e439a812882fb21dc147880e815b22ec0ce899702fa07c203cc079015909ce1d1880684c710a421984ff09b210e413083a3100e18342c682630669098642287fb107a0984182833a84c7181430681ab0bc9098642280bf0ced05ae121816b07e107ce42b828d109d003e21481f3001e10e402d843309f2098430085e30f7e12fc23540e181c21a02130c261159e10a421984f908ca0f0c1318273060e0cb40c287bf0586099a139c4ff09b2123418d426387862b3c214843309ee12f427f84d909f211942e985d10b9a0934183832d030a098a130c429086613fc26c84f908ca10e413083570c0209cc07088bb0e0a13ec2bb856081c3180421c81ff08d6139432386f501c10d5e1e18b0103fe0b0c1c8831b8f96195433042618ba617442ef85890d020a241bd89910b42050409889c083ff1eec3db86f50cbd003e214800f03e604fc567805b086213e40ff8a5b030a1efc3e6846506ae178a0ffc429159e016c21884f90872178c13081ff0da60e9413941ff8852016c21884f7097a13fc26c84390c520b0c18d8a3103fe052408c431b80b60e9437181490d9909862148acf086213e4232864d063612343d782c304c1123627f84d909f211942148629058615da09fc3bb08a60dfc171848d136e04fc17c84d50f790cd61828ac283e707cc3f44223866a088a0f9c303074210e4214805b086627ec27c81f30cde09cc23285770586186a19ac683066907ce214805b086613e4007869f03e6262c1b389690f7d07ce23284cd03e6199a34fc7cd0852003c02d8a23030a1abc34f8097140e07c234fc05b086613e423287a10d3d1abe02d8a23030a1abc1e28401012e08a417c46af80b610cc27c84650e0a1a7e2bb87be86371f0418d46998b5a061419f46298f221edc314865e872315dc1c84659899613ea007c7cd001e2ba4214805b0866196427c468383e20df40be42df817e0b7a2ddc4390b7517362e685d30ba205242ed46818b12177c37a85da8ccb03a424dc15901aa023a0f9c665093607ca337c6d113b2197a333c65d0f6900c61e080310d5d15160cc891e87230f0c2a282a3065e0e443dd865f06f61bd43db46658f6a1f143cb89930f4919763cf8a8f0f2119662ca87be8caf280c3c246558dea1f1a326c2c7048d18e61e0819b0e3518d60b68079079a0f2c056c16501590bc61bd82f08c5f0e942454629860a02fc19dc1ab067509fe33780bb04fe122c40386ee8c37168405d85888c330afc3bf46158cbe052c32e461192ae000a300c3a5073e1b722ffc62108aa2b622fcc3a507461b3a2eccacb0e1e11ac2ec45ef829625a43c74149849a10a40a4452b93e213e42328429087229ec0948aa30a55179e1d1875a8baf10e433884af0b5f0e941d186c2880b18444038848865705740ad85a684e716bc1954149860a10140d5833b0292)))) (q (q (q (ReplayFast.packedGroup 6 0x1943e7409d8026003c214805b015a10cc3d684f9099a027426e84a9088e031c3df885f0f9e093c0fd829b08e20b3c3f081b90501031e27c84cd013a13fc26c84dd142e0b4c12b81f9127a118c23881ff10be1f82056c00f0026193416c80ac817321640458122815b023c091409d8f761f9442f87aa80431eb43e987f7154a1fba009c43900b6004c010809d0ad6064a04ec09d02ba056c2d58293065502762d982930ac10086009843900b600844b3812907420e7c1d18599013a215c42082e3052a1ffa04ec3a3052e0a4c3fd82e3144d0086009800f0852016c010815d086613e427f84cd09b2027430485f7052a217c2f4823b0b260b8c178827b0dea18aa04ec429086613fc26c815d052e0a4c2f2858d007e182c17182f1030e08ca01fc15d0b1a10a4511818503e206a40dc82df0c1900862148519086613e427f84cd09b2008414987a310be198c2d182e305e209ec37a87d6804310a421984ff09b2146401085a305c60bc40ff40218cbe10a4511803f0d61004e21c842900b6004c26589670e5228c2009c02113e213fc25584f908ca10e4214805b00260f0c4b3809d14620e8c05680c7015202e2063c1c7108102e64b383c308520252056c1c70be102764b383c302ba02e404e81c7088102760ae83c300b6027405681c7046502e60e38608815b0f0c43786eb018e0b8c1e181c70b1a179419f823f030a043a009c4390852016c009896714620e8419d4013801e00844f884f7092613e402d815d015a10a4576844704d20bf428e858b088229844fc80b9155206540c4824b0826094c00980bf05ea17ea056c42902ba27c427c8465099a02b40a480e50c4602ac30540e588521292056c15d015a039411d414984ae18dc576842914c2052c0c2858d05ea07c430681a905bd0396056860b0bd6062c2d640ad8222052c2f2409d888a05aa048c43907460b040944021887210a402d80210bf2290c2658a3080db0e8c3d64021804210a402d843109f211941e187bf1486071a010c00f00b600843f4406588ca02aa010c429086213dc24984f909ba290c1348a6113f228b40108615017201942f7814b03122aa4125841304a611f43d3801280cb10a45308185086213e4266865d03e200fe0d481b905be1eda007c00f007e0274032806d015a067a036c00f007e0274032842900b610cc27c843900da07540488289017a185c3178710817b10e41d08a2304ba13ea048c89300b610a40078a23007e0274032806d0dd210cc27f845f0122262c0be83670e02075c4f6409180b610a4511818506060194109843309f21374111805b0852288c0c2843903aa13ec2198503093a13e426e84890122087c44f40918e1a0a2438a406d80da0e8405e406d885210cc27c843900da13ec04882890916097451186168123224c1e284290866140c24e84f909ba288c0c289bb01c609fa036c15d0c260a2430f40658852016c2198503093a13fc26c84f9091210e4032806d0532056c1d2852f02521f740978a2502c2159404880e480cb01940a4842900ca0e842ad80890866140c24e8439078a15940ae81290c4226ec07484010039027601f809d03e60e941d1886505121bc20f9c00f007e027418d81d582ba056c19582890b51064e4b3812882930a644ec852e813b00fc214800f00b610cc27c8439083e02740a48193051207540ae8aeb09160e7c42841d5807e064c14a8289001e0274214805b086613fc26c8149078618741f7858f073e2c0437a83450635064e007803f013a10a402d843309fe13640a483c30d1a0c6c0ae8233066a163458081878dea18320a4c42900b610cc27c841f05c621bc0a48289052a0fbc29e87fc829310a421984ff09b213e420f83350a7a0982036c3c301120b8c58088a70a5e1bd4036409d807e10a4007805b086613e4266809d064a0c6c0ae837b051205242f940bd91260a24458409d81ee00fc007805b013a193405e84430a6902f6214843309f2133421c841f017a0a240c3815d15d6122c1d0884e830f0bcc0a4c85f0c2d02f6214843309f2137427b8439083e289c27d815d0882147c302860b0b1a181c1818a2313f602f412a81fb030e099c20a409d92ce00fc214800f00b610cc27c8439013a0e8427d815d0ac9027620f8a9d02ba2bac0f9403f801e016c1218193029202740ea82c3088e0b9421484330a06127427f845f09f212242db8643162a00fc0e28a4713da149431a41d5832602740a48429001e016c2198503093a13e424480ff8c261c3444f80f98886111c0e28133012203fc07c80fc813b052404e824308a60ac45414149832610a4007805b086613e4232814903aa0e941cf83150aee1c4a0eac439085213ec534815d0b6d052604e81930486003c09f898b0852016c21984f7097a13fc26c84f908ca10e40ea81f7074a0e8c1ec86f1141205240c28a5b0a5107de214843309f2119427d8a690916149c2b389930b51075602d8865065613ea04ec193048610a4007805b013a1c840ea826306ae0dc40dac05b14c2025e4b4818506ce025c0fb82f903e20e040da822886af098c02d800f0326027439081d50486224c22384290866140c24e84f909ba29844fc818501f209fe26181f9012d03e6071815302c205b407c897084c7016c0078193013a1c8439a81d5887210a427d84d515910276121898b013a) (ReplayFast.packedGroup 6 0xa54055400f8852000c0098549001e016c21984f90786140c24e8465004201b40ae8a7f137603a4151833f033201e40e38ab3052a205c04e881c80f3000c44d406d82ba29fc1e1805b0866140c24e84f908ca26ec074833f033220341a4809501522212010ca7f0786152430786990c5a1694151809d15661892007c00f000621a2007c977000621a4009805b000610a421984f9001e05742a48129081a133446e896d1135003e2a485fd0c66183c1d68191001d004e00184290bba1ea4162801300421ee403687c9013a1f443dc85470786016c21984f908ca02e2036c42900b600c61448025810615da010c013000617743d482c50852016c3ec87b9052610c427c801788ca0d22009c0030bba1ea416287e3075a1ee40c8842900b610cc27c800f899a119418e841104c900263f980038852016c21c800f004a10cc27c80210012000c0098017073e122c2278129056a0be41698626802f00940108009002610a402d843309f210e432186fb0915004e214805b0866140c24e84f9091210e4195831501fe04a2001c00f002600c40048021004a10a402d84330a06127427c8439002e01b41cf848b162a299400183f107960f34056804302e205b4290852300f102b60ad81190b5622ec122856680db10a402d843900da0e9439840178852016c21984ff08be136421c832b062a01b409480170c42155412b874c8063009400480210e42016c0188013085210cc22780ad09f2031c05e81b4815b009401080090e4210a402d84330a06127427c848908720cac09480ad0c2603e438640ad885210cc27c843906c21c244ec86868063003c012802100121c84214805b086613e421c8031091602b40948043096e16ac4ec86a8815b0094004844e80db131c27284fa8013004c08d8013078a003c0108429004a016c21984f900da002405680c7073e2bba063c439091618da056c2cb00b6288c4b4818506ce0be410e82d703e20b4c13b8182801310a42198503093a13e423c8439001202b42ff84fa815b139c013850080132bb4214845508962b645118969030a0d9c332801d072606cc004406d80260f1400780210852009402d84330a06127427c84dd0872138c036861302ba04a415c88931376038c26181f9142e21fa036c4e3087201b42ff812880db138c214843309fe1364223815d04661234304858d144604dc37a818507e218341228a9f06cd00860108013077a10a4012805b087201b44c580ad0d46132c27d83a50e3a016c214843309f2119414981c6815b262c214805b08720cac44580ad09f60e9438640ad857e184a036c013023600860128013001e008402d898b00da0e84563406d887200c40368ac9096e04a2036c429086613e421c848b144625a40c2806d0252010c05e86a9156e16aa036c15b0ace161c0f881a903720b7c08c4031885210cc27c84cd08720cac09482b1096e18842c48435057e28f42aa40218026262c02d800f0026009421484330a06127427c8479004211141d08637118a009e054816f02c20554045852c8043009c214805b086613e421c848b0042010c3184021889610a421984f90872122c27b8493144606140ca8189088e1194214863115fe2c140108626804f016c01383a11125009e21c861302ba2bd409440258026009c012800f00b601b41e08429086613e427f846509b2038421688bb060e10741258257006206143df826515660b0c2ea406d804a004c02d842913162ba421c84cb09f60e943704027804a10e4214805b086613e401385d90f69009e214800f0026009c4c5805b086613fc26c84f9004a1efc5118969030a0d9c0f881b901c1009e012842915d21c3c21c806c804b004c08d8013015a016c3f48429086613dc24984ff090a13e426e84cd078a1efc16580f70872107c1818a23002206140ca8189043a07e426180e3095a04b40138477028e0094058402781ee104c1298027016102b602d8013015a1efc2148ae908aa2b643e9824f039229ca056c00f0026016c3df87e9085210cc27b849309f2288c0c281950312072457480211552093c3e940219536095c16484a30592133400884dd01ee2aa42098253004e02c40fc8225054e09bc02780d10422039c25640138042004c39a86f9087210a4036c05b0cb1004e009800f0042114c01f84cb10ea016c21c8729025100fe16382f68043003c00984390852016c010843309f2119401f83c314fe0274056873500da04a41cf83a30d1a215405cc2a3156501b6214805b086613e404e84dd08ca057430986030786190c313806d03f60bc4238863a81230a540e3406d95fa071a01fc4290042016c21984f9099a003c21c806d064a1cd4094815d007e112c42f860280db008402d800f002610e4326806d050602e409480910a1902e6214843309f212a4266815d05b2180c42f80b90c4501b600780130c9a008402d8439144e00fc43a8128807f10a421984f9099a0574305803f02221792010c705004210e402d806d0251019653f83c30ed6199418882f5070900860108065078610a402d8433088e13e423287bf038e0a543ce402180ca003c009842900b60bc4171843309f21374010809d942e0b4c49e828080cb004c007842900b602740568367086610a402d84f9099a019433380c712d21e92032c4cd0cce01944b4885f0f1d019626686670d1e)) (q (ReplayFast.packedGroup 6 0x3de0c8840312d9039621984f909f628741d38730801707ac005812281c30b1402683e081bb0ad431340d9837a13f41ca40d38fe2057431e4095812a1cbc1d3872280eb0b4c03a407180e22442068c80b10421532063c15d0b6902f621d877681732a4408140b1816222440c5818f10c102c60c6818f109502b619585608157057c0ad85e0813b108449c409790fa29e41c5409587560ebc46f402787760cb2011c023004d024e28a8090810f10b4138834e8047008c0d14027810e009c0f481dd03c6250a048c2590039021e013808703be075c4aa4087928e07944e94027804e021c0ec81db12b1021e4a881e113c5020e1e982fb08ae234a03cc3bb141501a64e487df0271019650081bf066d00de06280cb029d00c628381770a15009e4ea89d103ce2512012c02513ca249c0698994804b269406c898e8043249c4cf81cf1335005e00b892f039624b200bc1d303ca26aa009c931135a073c4d8401195da0f5a007c613057221fa004c59305721a52001c00900061e22004c003002e000c00980090872016c0078011023601b436480248023003c0048003002610e402d88bb033a1e1c19f806d006d003e01380030026008421c805b001e01b4012400f804e004c00780110012027403240278006004c0108011001210e402d841f004e01b427d8ad70f0e1d0c36583b9078e13b2013c00f0022002453f809d0cca0512012c77f0eda0a543a74013801e004400180130ce227341af4013801e002400884530006016c20f8013131601b42eb803f09f210e420f84330f0e24ac365875d0b96296c0fd81850429004e001800f0012016c171864d10de1e1c4c584390866009427c83a308ca1d443aa80130e89009621984f9083e12bc01280828023000c00b8009001e10e4001805b002201b401386c90211009e02d8003001e0024008813f131601b421c85af004e222439d85c10ea61d2414a8806802301a408d83c30872008403c8011006217043a9815d100e13ec14a88b316020482018c42700610046546801080f31d7c04183de80d3114c234886f11660b8c013843309f2119401283a30aee1d4a012c43309f211941e1809100d1004600880250e75009e21c87390ebe1d442df8747051e09ca010c39f0bcd00260018009002f1db416185ca80231ce4144873a8013000c02d8009002e00443c2800f04260b9421c800300b6107c1d08a03127612bc27884fb030a125c2708a2d0eda172c3a1853f0f0e0d043a7865b03de02ec1be86cb15ae0f1404a40118006004200bc011002e1db2008c74302ba172a004c00300121e1421c805b07420422004c00300420024007800300b6020c4c58775012e288a004c4390006016c00480110efe13ec04384a1084e1d4c0c8875e8023000c00880218e7e05742e340118006016c0088427151a05742e040118866288c27c84cd0022020c0ae81910b79005e32b878503221d72008c73710be1ce2007c0030d36005c001843900b6003c08d806d00220a2c45d80dd084a13ec1d280788023000c02d8017001e046c0368439086e1dfc27c8503074a11e424e86c10d8e009c2cf400f8022000c21c805b012600841d0800e812b050c09b89e9079a0f2c0b88a53014e043423740938022000c21c805b0efe0e843c24011802e000c02d806d0022020c149873d02ba1712008c43709f2133404184dd078a03dc3a1815d0a36171c5548a6f0022093c1298251030a06542e180b105920cba01bc6c909f5005e00182bd002e000c3c0401780b6000c01b809308721dfc21b83a30b5e13e400b8750812700dc0018093036e0a2c03683c305c60bc42be80dd0c22137a049c05b086e1114001843909f2024c3b1873d09161712049c4f908ca00dc001806d0d32020e39c815d0b7d00de00182bd006d01e626b86c6806f10e4001800900b6003c001805b006d01b62e785b8806f00dc0ae85c50b7a171c0b985be806f1cf439b873f02e61ce2010c7790ec9003e3c0877e80130e841d187588007000c004842900b610cc27c843f0886111c1ad4009801e000c004802109061cb40a086fb0852016c2198503093a13fc22f847f083e116c33e85ed0af215ec0e28a47026627b43ee822b02c2058c2378153092a09ac1e8802d817e23e2010c021131600da010c4290012016c2198503093a13e4244800f0006120c01086f90e5a21a431f88f1009a04cc56280fc8043003c394803708a6003c00184830852016c219847f0042107c22d802d1049008600780030042120c036863300f20b0c446407980f2016c269812880db003c00180210012120c214805b0866140c24e84f9091201e4036808301261f7409780bb01f5024e2cb82c30d09020e2d882c30e0d01e6259898b0e4101b6214805b086613e4510872d01761ae2010c4290012016c2198503093a003c00180210c661c7c45f80a9144a1a9a010c4830852016c21984f900da008421f837309160aec316406d875e1cb2010c05b144201b405d869d00421a12036c05b0e3200843834043886613e423f84cd05a9003e007811b001e000c01b80090c7e226c46e82c302ba262c576842900b610cc281849d09f2133423f83c511e20e9c24582d5097e209201bc009000618fc01b82c3057e221201bc8cf02ba10a402d843309f211e40548a4d02c20554045809280430a4c01b80428027) (ReplayFast.packedGroup 6 0x80c024811708c10116164804502320b2415582a704b60b440a8811d027607d208ec2c905560a9c12d83bd023a114208fc3bd03410466100820315b204640468211023b0b440a884608233080c0ac811781d20072085c4810d59041635b84390d4213d42cd4077830e0bb4175400d801a01dc24840fd95b61162072c3ab042e297c4fb4017802e039448d81cb123903960e781d31301005e4be891903ca25fa009c017002502f61db8b08815f06844ff8a04813b0eac555409987860c24076850702f206b41744021804224940f281cb1245020e0ad8a4081030fd41f9407b833e28a203ac153023a07d2038c1cb126d01b64298287100501a61e18a0a80cf09341438a12808721b40c888a080670c3c041400f875e0272004c319001212e40048003007e00cc03a84cb00ce126c071804300d210a42198129001e13e2034c4210f16196c2e580bd0eee1b2c1d38137057202ec4fb4043807e00240198067000601d426587d30876010a033c00300ea050418783b70a2a0b241038081035a019c15684ef018a03cc22a8a4f02ae0f24200833d033e01a2021c0090e8610a40364033801200fc00183b70f0e00cc22a845100ce010c26580e48067000c00c803f000600243c38071086613e42668033099604a4007c00f023e05ba038c2cb086613e426683b7012201ec265812905fe292418e406d8fee19ac2f187d3074e0ae42604043945e03b40b9807108da0e6408e821b02090026036803f00060c641a88aed06da0d541e9830f056602040b58043001203e404c86510cb619ac08583af14d102661e982050dce0072042c161145d01b60018019013200fc001806d07a608140ca406d8132000c01f8787086613fc26c808500da14cc08c818b15da126c07983c7040a0072042c0af0f0e10cc281849d09fe136427c84cd01320fa400183890c4203f4019811f0e3a1c9c32885b70a7214ec05f818b0152021452681710462059408b8135079d00ce3f7866b00661b820cacaed0936064e079801c823f0ebc14f811f144103f605e8a1d0d9502be4c5803e8133000c01f82c901f60264063803f00060edc20082c9040e2c2456a80af02ad0266001803f059203ec0638003007e081c17d8787086613e426680fd013214cc019811881fb064c001803f040e0c6417d83830a0a1e1c21984ff09b21b8437686510e3a1c9c001803f032a110c2db818b01520f1c07e8a148133081c18c82fb070614142198503093a13e426683af0132065431d86b30dca23220caca49039902661d7866b017600cc04c87990bb62a243eb4193800600fc103831905f60e0c2828787086613e426681930d961e1c2198503093a13e4266865b006628942e480a90ef5064e3a086c10066194a00cc0ed047226cc0a98071003105ce07681f481fb0b3c1b140e5825210cc27c862102de03f40724129887a110c07240fd81fa047e05d804282270b2403180c7840e083c517841b024902460768a2f034e044a004c009057e164203ac0ed14660f740fa404388761a5a01fc0370086218c0218037018e01d401f800307ce1fa431b86ad11622314054828d08ba0ba4097872480eb000c0218037023e00dc021803f07ce22c403a8193097101d621984f908ca15dc449403f800606540d280370086047c1748acb007e01543c285830aa210a447b8a94807f00dc03a8aed007e126c079809103260d4a03ac03700862b2c08f81730f0a15cc356872502521f7421d81611172054c16380f300e906961d882e9008600dc392419388a6064a01fc25705a600fc187827902d500fe01f8352832b00dc02187e8830706441324173883e125c24c8173095d05360268a8a8087010c063c00305d2132a021c735008605341b68003006e0ba406381830dfd010e02182c1058a184a021c3ad029a0db400180fd008602ec0c882e90e19064e52b818d80160be20a6c67b031a0d941b58003006e1af4205867501f205320c6c18d058a16720c6c3ad008606443454043883e010c204840714ed062e1ac8338824f0c5c093403f88a600fa07cc37d01f106260ae847a80b301642754125824a06bc0894187859e0b9a00cc07d0031060e05d80fd813203f427d416f883e05bc2574045808a0124155417d82ee0fe20b7c43b0e2d05a6232816e829705a40a5892282f303b41064173880e105a03dc207010201ec584416f8d7612ba085c68b05121a4a01bc16f00060c24283834d076a00dc0938177003a066419b84f302f205d419e842f05020e14005810a82df2b84001414d8d161ab42ce867b029a1a4a0b5c35101060742098c1311305053e27981a4829705a449680cd126905260ae84f482632c643fa8b19026104b609688da828f252c433413182621b7a0a2c3bf02760ff204ec0bb0139050e18183050d4904fe1da80c9006e2b6a09cc52f0d421a441428688825b23941ac86b68243129c1d0854e8163287c41d40a581620292088c8af1122119c461410f83f60a72086ca7f054504263958a030e4503064c389b512b625bc4e180c1139500164c0897f12f225ec002891c818f1b1406340fb81f6157207fc01d04160e1a07ec409013903763518af6801f003c16180dc81f7106c56e40f987a60c3c45440d38fe218f4069847b1199031e43183b10e4902de21d88bc815702ac36f80ab018d00c618480b70061))) (q (q (ReplayFast.packedGroup 6 0x20ea02dc3bb004f001c0054017801220ba009c43b057212ba008c6bf0176238a005c22106520c2c00e4007823600dc1bf8379000a0f0c013800700160fdc262883b002e004c02d400b8dd60dfc013832306f200140d882cd00221314217800b0501001e4f580cb000e11841fe4027804e0c2c0348a7f003901ae4c5814f15a10096012846e80cf0d7404e405d806e0172030c06100bb017445c4061806e22f202ec009117901064948545070900f60a3800510d500ee21185108073057c00740258a6e009427c80670b0a2c0c2ba80390a8610a44f8843306da0ddc2bf85710aa603e4002806e8073161401284f911d2150a012c56300ba00942ab8041007a12a450d856900ce00e40634025804a15c4244854b007614ec545853680bb161402e849f00c2158a033c0030b09018e1cf894880c3010401d83ad1495017601b8570804b00dc2c2402188421562009c02100260334067802500e2052a02dc6690b3602a4350400f86020d640074059819603f202bc2c1030501460008090806b0b1401a403382b600ca027c42302d101160958144806b0ec406f4033875628d2014c2c101ed008e1bc803280370a8420e401586fe145a006c037107500161dd8453031a1142000c005000206ec22982c900c604541038203003a01e400189f3015604540fc845301ba0e5c55c822700a2017c02e81f50246038c04588e30992034a002c015000a00040dd84530592018c1de800d040e0bec03380f313d60f2409280bd0342055c03e819700d6008c33980090cd9003600a8005001a06ec22980dd030a0004014801b08360c4c01a81f90186011201ac00105920ef458482a707fe02ba00dc0150052006c0d18005001a061401a4045808a016c03b4045872e02ac4f98ab911da142402784db00ad00d60dd83970352114c06e80010592000c05589f31572142426d804503f2030c01a88ed009e015e0968333012d00d604f800313e600d41a583c707b610640fa82a901c6022c1c780d2808b00040dd8453077a0b240d08b0900fa017c03083fb03ea11cc05984870696150451c4029800a05dc1648001077a2c2407a805f03e900560738005805206ec1de80150002114c1648b0907ea0fdc1a8800d035203740c2800501f60164153824b0832106c12b815301660d3c02283e5000602ac02788ec808b03740448025008a22cc21984f908ca097c345404591da1a440d58672800b00a400081bb077a114c16480151612018415683f507ee0d4400681a901ba061402282e102a6055c07980b3086a000c05588ed009e067401580c100920012027c9f3072e2ae453188e2805300041de82c901a200560dd83f507ee0034229800101860b24031817d043208041038351030a01fc001809f009e0234039801501de0c340a981610051013e0d482c900c605f41408203013e081c0018201030a056404d8155016a10640b0834f11da00a40ce8795107600944c2402981ba0e5c041400d8376013c1fb835108a6061400082c900c6036c07d817d001a080410c802914b210d4045808d12a6015a014c00d0432080406d80fb009e06ec1fb800108a60ef4164802903da0282014c06302fa0d440c280290552022c046805780fe01cc001809f01de02ac4f98a9302960e5c55c80570d4206242cd40298832106c152826b029604e4001804912fd003616481bb08a6036c07d804f07ea0fdc00083bd07d20a9c584841904ae01840148ad502a609ac006402983da05fa006c14b027227844d689d712fe26f44e2822f0052003206dc04f03760fdc00084530592018c1de8045003a042406d40458376114c164800101860ef4584854100be0fd400d863902ea065c0bd8383008a283a06dc2c901862c24030854104ae018c17a895301b6054c135814b00061afa06dc2c901a32b5458440c3840e080410182350202036a027c3bd000206ec229804f01fe0b2406e8185086a041400d83270302065c0648397018626744d789df120e253406780d1052214cc00483af14c623b2082c1bb08a60b24031801d020a04260798066820b0b240dd8453077a000402780ff020210d454d8473161202be1de898d015d040616e8207040608d409140ff8a8201440d082070402080c11a80db93de0552027c0fb0592039c06d8a9b009e10d4239807507f5013e07d82c904ae0a9c0fc81bb072e114c06e800101c610d403b800301562ae4476812d009e050c2af40fb859206ec2298063040e019c1b182ad01e6016417740db8376039c1cb845301ba061400083bd00ee016c0558ab913e61424278850f095e136c26884bb092e044407d80db02c205540a9808b01c6034c1c684c9078e07e41fd81fd0341036e02d80ff01b605b43fc40ff820a19a207dc47511e5020e0558ab9021227cc02b8083020901de0dd839708a603740c28001000602ac55c810913e601dc27888c3119a1a84268899881cf0b240dd845300c609f2033c2c901f6245407f40578fe21f9c52e8a02808b10b41c1400d80820032000cad9000201d4022404f86b2238a024c7f911a202a43224045895a000602482c908a6018c08f8045055a013c08983bd01d2039c0808001003a01cc1fd86390e36100416d835109e6022406e83830686009400186730d561adc34880670d1101261de82c908a208040228049022e08440518056822f) (ReplayFast.packedGroup 6 0x534190848f081a00ea003c00700160ec4028400b802e023a003c0170016023c04883ad0746037c02980070699005e00e801901be0e8400b8052803b006406f83af00a1006600e8019073a2bb401380028047007c0014019873a006402983a5003a2bb40138050803b002c04840198016024400280150112005404f80230142036c0328019135a02fc03f4019802a02c2005c3a9011e0e7406683a701be0e7c029801d0016006200ec3e900610066025801c80170c2403480eb0101000600f8001005203d41234001804a022c00c8053003e000400580df02a6038c0168021011e0e84051402d803e262c014c00b01be1084012808b0032014c1d080c7010601e40c48096804b017c00fc01f0472007c0768074803f008400580c5008a031c06f8421095e125c278845f09a20244029830300fa01e404b80c3003e028406883691542039c2408a5312da02a405383cb079a009425a8108804301e40ae8096803f037c0e8801f0899002e02283c315da0264063805b023602e419f80cb021a03a40cc801d00822aec00580ab00b202f4060815d006d002e0868aed00b6046c1e180b901d2010400e8abb00160cfc0cc83510132011404b80790196031c0ae80a1026e00a401980b7016601b40174009801203fc10e40038006024402280030042132c0698141007a01f4211802d006200e2016c0db0142027c016807e8073036c0508045099612bc24b850f097601f401c809701be2a8418483b500922acc07b82f8807b036c06386fb019e08f448184f108be0244028806701410086010874d01de01cc01e83b501e6024a01ec003028200843a680ef00e62bb413580a11226012416b83e3010e09d417c402994a6108c03e40218006011406f8397012a00a402980c7099613c401084d100a2028401ac369133100a655d842d061e1074077807301e62bb400e40218d7a026c05e80bb0891000e576803500062aec0c988d2800700d4001830900420ecc4fa850701b20a040f581c10245000e001805101be036c0508097001f01244ee400381b600d4002898b000608dc06f839701ea10ec022802909e2143c26884bb007a0174007809c807b0c04023824f06b2015c03b4029860214cc1ac80ad049e00a42984035816a00144c5803d006a01ac04680da806b014c06f8303072e031c02280a50996113427881050962017403780af00ee00d4006893e816b014c05080b5074a014205ac4cb018e012403e807900a2025c2358aae811b031c01c80de80d710b4035404792da0c7c02380b48103041c10c839a807301140508051007201e2039c0d503820562030c133093a123c56284ce80bf00040aa403f8022014201bc03f005d00c602883ab01210086570802100be00c407d801d01e607d2018c0d70142001419b837f15c2016c01b8080804300841ea80fd066d008601080ef15c2141c093803102ee03c4039808d01f2018206bc309155900de0048051010601e40478097005600dc09780d68213070c124400d83c60032082c36f0019040e0ec800c82030dd40064061855e018207fc20700c103f61048060811b023403040fb8416018207cc2dd00c103de169806081eb0b1c03040ef84ae0182073c3a7150d0086010813e81470adc0874047817601da022c079058601f201bc23f0019000600080ed00a610e4023803702c2016c06f84210742020c04b814900f100de01b80a305f100de229804502cd000e001803681bf000c47140178006005a008c003002100f6001803c8093000c02440db800623b2036c00300d9010e00180428163000c05840a58006029204ac0030129034e001813081a3000c57c40cf80062942066c0030ad9032e001886a818f000c4f940c580060482061c0030b01030600188b4817b000c3fa40b78006212a05ac0030df902ce0018852815f000c2cd40ab80061902050c0030d7d0276001870a8137000c397409780061fe2048c00311e9023e001886c810b000c45b40838006234203fc0030f1901f600188a080f3000c3224077800619e2038c0030d2101be001864e80bb000c344405980062272029c00311e50146001873280970f040cd874a807f0a1c0064037812a262c583401780a21fe432286bf0842018405b82b9002e0b2c11b88f5074e02144f440178ff201243228061057202dc35f815d002e23d4076800080130b240304003806e0024001878480430ed402c802080670904006401f831e0032001c0090fd200fc004844b003e0cc400184290066012c47083530866140c24e80850215012e01980090c6e112c00f83310852000c042840b00a623ba019c0090c6e112c00f8331000610a439280330096140c24e86ad144a014e054898b1189012e214840b086500ce1db841f11c20d4c09983ab0866299427c83c70912004c02e820707320684071804b0065007e0048003003e0d440298637007e12e418782fb11a60f4c1598207118a0174054822d116203141a340538012235a00fc429001210cc281849d09fe117c27c84a900060e24029856f089618dc46b816d02e205840b180850152055439288c50116007c4708a4713da08ac4fe8024803f0bec00f81f900ba286c44940538012000c35688d7026e04bc47085130e4900061df815901aa040c083813d011e00040294021818a10aa00bcaa1093a0082006c00d002e)) (q (ReplayFast.packedGroup 4 0x1405089e90902103c24b800b08ca0c241da85f4800b058405081550006054c0798001003e034c0a0815d08460114003808500160c2400280db019201fc21780bf003623e44b089a704da00ba002c001003e034c0a08045000a0022005c05101be00fc1b480e500c210345424009810a001c03d8901006d00161da8b008007025c03e8423000e014c21c80450002007c265850f097613c42688003000a002402880cf011e028401a80df11760f0403d81c680130004022807d0846014c00f84cb00c613a40038439001a000c28784bb01a60fb41f5800b000a0024047400d81be039c050400b820604040068aa300e10026000801f0282034c2658045117600f2002c07d0002001c0298439008a008403c80970846007c028813301c2038c2118ab1042d000600080051316014400480c7012e132c06e800700fa028421184af092e002a004c0dd012e0014265800700a201f40508423025e002417d88d301fe038c21d89f710de0042004c0a100a2025c00284cb01b6002400780de801301f4211805101ba0ef40038015002e01e40158497009e004c0c28008802f0284005c0491449001626580a1000e023c04b805100fa01e4026800300aa02140058005010601241428a25092e23dc235400b811e013404b812f00fa001c06f80110086) (ReplayFast.packedGroup 0 0x1012201f403c80970846000c0228001000e057400f802301a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16822 : (runProg 6 (evenMask 217) (s16822,get4 s16822 0) p16822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h93 h94 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u75 := (R u92 (R u76 (R u74 Z575 74) 76) 92)
  have u80 := (R u92 (R u76 (R u74 Z584 74) 76) 92)
  have u68 := (R u92 (R u76 (R u74 Z586 74) 76) 92)
  have u108 := (R u92 (R u76 (R u74 Z588 74) 76) 92)
  have good : Claims4 f s16822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5659,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1899,(R Z2930 u104 104),(R (R Z5010 u78 78) u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5768 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z2240 u75 75) u108 108),Z3498,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z1105,(R Z6519 u108 108),Z1105,Z1105⟩,(R u57 Z2509 57),Z3863,(R Z5268 u106 106)⟩,⟨⟨(R u65 Z1701 65),(R (R (R Z7479 u80 80) u104 104) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2714 u84 84) u124 124),(R (R (R Z4729 u63 63) u124 124) u127 127),(R (R (R Z5493 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5687,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1973 u104 104),(R u62 (R u57 Z2970 57) 62),(R Z5029 u78 78)⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2334,Z3642,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6795 u68 68) u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2585,(R Z4093 u78 78),Z5300⟩,⟨⟨(R Z1761 u66 66),Z7581,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u62 Z2777 62),(R (R Z4924 u78 78) u96 96),(R Z5600 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5710 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z2042,(R u62 Z3183 62),(R (R Z5054 u78 78) u124 124)⟩,⟨⟨Z938,Z5840,Z938,Z938⟩,(R u62 Z2365 62),Z3735,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨(R (R Z1230 u84 84) u96 96),(R Z6856 u68 68),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2646,(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R Z5438 u91 91) u96 96)⟩,⟨⟨Z1817,(R Z7728 u108 108),Z1817,Z1817⟩,(R u126 Z2815 126),(R (R Z4957 u78 78) u91 91),(R Z5617 u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5741 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z2159 u10 10),Z3337,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨(R Z995 u28 28),(R (R Z5861 u63 63) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,(R Z2452 u127 127),Z3806,(R (R (R Z5246 u63 63) u96 96) u127 127)⟩,⟨⟨Z1553,(R Z7216 u75 75),Z1553,Z1553⟩,Z2675,(R (R (R Z4586 u63 63) u106 106) u127 127),(R (R Z5465 u91 91) u106 106)⟩,⟨⟨Z1834,(R Z7829 u108 108),Z1834,Z1834⟩,(R Z2873 u127 127),(R (R (R Z4989 u78 78) u96 96) u124 124),(R Z5638 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5665 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1911,(R u57 Z2939 57),(R (R Z5014 u78 78) u106 106)⟩,⟨⟨Z519,(R (R Z5772 u106 106) u124 124),Z519,Z519⟩,Z2245,Z3528,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z6753 u68 68) u75 75),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u121 Z2538 121),Z3873,(R Z5274 u106 106)⟩,⟨⟨Z1720,(R Z7486 u80 80),Z1720,Z1720⟩,Z2719,(R (R (R Z4908 u78 78) u84 84) u96 96),(R (R (R Z5505 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5693,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1984 7),(R u57 Z3022 57),(R Z5036 u78 78)⟩,⟨⟨Z774,(R Z5800 u124 124),Z774,Z774⟩,(R Z2344 u125 125),Z3649,(R Z5180 u84 84)⟩,⟨⟨(R u71 Z1174 71),(R (R Z6804 u68 68) u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2608 u82 82) u122 122),(R (R Z4137 u84 84) u96 96),Z5307⟩,⟨⟨Z1765,Z7586,Z1765,Z1765⟩,(R u62 Z2786 62),(R Z4928 u78 78),(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5714 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z2052,(R (R u62 Z3194 62) u64 64),(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5846 u63 63) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u126 Z2382 126),Z3762,(R Z5219 u91 91)⟩,⟨⟨Z1355,(R (R Z6864 u68 68) u104 104),Z1355,Z1355⟩,Z2662,(R (R (R Z4466 u63 63) u96 96) u127 127),(R Z5445 u91 91)⟩,⟨⟨Z1822,(R Z7792 u108 108),Z1822,Z1822⟩,Z2826,(R (R Z4961 u78 78) u91 91),(R Z5621 u96 96)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5749 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z2189,Z3382,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R u93 Z1054 93),(R Z5866 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2461,Z3827,Z5254⟩,⟨⟨Z1614,(R (R Z7274 u75 75) u108 108),Z1614,Z1614⟩,Z2679,(R (R Z4647 u63 63) u127 127),(R (R Z5470 u91 91) u106 106)⟩,⟨⟨Z1838,(R Z7849 u108 108),Z1838,Z1838⟩,Z2878,(R Z4995 u78 78),(R (R (R Z5642 u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5670 u106 106) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1923,(R u57 Z2945 57),(R (R Z5018 u78 78) u106 106)⟩,⟨⟨Z667,(R (R Z5777 u106 106) u124 124),Z667,Z667⟩,Z2253,Z3545,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6775 u68 68) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2547 121),Z3877,Z5279⟩,⟨⟨Z1729,(R Z7499 u82 82),Z1729,Z1729⟩,Z2744,(R (R Z4913 u78 78) u84 84),(R (R Z5588 u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5700 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1996 7),(R Z3092 u64 64),(R (R (R Z5041 u63 63) u78 78) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5806 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2348,Z3675,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z1195,(R (R Z6814 u68 68) u108 108),Z1195,Z1195⟩,Z2613,(R Z4178 u84 84),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨Z1791,(R (R Z7623 u104 104) u108 108),Z1791,Z1791⟩,(R u62 Z2792 62),(R Z4933 u78 78),(R (R Z5609 u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5722,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,(R u57 Z2091 57),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z974,(R (R (R Z5852 u63 63) u124 124) u127 127),Z974,Z974⟩,Z2402,Z3780,(R (R Z5237 u96 96) u106 106)⟩,⟨⟨(R u93 Z1487 93),(R (R (R Z6874 u68 68) u104 104) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2666,(R (R Z4510 u63 63) u127 127),(R (R Z5454 u91 91) u106 106)⟩,⟨⟨Z1826,(R (R Z7808 u104 104) u108 108),Z1826,Z1826⟩,(R Z2851 u63 63),(R (R (R Z4981 u78 78) u96 96) u106 106),(R Z5628 u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5755 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z2207,Z3422,(R Z5135 u84 84)⟩,⟨⟨(R u93 Z1064 93),(R (R Z5870 u63 63) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2477 u64 64),Z3833,Z5259⟩,⟨⟨(R (R Z1632 u28 28) u64 64),(R Z7379 u108 108),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2683,(R (R Z4691 u63 63) u127 127),(R Z5475 u91 91)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z2904 u64 64),(R (R Z5002 u78 78) u106 106),(R (R Z5648 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5678 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1957,(R u121 Z2956 121),(R Z5024 u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5783 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2295,Z3616,(R Z5172 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6786 u68 68) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2560,(R Z3923 u96 96),Z5294⟩,⟨⟨Z1741,(R (R Z7547 u82 82) u104 104),Z1741,Z1741⟩,(R Z2769 u125 125),(R (R Z4918 u78 78) u84 84),(R Z5593 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5706 u63 63) u127 127),Z194,Z194⟩,(R u71 Z2022 71),(R u62 (R u57 Z3129 57) 62),(R Z5048 u78 78)⟩,⟨⟨Z868,(R (R Z5827 u63 63) u127 127),Z868,Z868⟩,(R u62 Z2358 62),Z3710,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z1207,(R (R Z6835 u68 68) u108 108),Z1207,Z1207⟩,Z2635,(R (R Z4249 u63 63) u127 127),(R (R (R Z5433 u91 91) u96 96) u106 106)⟩,⟨⟨Z1799,(R Z7701 u108 108),Z1799,Z1799⟩,(R u126 Z2807 126),(R (R (R Z4953 u78 78) u91 91) u96 96),(R (R Z5613 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5734,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u121 Z2123 121),Z3321,(R (R Z5099 u84 84) u91 91)⟩,⟨⟨Z982,Z5857,Z982,Z982⟩,Z2434,Z3789,(R Z5242 u96 96)⟩,⟨⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z6879 u68 68) u108 108),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2670,(R Z4554 u106 106),(R Z5458 u91 91)⟩,⟨⟨Z1830,(R (R Z7823 u104 104) u108 108),Z1830,Z1830⟩,Z2857,(R (R Z4985 u78 78) u96 96),(R Z5634 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5759 u106 106) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z2236 u108 108),Z3452,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z1077,Z6407,Z1077,Z1077⟩,(R (R (R Z2502 u80 80) u104 104) u108 108),Z3859,Z5264⟩,⟨⟨(R u65 Z1694 65),(R (R Z7419 u80 80) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2693,(R (R Z4717 u63 63) u127 127),(R Z5488 u91 91)⟩,⟨Z1871,(R Z2925 u104 104),(R Z5006 u78 78),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5661 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1902,(R u57 Z2935 57),(R (R (R Z5011 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z514 u12 12),(R Z5769 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z2241 u75 75),Z3505,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z6529,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R u57 Z2512 57),Z3864,(R Z5270 u106 106)⟩,⟨⟨(R u65 Z1704 65),(R (R Z7481 u80 80) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2716 u84 84) u124 124),(R (R (R Z4730 u63 63) u124 124) u127 127),(R Z5496 u91 91)⟩⟩,⟨⟨⟨Z88,Z5689,Z88,Z88⟩,(R Z1974 u104 104),(R u62 (R u57 Z2971 57) 62),(R Z5030 u78 78)⟩,⟨⟨(R u71 Z751 71),Z5796,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2336,Z3644,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6799 u68 68) u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2589,(R Z4095 u78 78),(R Z5301 u124 124)⟩,⟨⟨(R (R Z1762 u66 66) u106 106),(R Z7583 u104 104),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u62 Z2780 62),(R Z4925 u78 78),(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5711 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z2044,(R u62 Z3191 62),(R (R (R Z5055 u63 63) u78 78) u127 127)⟩,⟨⟨Z940,(R Z5841 u124 124),Z940,Z940⟩,(R u62 Z2367 62),Z3738,(R Z5211 u91 91)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),(R (R Z6858 u68 68) u104 104),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2648,(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R (R Z5442 u63 63) u91 91) u96 96) u127 127)⟩,⟨⟨Z1818,(R Z7729 u108 108),Z1818,Z1818⟩,(R u126 Z2816 126),(R (R Z4958 u78 78) u91 91),(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5742 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z2160 u10 10),Z3351,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z1023,(R (R (R Z5862 u63 63) u124 124) u127 127),Z1023,Z1023⟩,(R Z2453 u127 127),Z3823,Z5247⟩,⟨⟨Z1558,(R Z7241 u75 75),Z1558,Z1558⟩,Z2676,(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R Z5466 u91 91) u106 106)⟩,⟨⟨Z1835,(R (R Z7844 u104 104) u108 108),Z1835,Z1835⟩,(R Z2875 u127 127),(R (R (R (R Z4990 u63 63) u78 78) u96 96) u127 127),(R Z5639 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5666 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1914,(R u57 Z2940 57),(R (R Z5015 u78 78) u106 106)⟩,⟨⟨Z599,(R (R (R Z5773 u63 63) u106 106) u127 127),Z599,Z599⟩,Z2247,Z3530,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6757 u68 68) u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2541 121),Z3874,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z1723,(R Z7490 u82 82),Z1723,Z1723⟩,Z2740,(R (R Z4910 u78 78) u84 84),(R (R (R Z5507 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5695,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1987 7),(R u57 Z3033 57),(R Z5037 u78 78)⟩,⟨⟨(R Z779 u12 12),(R (R Z5801 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z2345 u125 125),Z3656,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u71 Z1175 71),(R Z6807 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2610 u82 82) u122 122),(R Z4154 u84 84),(R Z5308 u124 124)⟩,⟨⟨Z1773,(R Z7613 u104 104),Z1773,Z1773⟩,(R u62 Z2787 62),(R Z4930 u78 78),(R Z5605 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5715 u106 106) u124 124),Z247,Z247⟩,Z2083,(R u126 Z3201 126),(R Z5066 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5847,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u126 Z2388 126),Z3763,(R (R (R Z5221 u63 63) u91 91) u127 127)⟩,⟨⟨Z1358,(R (R Z6865 u68 68) u108 108),Z1358,Z1358⟩,Z2663,(R (R (R Z4467 u63 63) u96 96) u127 127),(R Z5447 u91 91)⟩,⟨⟨Z1823,(R Z7793 u108 108),Z1823,Z1823⟩,Z2828,(R (R (R (R Z4965 u63 63) u78 78) u91 91) u127 127),(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5750 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z2194,Z3385,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127)⟩,⟨⟨Z1056,(R (R Z5867 u63 63) u127 127),Z1056,Z1056⟩,Z2463,Z3828,(R Z5256 u124 124)⟩,⟨⟨Z1620,(R (R (R Z7283 u75 75) u104 104) u108 108),Z1620,Z1620⟩,Z2680,(R (R Z4670 u63 63) u127 127),(R (R (R Z5471 u91 91) u106 106) u124 124)⟩,⟨Z1844,(R Z2900 u64 64),(R Z4996 u78 78),(R Z5643 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1924,(R u57 Z2947 57),(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127)⟩,⟨⟨(R Z675 u10 10),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,Z2254,Z3572,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z6779 u68 68) u80 80) u82 82),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2548 121),Z3878,Z5282⟩,⟨⟨Z1731,(R Z7515 u82 82),Z1731,Z1731⟩,Z2749,(R (R Z4914 u78 78) u84 84),(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5701 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z2016 71),(R (R Z3093 u28 28) u64 64),(R Z5043 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5810 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z2351 62),Z3677,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1197,(R Z6816 u68 68),Z1197,Z1197⟩,Z2619,(R (R Z4182 u84 84) u124 124),(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨Z1793,(R Z7628 u108 108),Z1793,Z1793⟩,(R u126 Z2800 126),(R Z4934 u78 78),(R (R Z5610 u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z5723 u124 124),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,(R u57 Z2093 57),(R u126 Z3304 126),(R (R (R Z5089 u84 84) u91 91) u96 96)⟩,⟨⟨Z976,Z5854,Z976,Z976⟩,Z2428,Z3782,(R Z5238 u96 96)⟩,⟨⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z6875 u68 68) u104 104),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2667,(R (R Z4511 u63 63) u127 127),(R Z5455 u91 91)⟩,⟨⟨Z1827,(R Z7810 u104 104),Z1827,Z1827⟩,Z2852,(R (R Z4982 u78 78) u96 96),(R (R (R Z5631 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z5756 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,Z2213,Z3425,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R u93 Z1067 93),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2479 u64 64),Z3835,Z5261⟩,⟨⟨(R u1 Z1672 1),(R (R Z7398 u80 80) u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2684,(R (R Z4692 u63 63) u127 127),(R Z5478 u91 91)⟩,⟨(R (R Z1868 u68 68) u108 108),Z2905,(R Z5003 u78 78),(R (R (R Z5649 u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5679 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1959,(R u121 Z2961 121),(R Z5025 u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2316,Z3618,(R Z5173 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6788 u68 68) u80 80) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2572,(R (R Z4061 u78 78) u91 91),(R Z5296 u124 124)⟩,⟨⟨Z1744,(R (R Z7548 u82 82) u108 108),Z1744,Z1744⟩,(R Z2770 u125 125),(R (R (R Z4919 u78 78) u84 84) u124 124),(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z2023 71),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5050 u63 63) u78 78) u127 127)⟩,⟨⟨Z877,(R (R Z5834 u63 63) u127 127),Z877,Z877⟩,(R u62 Z2360 62),Z3713,(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z1212,(R Z6837 u68 68),Z1212,Z1212⟩,Z2637,(R (R Z4251 u63 63) u127 127),(R (R Z5434 u91 91) u96 96)⟩,⟨⟨Z1813,(R Z7713 u104 104),Z1813,Z1813⟩,(R u126 Z2809 126),(R (R Z4954 u78 78) u91 91),(R (R Z5614 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5735,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z2126 121),Z3323,(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127)⟩,⟨⟨Z983,(R Z5858 u124 124),Z983,Z983⟩,Z2438,Z3801,(R Z5243 u96 96)⟩,⟨⟨(R u62 Z1515 62),(R (R Z6880 u68 68) u108 108),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2671,(R Z4556 u106 106),(R Z5461 u91 91)⟩,⟨⟨Z1831,(R Z7825 u104 104),Z1831,Z1831⟩,Z2858,(R (R Z4986 u78 78) u96 96),(R Z5635 u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z2237 u75 75) u108 108),Z3456,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z1098,Z6463,Z1098,Z1098⟩,(R (R (R Z2505 u80 80) u104 104) u108 108),Z3860,Z5265⟩,⟨⟨(R u65 Z1695 65),(R (R Z7440 u80 80) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2695,(R (R Z4719 u63 63) u127 127),(R Z5489 u91 91)⟩,⟨Z1879,(R Z2927 u104 104),(R Z5007 u78 78),(R Z5653 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5662 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1903,(R u57 Z2936 57),(R (R Z5012 u78 78) u106 106)⟩,⟨⟨(R Z515 u12 12),(R Z5770 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,Z2243,Z3512,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R Z1126 u94 94),(R Z6615 u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u57 Z2518 57),Z3866,(R Z5271 u106 106)⟩,⟨⟨Z1712,(R (R Z7484 u80 80) u108 108),Z1712,Z1712⟩,(R (R Z2717 u84 84) u124 124),(R (R (R Z4731 u63 63) u124 124) u127 127),(R (R (R Z5498 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5691 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1975,(R u57 Z3020 57),(R Z5032 u78 78)⟩,⟨⟨Z761,Z5797,Z761,Z761⟩,Z2339,Z3645,(R Z5178 u84 84)⟩,⟨⟨(R u71 Z1171 71),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2598,(R (R (R Z4117 u63 63) u78 78) u127 127),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R (R Z1763 u66 66) u106 106),(R Z7584 u108 108),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u62 Z2781 62),(R Z4926 u78 78),(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5712 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z2047,(R u62 Z3192 62),(R (R (R (R Z5056 u63 63) u78 78) u124 124) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5842 u63 63) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u62 Z2368 62),Z3756,(R (R Z5212 u91 91) u106 106)⟩,⟨⟨(R (R Z1234 u84 84) u96 96),(R (R Z6859 u68 68) u108 108),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2660,(R (R Z4432 u96 96) u106 106),(R Z5443 u91 91)⟩,⟨⟨Z1819,(R Z7778 u108 108),Z1819,Z1819⟩,(R u126 Z2818 126),(R (R Z4959 u78 78) u91 91),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5747,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z2161 u10 10),Z3353,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R Z1044 u29 29),(R Z5864 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2454,Z3824,(R Z5248 u106 106)⟩,⟨⟨Z1559,(R (R Z7244 u75 75) u108 108),Z1559,Z1559⟩,Z2677,Z4594,(R (R Z5467 u91 91) u106 106)⟩,⟨⟨Z1836,(R (R Z7845 u104 104) u108 108),Z1836,Z1836⟩,(R Z2876 u127 127),(R (R Z4992 u78 78) u106 106),(R Z5640 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5668 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1919,(R u57 Z2942 57),(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R u93 Z641 93),(R Z5775 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,Z2248,Z3531,(R Z5158 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2542 121),Z3875,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨⟨Z1724,(R Z7494 u82 82),Z1724,Z1724⟩,Z2741,(R (R (R Z4911 u78 78) u84 84) u106 106),(R (R (R (R Z5508 u63 63) u91 91) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5696 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1990 7),(R u121 Z3058 121),(R Z5038 u78 78)⟩,⟨⟨(R Z780 u12 12),Z5804,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2346 u125 125),Z3663,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨Z1182,(R Z6811 u68 68),Z1182,Z1182⟩,(R (R Z2611 u82 82) u122 122),(R Z4162 u84 84),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z1787,(R Z7614 u108 108),Z1787,Z1787⟩,(R u62 Z2789 62),(R Z4931 u78 78),(R (R (R Z5607 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5716 u63 63) u106 106) u127 127),Z267,Z267⟩,(R u57 Z2086 57),(R u126 Z3202 126),(R Z5069 u84 84)⟩,⟨⟨Z971,(R Z5848 u124 124),Z971,Z971⟩,(R (R Z2396 u78 78) u106 106),Z3776,(R Z5235 u96 96)⟩,⟨⟨(R Z1363 u28 28),(R Z6867 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2664,Z4478,(R (R Z5452 u91 91) u124 124)⟩,⟨⟨Z1824,(R Z7798 u104 104),Z1824,Z1824⟩,Z2829,(R (R Z4979 u78 78) u96 96),(R (R (R Z5624 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z2196,Z3388,(R Z5132 u84 84)⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2472,Z3829,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),(R (R Z7288 u75 75) u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2681,(R Z4688 u124 124),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127)⟩,⟨Z1847,(R Z2902 u64 64),(R (R Z5000 u78 78) u124 124),(R Z5644 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5673,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1949,(R u57 Z2948 57),(R Z5022 u78 78)⟩,⟨⟨(R Z678 u10 10),(R Z5780 u106 106),(R Z678 u10 10),(R Z678 u10 10)⟩,Z2256,Z3613,(R Z5165 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6780 u68 68) u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2550 121),Z3879,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z1732,(R (R Z7518 u82 82) u108 108),Z1732,Z1732⟩,(R Z2766 u125 125),(R (R Z4916 u78 78) u84 84),(R Z5591 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5704 u63 63) u127 127),Z164,Z164⟩,(R u71 Z2018 71),(R (R Z3094 u28 28) u64 64),(R Z5044 u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5814 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 Z2354 62),Z3696,(R Z5187 u84 84)⟩,⟨⟨Z1199,(R Z6832 u68 68),Z1199,Z1199⟩,Z2623,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z5431 u91 91) u96 96)⟩,⟨⟨Z1794,(R Z7629 u108 108),Z1794,Z1794⟩,(R u126 Z2803 126),(R (R Z4935 u78 78) u124 124),(R (R Z5611 u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z5729,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R u57 Z2095 57),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5093 u84 84) u91 91)⟩,⟨⟨Z977,(R Z5855 u124 124),Z977,Z977⟩,Z2429,Z3783,(R Z5240 u96 96)⟩,⟨⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z6876 u68 68) u104 104),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2668,(R (R Z4512 u63 63) u127 127),(R Z5456 u91 91)⟩,⟨⟨Z1828,(R Z7813 u108 108),Z1828,Z1828⟩,Z2854,(R (R Z4983 u78 78) u96 96),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5757 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z2226,Z3427,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z1072,(R (R (R Z5872 u63 63) u124 124) u127 127),Z1072,Z1072⟩,(R Z2480 u64 64),Z3854,Z5262⟩,⟨⟨(R u65 Z1689 65),(R (R Z7400 u80 80) u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2685,(R (R Z4707 u63 63) u127 127),(R (R (R Z5480 u63 63) u91 91) u127 127)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z2909,(R Z5004 u78 78),(R (R Z5650 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5683,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R Z1971 u104 104),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z5026 u78 78)⟩,⟨⟨(R u7 Z722 7),(R (R Z5786 u106 106) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2320,Z3619,(R Z5174 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z6789 u68 68) u80 80) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2581,(R Z4079 u78 78),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1750,(R Z7550 u82 82),Z1750,Z1750⟩,Z2772,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),(R (R (R Z5597 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5708 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2035,(R u62 Z3181 62),(R (R Z5052 u78 78) u124 124)⟩,⟨⟨Z880,(R (R (R Z5837 u63 63) u124 124) u127 127),Z880,Z880⟩,(R u62 Z2362 62),Z3716,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨Z1224,(R (R Z6852 u68 68) u108 108),Z1224,Z1224⟩,Z2640,(R Z4350 u91 91),(R (R Z5436 u91 91) u96 96)⟩,⟨⟨Z1814,(R Z7714 u108 108),Z1814,Z1814⟩,(R u126 Z2812 126),(R (R Z4955 u78 78) u91 91),(R (R (R Z5615 u96 96) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5739,(R u71 Z320 71),(R u71 Z320 71)⟩,Z2147,Z3326,(R (R Z5116 u84 84) u96 96)⟩,⟨⟨Z986,(R (R Z5859 u63 63) u127 127),Z986,Z986⟩,Z2440,Z3803,(R Z5244 u96 96)⟩,⟨⟨(R u62 Z1516 62),(R Z6882 u68 68),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2673,(R Z4564 u106 106),(R (R (R Z5463 u63 63) u91 91) u127 127)⟩,⟨⟨Z1832,(R Z7827 u108 108),Z1832,Z1832⟩,Z2864,(R (R Z4987 u78 78) u96 96),(R (R Z5636 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5761 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z2238 u75 75) u108 108),Z3469,(R (R Z5148 u84 84) u106 106)⟩,⟨⟨Z1100,Z6507,Z1100,Z1100⟩,(R (R (R Z2506 u80 80) u104 104) u108 108),Z3861,(R Z5266 u124 124)⟩,⟨⟨(R u65 Z1698 65),(R (R Z7469 u80 80) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2698,(R (R Z4726 u63 63) u127 127),(R Z5491 u91 91)⟩,⟨Z1893,(R Z2928 u104 104),(R Z5008 u78 78),Z5654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5663 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1905,(R u57 Z2938 57),(R (R Z5013 u78 78) u106 106)⟩,⟨⟨(R Z518 u12 12),(R Z5771 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,Z2244,Z3521,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z6647,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u121 Z2535 121),Z3868,(R Z5273 u106 106)⟩,⟨⟨Z1718,(R (R Z7485 u80 80) u108 108),Z1718,Z1718⟩,(R (R Z2718 u84 84) u124 124),(R (R Z4904 u78 78) u84 84),(R (R (R Z5502 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5692 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1976 u104 104),(R u57 Z3021 57),(R (R (R Z5035 u63 63) u78 78) u127 127)⟩,⟨⟨Z772,Z5799,Z772,Z772⟩,(R Z2342 u125 125),Z3647,(R Z5179 u84 84)⟩,⟨⟨(R u71 Z1172 71),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2607 u122 122),(R (R (R Z4118 u63 63) u78 78) u127 127),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R (R Z1764 u66 66) u106 106),Z7585,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u62 Z2783 62),(R (R Z4927 u78 78) u106 106),(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5713 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z2048,(R u62 Z3193 62),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R Z966 u84 84),Z5844,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u126 Z2377 126),Z3760,(R Z5215 u91 91)⟩,⟨⟨(R u57 Z1251 57),(R Z6861 u68 68),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2661,(R Z4456 u96 96),(R (R Z5444 u91 91) u106 106)⟩,⟨⟨Z1820,(R (R Z7787 u104 104) u108 108),Z1820,Z1820⟩,Z2825,(R (R Z4960 u78 78) u91 91),(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5748 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z2162 u10 10),Z3357,(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2459,Z3825,Z5251⟩,⟨⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z7273 u75 75) u104 104),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2678,Z4596,(R (R Z5468 u91 91) u106 106)⟩,⟨⟨Z1837,(R Z7846 u104 104),Z1837,Z1837⟩,(R Z2877 u127 127),(R Z4993 u78 78),(R (R Z5641 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5669 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1920,(R u57 Z2943 57),(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z5776 u106 106),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,Z2250,Z3534,(R Z5162 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6761 u68 68) u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2544 121),Z3876,Z5278⟩,⟨⟨Z1726,(R (R Z7497 u82 82) u108 108),Z1726,Z1726⟩,Z2743,(R (R Z4912 u78 78) u84 84),(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5697 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1993 7),(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z5039 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5805 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2347 u125 125),Z3672,(R Z5184 u84 84)⟩,⟨⟨Z1193,(R (R Z6813 u68 68) u104 104),Z1193,Z1193⟩,(R (R Z2612 u82 82) u122 122),(R Z4170 u84 84),(R Z5310 u124 124)⟩,⟨⟨Z1788,Z7616,Z1788,Z1788⟩,(R u62 Z2790 62),(R Z4932 u78 78),(R (R Z5608 u96 96) u106 106)⟩⟩,⟨⟨⟨Z289,Z5719,Z289,Z289⟩,(R u57 Z2089 57),(R u126 Z3207 126),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z973,(R (R Z5849 u63 63) u127 127),Z973,Z973⟩,Z2401,Z3778,(R Z5236 u96 96)⟩,⟨⟨(R Z1365 u28 28),(R (R Z6870 u68 68) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2665,Z4486,(R (R (R Z5453 u63 63) u91 91) u127 127)⟩,⟨⟨Z1825,(R Z7799 u108 108),Z1825,Z1825⟩,(R Z2849 u63 63),(R (R Z4980 u78 78) u96 96),(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5754 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z2198,Z3390,(R Z5133 u84 84)⟩,⟨⟨(R u93 Z1060 93),(R Z5869 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R Z2475 u64 64),Z3830,(R Z5258 u106 106)⟩,⟨⟨(R (R Z1629 u28 28) u64 64),(R (R Z7289 u75 75) u108 108),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2682,(R (R Z4689 u63 63) u127 127),(R Z5474 u91 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z2903 u64 64),(R (R (R Z5001 u63 63) u78 78) u127 127),(R (R (R Z5646 u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5676,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1950,(R u121 Z2955 121),(R Z5023 u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2259,Z3615,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R (R Z6782 u68 68) u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2551 121),Z3881,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨Z1739,(R Z7520 u82 82),Z1739,Z1739⟩,(R Z2767 u125 125),(R (R Z4917 u78 78) u84 84),(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5705 u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u71 Z2019 71),(R (R Z3097 u28 28) u64 64),(R (R (R Z5046 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R (R (R Z5816 u63 63) u124 124) u127 127),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u62 Z2356 62),Z3708,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1200,(R (R Z6834 u68 68) u104 104),Z1200,Z1200⟩,Z2632,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z5432 u91 91) u96 96)⟩,⟨⟨Z1797,(R Z7669 u108 108),Z1797,Z1797⟩,(R u126 Z2806 126),(R (R (R Z4936 u63 63) u78 78) u127 127),(R (R Z5612 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5732,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z2121 121),Z3318,(R (R Z5096 u84 84) u91 91)⟩,⟨⟨Z980,(R (R Z5856 u63 63) u127 127),Z980,Z980⟩,Z2432,Z3784,(R Z5241 u96 96)⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z6878 u68 68) u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2669,(R (R Z4551 u63 63) u127 127),(R Z5457 u91 91)⟩,⟨⟨Z1829,(R Z7819 u108 108),Z1829,Z1829⟩,Z2855,(R (R Z4984 u78 78) u96 96),(R Z5633 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5758 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,Z2232,Z3428,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨Z1076,(R Z6087 u108 108),Z1076,Z1076⟩,(R (R Z2501 u104 104) u108 108),Z3858,Z5263⟩,⟨⟨(R u65 Z1692 65),(R Z7412 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2686,(R Z4716 u124 124),(R (R (R Z5487 u63 63) u91 91) u127 127)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z2922,(R Z5005 u78 78),(R (R (R Z5651 u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5686 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1972 u104 104),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5028 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2325,Z3620,(R Z5175 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R (R Z6793 u68 68) u82 82),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2582,(R (R Z4081 u78 78) u106 106),Z5299⟩,⟨⟨(R (R Z1760 u66 66) u106 106),(R (R (R Z7557 u82 82) u104 104) u108 108),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u62 Z2774 62),(R (R Z4922 u78 78) u91 91),(R (R Z5598 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5709 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2041,(R u62 Z3182 62),(R (R (R Z5053 u63 63) u78 78) u127 127)⟩,⟨⟨Z926,Z5839,Z926,Z926⟩,(R u62 Z2364 62),Z3733,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z6853 u68 68),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2644,(R (R (R Z4365 u63 63) u91 91) u127 127),(R (R Z5437 u91 91) u96 96)⟩,⟨⟨Z1816,(R (R Z7723 u104 104) u108 108),Z1816,Z1816⟩,(R u126 Z2813 126),(R (R (R Z4956 u78 78) u91 91) u106 106),(R (R (R (R Z5616 u63 63) u96 96) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5740,(R u71 Z321 71),(R u71 Z321 71)⟩,Z2157,Z3335,(R (R (R Z5117 u84 84) u96 96) u106 106)⟩,⟨⟨Z989,(R Z5860 u124 124),Z989,Z989⟩,(R Z2451 u127 127),Z3805,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u62 Z1520 62),(R (R Z7204 u75 75) u82 82),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2674,(R (R Z4582 u106 106) u124 124),(R (R Z5464 u91 91) u106 106)⟩,⟨⟨Z1833,(R Z7828 u108 108),Z1833,Z1833⟩,(R Z2872 u127 127),(R (R Z4988 u78 78) u96 96),(R (R (R Z5637 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,(R (R Z2239 u75 75) u108 108),Z3471,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨Z1102,Z6511,Z1102,Z1102⟩,Z2507,Z3862,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u65 Z1700 65),(R (R Z7470 u80 80) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2704,(R (R Z4727 u63 63) u127 127),(R (R Z5492 u91 91) u124 124)⟩,⟨Z1897,(R Z2929 u104 104),(R Z5009 u78 78),Z5656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16822 ok16822)
