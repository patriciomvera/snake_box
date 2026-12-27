import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38884 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712130743) (lf 891813892027105312) (lf 155653)) (node (lf 8117414155484147122316) (lf 1008906378532012043) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 172627486793754) (lf 954873085050814528) (lf 172627486793754) (lf 172627486793754)) (node (lf 62128917192777) (lf 7010429357724455305228) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1122437) (lf 3227913) (lf 101166210678822) (lf 1122437)) (node (lf 12148056227) (lf 139647305891926) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 1035947767908483158) (lf 106115691421881) (lf 106115691421881)) (node (lf 190221820583962) (lf 7674737324360576057356) (lf 190221820583962) (lf 190221820583962))) (node (node (lf 5436219409) (lf 3424567) (lf 7453367408067613327408) (lf 5436219409)) (node (lf 1351106279510458380) (lf 136351522848812) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 56630151028807) (lf 13557497930) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345490593) (lf 7674737328758622568468) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14563860617) (lf 3416479) (lf 7969930293024530235454) (lf 14563860617)) (node (lf 132504104607889) (lf 1080990366486626406) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698537163) (lf 7969732104954111623176) (lf 14698537163) (lf 14698537163)) (node (lf 130857051963562) (lf 7231844337501482516506) (lf 130857051963562) (lf 130857051963562)))) (node (node (node (lf 1138823) (lf 1941725) (lf 7674737335355692335136) (lf 1138823)) (node (lf 14966595743) (lf 105562176667712) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 1144039662563606592) (lf 12953559227) (lf 12953559227)) (node (lf 132506252353737) (lf 7674539165976971395084) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 80999653353768227677749252) (lf 3178773) (lf 7969903258232626429990) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 1144037459983581280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545760) (lf 9371981937213971415130) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101305051) (lf 7231799298206673846292) (lf 15101305051) (lf 15101305051))) (node (node (lf 10134659219) (lf 3547567) (lf 882809992917844030) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 116560716267578) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035941177349128326) (lf 5460866824533992112136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789603) (lf 828747003898052630) (lf 15369789603) (lf 15369789603))) (node (node (lf 972878685320429704) (lf 1008892087498440732) (lf 8191291225207982391364) (lf 972878685320429704)) (node (lf 103916265447573) (lf 864791189785149494) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724082829) (lf 7010555456314998652936) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584177088541343790) (lf 7674611231267590848538) (lf 13503584177088541343790) (lf 13503584177088541343790)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 828755800930730020) (lf 1409392645)) (node (lf 123705863954589) (lf 981894678989979720) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705591) (lf 8855446071655795523656) (lf 69823216705591) (lf 69823216705591)) (node (lf 119311307530437) (lf 7305658327697637818380) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 253969) (lf 3391773) (lf 7305766430581369323562) (lf 253969)) (node (lf 11879637129) (lf 6863008536317934354460) (lf 11879637129) (lf 11879637129)) (node (lf 15235375299) (lf 108860778528776) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701911) (lf 7453205263087864905748) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 99516339626131) (lf 3457357) (lf 972886383511928902) (lf 99516339626131)) (node (lf 12819243183) (lf 136352865091656) (lf 12819243183) (lf 12819243183)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273252903) (lf 891813891356016662) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 120407194820755) (lf 1008900883591462956) (lf 999907975907491910) (lf 120407194820755)) (node (lf 100617327796375) (lf 1144014369366655030) (lf 100617327796375) (lf 100617327796375)) (node (lf 1695823) (lf 7453340364479616499720) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 855768598575562778) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1105927) (lf 17248952513) (lf 8191264186018032074788) (lf 1105927)) (node (lf 2617548835) (lf 126458065109003) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 1117024662674341964) (lf 140200551866551) (lf 140200551866551)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753))) (node (node (lf 1433735) (lf 3309863) (lf 7969930282029413957674) (lf 1433735)) (node (lf 10994520702000933650442) (lf 1080980469271363612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125907571875973) (lf 104463939911706) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144036915530023070) (lf 909828289731313684) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 1071978769453793374) (lf 10256777031044682629126)) (node (lf 91882494649641645491191824) (lf 16644472918) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 972891882211819716) (lf 6272586614173472079880) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129454243913) (lf 7674737329858134196246) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 88521223397517) (lf 126455917625355) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 1026926280639512634) (lf 136902151184567) (lf 136902151184567)) (node (lf 13893198023) (lf 891787499989942280) (lf 13893198023) (lf 13893198023)) (node (lf 141303419117745) (lf 936833391868379162) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 155659) (lf 1144050661371723958) (lf 999900283084193824) (lf 155659)) (node (lf 2214846487) (lf 136351656796214) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 9371846814931498893376) (lf 105016045559963) (lf 105016045559963)) (node (lf 101553901350691461298454544) (lf 666609717644263436) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 1646729) (lf 3178765) (lf 7969849215037097885734) (lf 1646729)) (node (lf 12148121765) (lf 125358956404826) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389089) (lf 1080987063388209238) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610379350219) (lf 8781541968785162420236) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 14026940557) (lf 3440955) (lf 7969885249331675054128) (lf 14026940557)) (node (lf 97318390292621) (lf 1026932876769853484) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687883331) (lf 122058542137406) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709622460577) (lf 8781541973183208931348) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14563942549) (lf 3506559) (lf 972881980096708670) (lf 14563942549)) (node (lf 12148170915) (lf 7379535399074901999670) (lf 12148170915) (lf 12148170915)) (node (lf 44535388921925) (lf 7305658325498614562824) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 7969714100451206758426) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1204363) (lf 2089087) (lf 7674755349754201849888) (lf 1204363)) (node (lf 12819095703) (lf 1008911876090232843) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1026932878648901704) (lf 12953559221) (lf 12953559221)) (node (lf 8855446076609906966728) (lf 8781343810401557757964) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 112709673787525) (lf 3326229) (lf 8191327237512327004198) (lf 112709673787525)) (node (lf 11745419427) (lf 139653278580747) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 136354744500320) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 828747003763834900) (lf 15101305045) (lf 15101305045))) (node (node (lf 10403111059) (lf 3162439) (lf 972881985465417790) (lf 10403111059)) (node (lf 3288719403) (lf 116561118920768) (lf 3288719403) (lf 3288719403)) (node (lf 57729259987013) (lf 828739306377019400) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859779) (lf 8191048005539336503318) (lf 1859779) (lf 1859779))) (node (node (lf 32437673615379) (lf 136349911965724) (lf 8781623064364780814404) (lf 32437673615379)) (node (lf 846777897163571348) (lf 8486367065097252634678) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 130306155323589) (lf 792708308187611144) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 8191147086930162090010) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 4630683653) (lf 1153061708850118846) (lf 936849888569327652) (lf 4630683653)) (node (lf 10805813393) (lf 1035937872303685643) (lf 10805813393) (lf 10805813393)) (node (lf 96114251522628260181950494) (lf 136354744303688) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510330671253) (lf 828755799320117260) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 647179) (lf 3178785) (lf 855777394668585002) (lf 647179)) (node (lf 12416491657) (lf 9371765730346996776988) (lf 12416491657) (lf 12416491657)) (node (lf 11953832472922519257092) (lf 84671790792716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025195727) (lf 7453223277486374420500) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 12147990677) (lf 3178833) (lf 936859785516154954) (lf 12147990677)) (node (lf 16040452267) (lf 14228553814) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874249) (lf 8191020976244990836744) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 999900282413105174) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 8043492070650799079562) (lf 1144008871808172043) (lf 8191291228506517274698) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 1035953270835429430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449747535) (lf 855758702970912776) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 882790196339834906) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 581639) (lf 3187075) (lf 936838889426518052) (lf 581639)) (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 16644735062) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272277) (lf 909828289194442764) (lf 15101272277) (lf 15101272277))) (node (node (lf 1695919) (lf 3244331) (lf 909828291610361904) (lf 1695919)) (node (lf 11611234467) (lf 136349911531548) (lf 11611234467) (lf 11611234467)) (node (lf 125908377182341) (lf 122056126218266) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 1071957876316946452) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 12282159251) (lf 3342697) (lf 7674728344649111994430) (lf 12282159251)) (node (lf 132503030849709) (lf 1035947773143072858) (lf 132503030849709) (lf 132503030849709)) (node (lf 972891882211819656) (lf 7305604282303086018568) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040960203) (lf 8781541974282720559126) (lf 16040960203) (lf 16040960203))) (node (node (lf 103914386186389) (lf 16644472971) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 8855337977568157040698) (lf 12953526453) (lf 12953526453)) (node (lf 16040714439) (lf 8191264170624869285896) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107209818288) (lf 7453223284083444187168) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 548883) (lf 140754200477912) (lf 7453340377673756033056) (lf 548883)) (node (lf 4228112411) (lf 900822189115768890) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 136353670496320) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709085573321) (lf 6125012663782550487052) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 352267) (lf 3293453) (lf 7969876236634862157862) (lf 352267)) (node (lf 15369412773) (lf 1144034161448697946) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744801) (lf 16644866134) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245066907) (lf 909804097522712588) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11879587985) (lf 3211583) (lf 7969903263730184568880) (lf 11879587985)) (node (lf 103915728511141) (lf 136350985273388) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 122059079008326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8302034753247350751392) (lf 909808495569223700) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 12416458889) (lf 126452897726475) (lf 7674737355146901635140) (lf 12416458889)) (node (lf 12282388627) (lf 8043618185729653817398) (lf 12282388627) (lf 12282388627)) (node (lf 1495239061920104516) (lf 747672311913824264) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 7010510430214329516058) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 210015244501054) (lf 8781559994178788212768) (lf 1597587)) (node (lf 1318945) (lf 136352327852096) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 1144030867007455304) (lf 12685058205) (lf 12685058205)) (node (lf 8855446076609906933904) (lf 7305631306099873546252) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 112711552835717) (lf 3277079) (lf 828759099868315690) (lf 112711552835717)) (node (lf 15503581351) (lf 136354877718539) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 9372026976508780085344) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 7453178241490100633620) (lf 14832803997) (lf 14832803997))) (node (node (lf 14161240211) (lf 3293511) (lf 909834889216999492) (lf 14161240211)) (node (lf 3154468903) (lf 136352328220736) (lf 3154468903) (lf 3154468903)) (node (lf 44535120453641) (lf 7969624018563054534664) (lf 44535120453641) (lf 44535120453641)) (node (lf 129757741859012) (lf 7453223278585886048278) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 85232590957989897410068490) (lf 837764092583575563) (lf 8191264204709729747014) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 1026930678417653814) (lf 1499191) (lf 1499191)) (node (lf 121509793800333) (lf 909828288926007304) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 909828290133966874) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 11074084997) (lf 17249067257) (lf 7453367401470543560740) (lf 11074084997)) (node (lf 123705863938193) (lf 1035940073541779532) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117051) (lf 9372026963314640552008) (lf 140200686117051) (lf 140200686117051)) (node (lf 990909030104334484) (lf 7969759128750899150860) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1187975) (lf 3293473) (lf 7674737340853250474026) (lf 1187975)) (node (lf 96768164659336) (lf 1116998271173656604) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907571876035) (lf 104463000387596) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202833862815) (lf 7453250299084138692628) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 14295670933) (lf 3391835) (lf 1071967774337515594) (lf 14295670933)) (node (lf 1450033) (lf 126458065748070) (lf 1450033) (lf 1450033)) (node (lf 110514274869385) (lf 828744803935240200) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 7453340372176197894166) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1286173) (lf 109963243479112) (lf 8781623067663315697738) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8855473083357955145782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138960) (lf 891797395594592282) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1630343) (lf 3252619) (lf 7453250308979743342630) (lf 1630343)) (node (lf 12013887651) (lf 123154631229526) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751483038) (lf 1035951073825439840) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904298930377) (lf 1071957875780075532) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 2214731789) (lf 3391789) (lf 101166881767472) (lf 2214731789)) (node (lf 12550758563) (lf 9371954881531346681884) (lf 12550758563) (lf 12550758563)) (node (lf 8412670170696942895236) (lf 111061680865316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401054597152) (lf 8191210134026410508308) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10805764245) (lf 3342703) (lf 7674737351848366751806) (lf 10805764245)) (node (lf 12953460909) (lf 125359359426656) (lf 12953460909) (lf 12953460909)) (node (lf 12175202411205714526218) (lf 693629116385280008) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 8781559988681230073878) (lf 16040878283) (lf 16040878283))) (node (node (lf 103914654638221) (lf 864791188308672523) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 136353670447162) (lf 16711622837) (lf 16711622837)) (node (lf 53331750412365) (lf 8191291192222633558024) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 7453250305681208459296) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 1138821) (lf 140754200232120) (lf 855771897110446112) (lf 1138821)) (node (lf 6375858207) (lf 136351925231674) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 8486511185782886891584) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 132505178579145) (lf 7010456379322219577356) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 1400971) (lf 3244303) (lf 8191246172719034187814) (lf 1400971)) (node (lf 125906229436549) (lf 1080987063388209163) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 8486511200076538052698) (lf 141300197695665) (lf 141300197695665)) (node (lf 999920078253867162) (lf 972854492306014220) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1204243) (lf 3350935) (lf 7969930285327948841008) (lf 1204243)) (node (lf 103915460010125) (lf 1008906384169500726) (lf 103915460010125) (lf 103915460010125)) (node (lf 927851487757353094) (lf 118761215164496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9445746396616225063072) (lf 972858890352525332) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 828750302433935496) (lf 900805696441352220) (lf 8781541999571487998020) (lf 828750302433935496)) (node (lf 103915996995749) (lf 1116994974383554614) (lf 103915996995749) (lf 103915996995749)) (node (lf 1495239061920055308) (lf 7453250292487068925960) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 828755800259641370) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 872488965) (lf 141304358953151) (lf 999887085186564128) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 918844280247222283) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 8265123239698251857992) (lf 35738356244535) (lf 35738356244535)) (node (lf 14295916691) (lf 828752500785184780) (lf 14295916691) (lf 14295916691))) (node (node (lf 7527046280383705464964) (lf 3244315) (lf 909828291207708714) (lf 7527046280383705464964)) (node (lf 11879637157) (lf 1144046255204073483) (lf 11879637157) (lf 11879637157)) (node (lf 13624729795) (lf 1144046262049292400) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 828750302298767380) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1243008891726479364) (lf 3260747) (lf 107764488405060) (lf 1243008891726479364)) (node (lf 7449468967) (lf 1008916279774150728) (lf 7449468967) (lf 7449468967)) (node (lf 48933703852101) (lf 5903624711100845686792) (lf 48933703852101) (lf 48933703852101)) (node (lf 129757741613220) (lf 7305676347593705472022) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 102814874558611) (lf 94567060389932) (lf 936857581124190278) (lf 102814874558611)) (node (lf 105015777091735) (lf 1035944474742407222) (lf 105015777091735) (lf 105015777091735)) (node (lf 8707800064226900869260) (lf 101164197412872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1071957876719599642) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221601413) (lf 17249018097) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 15101075617) (lf 14228185174) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117039) (lf 1117015866581188684) (lf 140200686117039) (lf 140200686117039)) (node (lf 48934106488855) (lf 828759097855049740) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1302667) (lf 3162407) (lf 7969903260431649685546) (lf 1302667)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 122055186694156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926708908190) (lf 7453277320681902964756) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 117110136283269) (lf 3318163) (lf 1071971072872398928) (lf 117110136283269)) (node (lf 62125695672337) (lf 119858847760470) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311039013061) (lf 7969669054559328321544) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071983720075411622) (lf 7305793441184017317910) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 18143888187405) (lf 12080300043) (lf 999913473465630800) (lf 18143888187405)) (node (lf 12416639157) (lf 7527136375461634375738) (lf 12416639157) (lf 12416639157)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (node (lf 141303419363537) (lf 909811794104107034) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 1315075282931302404) (lf 131948912230411) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 35738356162593) (lf 139653279285374) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454554312) (lf 855760901994168332) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 3288473609) (lf 3178801) (lf 7969849220534656024624) (lf 3288473609)) (node (lf 26941055131661) (lf 1144050655263965212) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435608825923) (lf 111062486171696) (lf 43435608825923) (lf 43435608825923)) (node (lf 141302345490649) (lf 7674728321559367811092) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10805764233) (lf 3252619) (lf 8781541996272953114686) (lf 10805764233)) (node (lf 132503030833297) (lf 1144037462735044704) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410282221763) (lf 7453205256490795139080) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248842) (lf 8781623039076013375510) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6936696433977169445004) (lf 100064886964278) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711688377) (lf 136354744188986) (lf 16711688377) (lf 16711688377)) (node (lf 62128917192783) (lf 8781623031379431981064) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7674638256163890004000) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 286725) (lf 17114783975) (lf 909828290536620064) (lf 286725)) (node (lf 8117414157133615890572) (lf 1008906381418037302) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814563866) (lf 900825484362317888) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53331750363153) (lf 7305577262904345001996) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 13490004101) (lf 3260681) (lf 1071957877524906022) (lf 13490004101)) (node (lf 15369281699) (lf 1008926172358901850) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421873) (lf 1080983764853276758) (lf 106115691421873) (lf 106115691421873)) (node (lf 1558297154224209946) (lf 7969885229540465754124) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 9731940489) (lf 3473719) (lf 7969876242132420296752) (lf 9731940489)) (node (lf 1351104630041640972) (lf 1116994973712465964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 56630687899719) (lf 14899675230) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 7969885233938512265236) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14564139159) (lf 3359103) (lf 8191291221909447508030) (lf 14564139159)) (node (lf 8855301943827497320592) (lf 136354878357606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698504387) (lf 738665112659066888) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 7305631313796454940698) (lf 1974509) (lf 1974509)))) (node (node (node (lf 1204359) (lf 1941693) (lf 7969885240535582031904) (lf 1204359)) (node (lf 10671579287) (lf 105558888153099) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 8855473088855513284672) (lf 12685107381) (lf 12685107381)) (node (lf 123709085524113) (lf 7969687071156861091852) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 81000833945388945089052676) (lf 3195157) (lf 8191264187117543702566) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 126459138850827) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595480224) (lf 9372026973210245202010) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14832853205) (lf 7305586274501646270484) (lf 14832853205) (lf 14832853205))) (node (node (lf 10403094675) (lf 3195205) (lf 891817192172601406) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 1008908583192756282) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 7010456384819777716246) (lf 1892579) (lf 1892579))) (node (node (lf 972878685320413320) (lf 1035913685262712860) (lf 936856481612562500) (lf 972878685320413320)) (node (lf 101716973625493) (lf 8043645207327418089526) (lf 101716973625493) (lf 101716973625493)) (node (lf 121509793849541) (lf 7305703361494888349704) (lf 121509793849541) (lf 121509793849541)) (node (lf 110621361578709332299202606) (lf 8191120065332397817882) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 2483134469) (lf 140204310257855) (lf 7453250307880231714852) (lf 2483134469)) (node (lf 12953329823) (lf 1008916276754251848) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 1117015866312753224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 119311307530389) (lf 7453232280287582666764) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 385041) (lf 3473693) (lf 7453340383171314171946) (lf 385041)) (node (lf 12416508041) (lf 7084369465202851627036) (lf 12416508041) (lf 12416508041)) (node (lf 8338874188302428700867) (lf 111059801817096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701903) (lf 7674566191972782178324) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 117108525670547) (lf 3490125) (lf 999907981276201030) (lf 117108525670547)) (node (lf 16040468655) (lf 1144024268595511368) (lf 16040468655) (lf 16040468655)) (node (lf 57729259970569) (lf 7453151213295266594824) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 909828289865531414) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 120409073901723) (lf 1008900880973791243) (lf 8781650087062056714310) (lf 120409073901723)) (node (lf 105015642742935) (lf 9371927874227233570870) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436465227) (lf 7674701293364533772296) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 7305793443383040573466) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 73735) (lf 17248821441) (lf 909817291662245924) (lf 73735)) (node (lf 2885984291) (lf 16644735111) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 9372026965513663807564) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287348809) (lf 855785093665898508) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1695879) (lf 3326247) (lf 972870984980430890) (lf 1695879)) (node (lf 102816082665643) (lf 136353670201372) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 108861986488346) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 936849887495585812) (lf 1843297) (lf 1843297))) (node (node (lf 10256777044239291965446) (lf 3514795) (lf 130854232637544) (lf 10256777044239291965446)) (node (lf 11216124835161333678096) (lf 139650057355350) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7969930299079227113608) (lf 6493947543058389352456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551800392) (lf 7969885235038023893014) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 103914654638235) (lf 131953475846155) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 8486367067296275890234) (lf 1515703) (lf 1515703)) (node (lf 14966972619) (lf 8781541966586139164680) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837136) (lf 8191327230915257237530) (lf 1153054011731837136) (lf 1153054011731837136))))) (node (node (node (node (lf 286731) (lf 141303956299993) (lf 101165808025632) (lf 286731)) (node (lf 4228128799) (lf 1144014369366392843) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648939) (lf 1117004870659440704) (lf 103916399648939) (lf 103916399648939)) (node (lf 114912858317001) (lf 7305586270103599759372) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 1138699) (lf 3195149) (lf 855775195645329446) (lf 1138699)) (node (lf 11611185285) (lf 1035947767908483083) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744825) (lf 136354475016278) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610379350171) (lf 7674755338759085572108) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 10805715081) (lf 3473723) (lf 8191246178216592326704) (lf 10805715081)) (node (lf 103915460059301) (lf 8855355984270085161004) (lf 103915460059301) (lf 103915460059301)) (node (lf 56630687948871) (lf 12751536190) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345441441) (lf 7674755343157132083220) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 12416360585) (lf 3539327) (lf 999903577860980798) (lf 12416360585)) (node (lf 12148170899) (lf 7527109351664846848054) (lf 12148170899) (lf 12148170899)) (node (lf 44535388921869) (lf 7453232278088559411208) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 7305649328194964455450) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335435) (lf 69826438225983) (lf 7969903254934091546656) (lf 1335435)) (node (lf 14966579351) (lf 1035933476472012864) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 1117004871196311624) (lf 12953559213) (lf 12953559213)) (node (lf 8265082710607389065360) (lf 828750301761896460) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 112710479126669) (lf 3162391) (lf 972868785957175334) (lf 112710479126669)) (node (lf 12282290339) (lf 1080990363466727526) (lf 12282290339) (lf 12282290339)) (node (lf 4765294659) (lf 8855473106447699329120) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 7010456383720266088468) (lf 15101305037) (lf 15101305037))) (node (node (lf 12013723795) (lf 3211591) (lf 999903583229689918) (lf 12013723795)) (node (lf 3288719399) (lf 105565196566592) (lf 3288719399) (lf 3288719399)) (node (lf 40136939708425) (lf 7010393326728413020168) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859747) (lf 828750302432985110) (lf 1859747) (lf 1859747))) (node (node (lf 85231410240267290920763402) (lf 1144000076588236828) (lf 999906876395864132) (lf 85231410240267290920763402)) (node (lf 828761849185206420) (lf 1116998272918487094) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912724033677) (lf 855785093397463048) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 855785094605422618) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630814725) (lf 1153061708849987774) (lf 999900283352629284) (lf 4630814725)) (node (lf 12953329821) (lf 136352864723016) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405495) (lf 1144039663100477512) (lf 106115691405495) (lf 106115691405495)) (node (lf 990910679573217476) (lf 7010528436916257636364) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 647199) (lf 3211553) (lf 7453367404769078444074) (lf 647199)) (node (lf 12416589961) (lf 7084387479601361141788) (lf 12416589961) (lf 12416589961)) (node (lf 1459208065542299652) (lf 87970325725196) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 140202833862875) (lf 7305658332095684329492) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 14295474325) (lf 3342673) (lf 972888582535184458) (lf 14295474325)) (node (lf 12819226791) (lf 119860995981402) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745161) (lf 666607518621007880) (lf 57730333745161) (lf 57730333745161)) (node (lf 127008828350631) (lf 101165136936982) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 8043618172539944263818) (lf 100067638165515) (lf 936859780147445834) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 1080989267109216310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5302214727) (lf 8781505937789120135176) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 7453376403172240179226) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1122439) (lf 3195139) (lf 8191327236412815376420) (lf 1122439)) (node (lf 12013838499) (lf 119856096297046) (lf 12013838499) (lf 12013838499)) (node (lf 7084410014100092207262) (lf 1008926177526284378) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136903762026697) (lf 936849886958714892) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 7600842271574581133446) (lf 3260715) (lf 936849889374634032) (lf 7600842271574581133446)) (node (lf 12550774955) (lf 1144000075715493916) (lf 12550774955) (lf 12550774955)) (node (lf 8412670172896167502018) (lf 96767761055776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332287299617) (lf 7231979442191768993812) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 12282224791) (lf 3244399) (lf 7969876249829001691198) (lf 12282224791)) (node (lf 12953460911) (lf 1080983769416859738) (lf 12953460911) (lf 12953460911)) (node (lf 972891882211803272) (lf 7453178234893030866952) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040960171) (lf 7674755344256643710998) (lf 16040960171) (lf 16040960171))) (node (node (lf 103914386186381) (lf 139650057429118) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 9371846811632964010042) (lf 12953526453) (lf 12953526453)) (node (lf 16040845519) (lf 909801898499457032) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731607728) (lf 7453232291282698944544) (lf 1153054011731607728) (lf 1153054011731607728))))) (node (node (node (node (lf 548899) (lf 140754200477880) (lf 7674701306558673305632) (lf 548899)) (node (lf 6375596059) (lf 102260353220619) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1144030866470584384) (lf 105015911211163) (lf 105015911211163)) (node (lf 132505178595529) (lf 6272586616372495335436) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 614411) (lf 3326221) (lf 7453376409769309945894) (lf 614411)) (node (lf 15369281669) (lf 125359358738443) (lf 15369281669) (lf 15369281669)) (node (lf 106115557171377) (lf 1144040757645852758) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245001371) (lf 8781559983183671934988) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 14027071633) (lf 3244351) (lf 8191264192615101841456) (lf 14027071633)) (node (lf 97318390243469) (lf 136354744074284) (lf 97318390243469) (lf 97318390243469)) (node (lf 113812943986883) (lf 13288407110) (lf 113812943986883) (lf 113812943986883)) (node (lf 9445746397716005191840) (lf 8781559987581718446100) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 14563942537) (lf 131950455947275) (lf 7969885260326791331908) (lf 14563942537)) (node (lf 12550824099) (lf 8264979114614571089974) (lf 12550824099) (lf 12550824099)) (node (lf 12248998395249496195084) (lf 6494019600652427411464) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676909) (lf 7305658335394219212826) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 936836690403262496) (lf 1597603)) (node (lf 53330676293661) (lf 1144019867529101376) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 981894675970048072) (lf 12684992669) (lf 12684992669)) (node (lf 8855446076609772716176) (lf 7453205258689818394636) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 112711552966797) (lf 3293463) (lf 7305703380186586021930) (lf 112711552966797)) (node (lf 15503646887) (lf 1144040758250029158) (lf 15503646887) (lf 15503646887)) (node (lf 13624713411) (lf 1144050659827368032) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 7674539170375017906196) (lf 14832738461) (lf 14832738461))) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 936856486981271620) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 918844287226576968) (lf 4228243499) (lf 4228243499)) (node (lf 57730333745223) (lf 630578721601978376) (lf 57730333745223) (lf 57730333745223)) (node (lf 129757741858980) (lf 7305658333195195957270) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 87421711769747) (lf 864785690750451723) (lf 909835983359918150) (lf 87421711769747)) (node (lf 34638307581975) (lf 8855337975369133785142) (lf 34638307581975) (lf 34638307581975)) (node (lf 130305886822541) (lf 936849886690279432) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 936849887898239002) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 13221568645) (lf 17249067249) (lf 7453376408669798318116) (lf 13221568645)) (node (lf 123708011454621) (lf 1035940071326973963) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691372719) (lf 125358554316876) (lf 106115691372719) (lf 106115691372719)) (node (lf 990910679573102740) (lf 8191120057635816423436) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 1302673) (lf 3195173) (lf 891806191687614506) (lf 1302673)) (node (lf 101166211170440) (lf 9371810766343270563868) (lf 101166211170440) (lf 101166211170440)) (node (lf 117111747289283) (lf 108861046964236) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612367) (lf 828759098391920660) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 99516339626117) (lf 3473755) (lf 972891881070067792) (lf 99516339626117)) (node (lf 62126769446959) (lf 131955623886960) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311039013063) (lf 7305586267904576503816) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805189808295) (lf 7969849206241004863510) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 18143888236565) (lf 112162266251275) (lf 8191327260602071187536) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449731143) (lf 7969876220142187741192) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138928) (lf 7674755346455666966554) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1122313) (lf 3260675) (lf 7453277330577507614758) (lf 1122313)) (node (lf 15235113123) (lf 126452897726550) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588483047582) (lf 136354475966560) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101272265) (lf 7305766414088694906892) (lf 15101272265) (lf 15101272265))) (node (node (lf 3288473613) (lf 3457325) (lf 1071957878195994672) (lf 3288473613)) (node (lf 6862972516324592599178) (lf 1035953269090598940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412670172895966150788) (lf 12349390886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212121) (lf 855765300040679444) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10134659209) (lf 3375473) (lf 7969885257028256448574) (lf 10134659209)) (node (lf 11879686289) (lf 1035951071677956192) (lf 11879686289) (lf 11879686289)) (node (lf 12175256455500754599946) (lf 6493974564656153624584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878251) (lf 7969930271034297679894) (lf 16040878251) (lf 16040878251))) (node (node (lf 121506840682637) (lf 900819990092513334) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 1144030866067931194) (lf 16711622837) (lf 16711622837)) (node (lf 62127843434573) (lf 936823496263729160) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 828759099197227040) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 1204357) (lf 2105581) (lf 7453367399271520305184) (lf 1204357)) (node (lf 10805829787) (lf 1144016568389681163) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 9371954901322555981888) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 132506252353741) (lf 7231817308207136849932) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1663115) (lf 3260687) (lf 891803992664358950) (lf 1663115)) (node (lf 8412526040113556504708) (lf 136354475335776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 8855446081551400173658) (lf 141300197630113) (lf 141300197630113)) (node (lf 999920078253801626) (lf 8781623033578455236620) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1543675923) (lf 3408193) (lf 8191327243009885143088) (lf 1543675923)) (node (lf 130303739076749) (lf 125356540854326) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486430125394151096454) (lf 13959495760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 999880488116797460) (lf 15504023779) (lf 15504023779))) (node (node (lf 972865490509791368) (lf 116558702632988) (lf 7674755369545411149892) (lf 972865490509791368)) (node (lf 103915996995733) (lf 7379562420672666271798) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912724082885) (lf 7969759126551875895304) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 7010528444612839030810) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 1409359877) (lf 141304358887647) (lf 1071944679627227168) (lf 1409359877)) (node (lf 10625756967207516225552) (lf 116561655423048) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823350956091) (lf 8855419050058031251528) (lf 69823350956091) (lf 69823350956091)) (node (lf 14698569923) (lf 7453223273088327909388) (lf 14698569923) (lf 14698569923))) (node (node (lf 7527046286980976582794) (lf 3277083) (lf 936849888971980842) (lf 7527046286980976582794)) (node (lf 12416508069) (lf 810742501396021276) (lf 12416508069) (lf 12416508069)) (node (lf 14161600707) (lf 139654621593726) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034767) (lf 7010483405318030360596) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10537312403) (lf 3342667) (lf 1071964475802632260) (lf 10537312403)) (node (lf 7449600047) (lf 125357748813896) (lf 7449600047) (lf 7449600047)) (node (lf 57729796874309) (lf 6124985639985762959368) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 7453250300183650320406) (lf 1892455) (lf 1892455))) (node (node (lf 120407060603027) (lf 94563771711499) (lf 8191327255104513048646) (lf 120407060603027)) (node (lf 135802505339063) (lf 136353670414390) (lf 135802505339063) (lf 135802505339063)) (node (lf 8707854109071898132620) (lf 1071957875511640072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 7305766421785276301338) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074183301) (lf 17249018081) (lf 891802893152731172) (lf 11074183301)) (node (lf 123708011454609) (lf 14228217942) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 9371954907919625748556) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232641372183) (lf 7010555458514021908492) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1433739) (lf 3211559) (lf 8191264189316566958122) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 1117002669220233244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840344261) (lf 111060741341206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621479582) (lf 792714905257377812) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 999917876880851032) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 123157382692950) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912455598217) (lf 8191029983444245594120) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108012517094375590) (lf 7453367393773962166294) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1279039888305635340) (lf 123157383045216) (lf 999917871512141912) (lf 1279039888305635340)) (node (lf 136901614297269) (lf 954868686601584698) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363505) (lf 8781559990880253329434) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 936849888703545382) (lf 1188989884648439812)) (node (lf 1315075282931302404) (lf 16644104278) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 175926223028272) (lf 136354878619750) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794139) (lf 7305793435686459179020) (lf 1794139) (lf 1794139))) (node (node (lf 5435957257) (lf 3211569) (lf 8191210149419573297200) (lf 5435957257)) (node (lf 24741897609229) (lf 900818893063913516) (lf 24741897609229) (lf 24741897609229)) (node (lf 47833655337027) (lf 114361021104176) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025179297) (lf 7969876226739257507860) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12416458903) (lf 3449251) (lf 7674755366246876266558) (lf 12416458903)) (node (lf 12953460881) (lf 126459139489894) (lf 12953460881) (lf 12953460881)) (node (lf 13758980291) (lf 7969714090555602108424) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 6272613645666841002010) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 8117288054694580748428) (lf 981884780365135883) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2039993) (lf 1144039662160953402) (lf 2039993) (lf 2039993)) (node (lf 53331750395977) (lf 999873891047030792) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 792721502327144480) (lf 135255098540210) (lf 135255098540210)))))) (node (node (node (node (node (lf 548869) (lf 17114783927) (lf 936849888300892192) (lf 548869)) (node (lf 1302559) (lf 1035927978913873974) (lf 1302559) (lf 1302559)) (node (lf 172627285327898) (lf 8043681241621995257920) (lf 172627285327898) (lf 172627285327898)) (node (lf 101553901283135817486237712) (lf 7453151215494289850380) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 1187977) (lf 3293449) (lf 7305766428382346068006) (lf 1187977)) (node (lf 125905692565667) (lf 1008926169741606923) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 136354072313942) (lf 106115691421857) (lf 106115691421857)) (node (lf 190221619118106) (lf 8191246158425383026700) (lf 190221619118106) (lf 190221619118106))) (node (node (lf 10805715085) (lf 3359035) (lf 7453376415266868084784) (lf 10805715085)) (node (lf 97318390292645) (lf 1116998272247398444) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834057990211) (lf 111063425695806) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890896033) (lf 8191246162823429537812) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10805747849) (lf 3383707) (lf 936853183077679166) (lf 10805747849)) (node (lf 12282405043) (lf 136355549446256) (lf 12282405043) (lf 12282405043)) (node (lf 8043708269824413548682) (lf 6494001586253917896712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941733) (lf 7453205266386399789082) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1335431) (lf 1810621) (lf 8191246169420499304480) (lf 1335431)) (node (lf 12819095707) (lf 981890277923356683) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 9371981922920320254016) (lf 12685107373) (lf 12685107373)) (node (lf 132505178546321) (lf 8191048000041778364428) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 81000834017446539126980612) (lf 3227925) (lf 8191291208715307974694) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 16644866183) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933327044768) (lf 1144050659424714842) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14832853197) (lf 7453160227091591118868) (lf 14832853197) (lf 14832853197))) (node (node (lf 12013707411) (lf 3227973) (lf 909831590682116158) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 136351925567546) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 5903588682303826657288) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 7305604289999667413014) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269787) (lf 1035913683047514123) (lf 8191327254005001420868) (lf 1269787)) (node (lf 103915996881045) (lf 8265006136212335362102) (lf 103915996881045) (lf 103915996881045)) (node (lf 112713566560397) (lf 7453277314084833198088) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 828759098794573850) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630618117) (lf 140203773386943) (lf 828759099465662500) (lf 4630618117)) (node (lf 15100813471) (lf 125357748445256) (lf 15100813471) (lf 15100813471)) (node (lf 96114251527134608856825886) (lf 9371954905720602493000) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 121510599237829) (lf 747674510937079820) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 647185) (lf 3490077) (lf 7969849217236121141290) (lf 647185)) (node (lf 12416589989) (lf 1026920781068025884) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 114358336749576) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 7969714097152671875092) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 117110136283283) (lf 3539277) (lf 108864000032838) (lf 117110136283283)) (node (lf 11745452199) (lf 1080976072835465292) (lf 11745452199) (lf 11745452199)) (node (lf 57730333810761) (lf 7674512142180183867400) (lf 57730333810761) (lf 57730333810761)) (node (lf 13208364209916567142438) (lf 936849887629803542) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 120409073868947) (lf 1035922481355735084) (lf 1071965570348154950) (lf 120409073868947)) (node (lf 135802505322663) (lf 8486511180285328752694) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436465223) (lf 7969849198544423469064) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 7674728324857902694426) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 188423) (lf 9482770504547611443392) (lf 8781559996377811468324) (lf 188423)) (node (lf 2886000675) (lf 16644734987) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 119860995244118) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709622493385) (lf 882806691430170636) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1433759) (lf 3162411) (lf 882806693846089776) (lf 1433759)) (node (lf 11745468587) (lf 981870486714236956) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 111061009776666) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 972878684514615316) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 84023517546408279781031942) (lf 3424615) (lf 7305793463174249873470) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 1008926175378800730) (lf 11879702701) (lf 11879702701)) (node (lf 936859236700815496) (lf 828747002958528520) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 197919610052680) (lf 8191246163922941165590) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 121506840682651) (lf 16644472967) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622839) (lf 1116998273186922554) (lf 16711622839) (lf 16711622839)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731837104) (lf 972862188887408666) (lf 1153054011731837104) (lf 1153054011731837104))))) (node (node (node (node (lf 548875) (lf 136905775325369) (lf 1071957877122252832) (lf 548875)) (node (lf 6375612447) (lf 1144014370239397942) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 9371864829330008408128) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709085573325) (lf 7453160222693544607756) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 106507) (lf 3244301) (lf 8781505954281794551846) (lf 106507)) (node (lf 15369347237) (lf 1080983764853276683) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 1144037459110920278) (lf 106115691323553) (lf 106115691323553)) (node (lf 121510733373595) (lf 7969903243938975268876) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11879456905) (lf 3506491) (lf 891809490222497840) (lf 11879456905)) (node (lf 103915460059277) (lf 1117004869317263404) (lf 103915460059277) (lf 103915460059277)) (node (lf 98530627489893313900199942) (lf 108864805060676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345375905) (lf 7969903248337021779988) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14563844233) (lf 9060401163) (lf 1071961172301643838) (lf 14563844233)) (node (lf 12550856883) (lf 954865387798216758) (lf 12550856883) (lf 12550856883)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 7453223280784909303834) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1597579) (lf 210015244632158) (lf 8191264183819008819232) (lf 1597579)) (node (lf 14966841503) (lf 1035933474257109003) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 125358554284104) (lf 12953559197) (lf 12953559197)) (node (lf 8855378520966094717072) (lf 7010483400919983849484) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 112711552868493) (lf 3211543) (lf 999890383721447462) (lf 112711552868493)) (node (lf 15503515811) (lf 1080990361923141643) (lf 15503515811) (lf 15503515811)) (node (lf 5033730115) (lf 9371981940512506298464) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 7231817312605183361044) (lf 15101304989) (lf 15101304989))) (node (node (lf 14161207443) (lf 3227975) (lf 104465953521726) (lf 14161207443)) (node (lf 4228259887) (lf 1008911881727639616) (lf 4228259887) (lf 4228259887)) (node (lf 48933703852103) (lf 7305541231908302716936) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 7453205264187376533526) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 85232590831888008332066826) (lf 98967589584907) (lf 7674755370644922777670) (lf 85232590831888008332066826)) (node (lf 846776247694688404) (lf 954873084379725878) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510062301325) (lf 882806691161735176) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203907735783) (lf 882806692369694746) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 9463472261) (lf 1153061708313116862) (lf 101166076461092) (lf 9463472261)) (node (lf 15100813469) (lf 1144024265575612488) (lf 15100813469) (lf 15100813469)) (node (lf 106115691405487) (lf 9371981927318366765128) (lf 106115691405487) (lf 106115691405487)) (node (lf 990910679573217428) (lf 7305676342096147333132) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 81605370723245044590002182) (lf 3244321) (lf 7969876238833885413418) (lf 81605370723245044590002182)) (node (lf 828759099600830600) (lf 9371783744745506291740) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342723) (lf 93467883945996) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025195679) (lf 7453232284685629177876) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 12147925125) (lf 3424599) (lf 999910180299456586) (lf 12147925125)) (node (lf 16040452263) (lf 123159530864736) (lf 16040452263) (lf 16040452263)) (node (lf 114912455614661) (lf 8781316786604770230280) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941383) (lf 1071957876451164182) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 8043618171440365453450) (lf 102266661453835) (lf 8191327257303536304202) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 136354744156214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7674737332057157451802) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1237127) (lf 3219847) (lf 972867686445547556) (lf 1237127)) (node (lf 15235063971) (lf 123154362794070) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548590) (lf 136354073313370) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14564368585) (lf 999900281742016524) (lf 14564368585) (lf 14564368585))) (node (node (lf 1187857) (lf 3309867) (lf 972878686393663536) (lf 1187857)) (node (lf 11745452195) (lf 8265123215508996046876) (lf 11745452195) (lf 11745452195)) (node (lf 7822338331541218279556) (lf 108862389141536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 7305766418486741418004) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 100615985488019) (lf 3285391) (lf 882809987549134910) (lf 100615985488019)) (node (lf 16174686383) (lf 136354073051226) (lf 16174686383) (lf 16174686383)) (node (lf 1663051) (lf 7674539163777948139528) (lf 1663051) (lf 1663051)) (node (lf 15906660555) (lf 8191264178321450680342) (lf 15906660555) (lf 15906660555))) (node (node (lf 121506572230797) (lf 139650057355275) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184565) (lf 9371864826031473524794) (lf 136902151184565) (lf 136902151184565)) (node (lf 8781650092566125297862) (lf 8781559980984648679432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597390000) (lf 828755800662294560) (lf 1153054011597390000) (lf 1153054011597390000))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153058410315055288) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 1035930175722176523) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 1144019866924793920) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506252353743) (lf 6493947545257412608012) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1155211) (lf 3162383) (lf 7674737338654227218470) (lf 1155211)) (node (lf 125906229502117) (lf 1035951068658057312) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 1144046255204073558) (lf 106115557105825) (lf 106115557105825)) (node (lf 120410684874907) (lf 7969930265536739541004) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 14027202705) (lf 3277119) (lf 909823888732012592) (lf 14027202705)) (node (lf 103915728511117) (lf 900819993112412214) (lf 103915728511117) (lf 103915728511117)) (node (lf 127007083520195) (lf 114362765934666) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397716005126304) (lf 7969930269934786052116) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14564139169) (lf 98966515712011) (lf 8191246189211708604484) (lf 14564139169)) (node (lf 12550824083) (lf 1026922981836144694) (lf 12550824083) (lf 12550824083)) (node (lf 1495239061920104460) (lf 7010528434717234380808) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906480301) (lf 7453232287984164061210) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953199) (lf 8781587015776552484896) (lf 7158066364012550996100)) (node (lf 10625612834976808796176) (lf 1144019866924613643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084401006900703232156) (lf 1008916274136924232) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14698586323) (lf 7674566187574735667212) (lf 14698586323) (lf 14698586323))) (node (node (lf 6346382602072256233604) (lf 3162395) (lf 7453277332776530870314) (lf 6346382602072256233604)) (node (lf 127005875364007) (lf 1144040757645852683) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584323) (lf 136354878750822) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 7969687075554907602964) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1220629) (lf 3195211) (lf 972885284000301124) (lf 1220629)) (node (lf 7449468971) (lf 116561655791688) (lf 7449468971) (lf 7449468971)) (node (lf 48933166964745) (lf 5534689829625983565832) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 7453232285785140805654) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 102815008792731) (lf 900814492534374444) (lf 7969930297422576746566) (lf 102815008792731)) (node (lf 170428463505430) (lf 9371846809433940754486) (lf 170428463505430) (lf 170428463505430)) (node (lf 8707854109071898132676) (lf 972878683709308936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735727) (lf 999900282681540634) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 10000375941) (lf 17249067233) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 12953329809) (lf 1080976069815566412) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372703) (lf 136353670594636) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232775721031) (lf 765688909446594572) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1433745) (lf 3227941) (lf 8781541985277836836906) (lf 1433745)) (node (lf 101166882275464) (lf 954873082634895388) (lf 101166882275464) (lf 101166882275464)) (node (lf 125907840311491) (lf 111060070252556) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612319) (lf 7231916391796985692180) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 117108525670533) (lf 3490139) (lf 999913478834339920) (lf 117108525670533)) (node (lf 35737416605713) (lf 16644735156) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912455614601) (lf 7453160220494521352200) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720846534) (lf 8191210135125922136086) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 18143888236557) (lf 14228553739) (lf 972891875701358672) (lf 18143888236557)) (node (lf 106115288719541) (lf 1144050657008795702) (lf 106115288719541) (lf 106115288719541)) (node (lf 7449862223) (lf 8191237149027105013768) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7969903251635556663322) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 855785095410728998) (lf 1188959098322862084)) (node (lf 8338730055520019054755) (lf 126450683002891) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371806279240076607646) (lf 131956697890928) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711950553) (lf 7453340366678639755276) (lf 16711950553) (lf 16711950553))) (node (node (lf 5435957261) (lf 3506477) (lf 7305766433879904206896) (lf 5435957261)) (node (lf 1417261) (lf 1080989265364385820) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167501956) (lf 111061815083046) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212113) (lf 7305793440084505690132) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 12416376981) (lf 3441009) (lf 8191246185913173721150) (lf 12416376981)) (node (lf 16174686381) (lf 1080987067951743072) (lf 16174686381) (lf 16174686381)) (node (lf 120410416455883) (lf 828750301493461000) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 936831192845123606) (lf 16040681643) (lf 16040681643))) (node (node (lf 103914386137229) (lf 116560447463478) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581241) (lf 1144016568389910586) (lf 1581241) (lf 1581241)) (node (lf 53331750412361) (lf 8191327221019652587528) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1335429) (lf 2105565) (lf 7969876233336327274528) (lf 1335429)) (node (lf 10805829783) (lf 900825487650652224) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 1080989267780304960) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709085556881) (lf 7305604284502109274124) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1155085) (lf 3293455) (lf 8781541983078813581350) (lf 1155085)) (node (lf 1368103) (lf 1144037459715145824) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 1117015867520712794) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 990912328639266970) (lf 1071933684510949388) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1812111379) (lf 3473729) (lf 972874283515314224) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 136351657132086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 14899019870) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876195) (lf 1071938082557460500) (lf 1876195) (lf 1876195))) (node (node (lf 972878685320429716) (lf 85770967367708) (lf 909834883848290372) (lf 972878685320429716)) (node (lf 99517816152213) (lf 7527136373262611120182) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510062301387) (lf 765686710423339016) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574799) (lf 7305676349792728727578) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 2483101701) (lf 141304358887615) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 10805829789) (lf 116561655455816) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956087) (lf 9371927884122838220872) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698569875) (lf 6272640659568023879692) (lf 14698569875) (lf 14698569875))) (node (node (lf 7527046286980775231620) (lf 3293467) (lf 999900283755282474) (lf 7527046286980775231620)) (node (lf 11208532105) (lf 116560313417756) (lf 11208532105) (lf 11208532105)) (node (lf 15235342531) (lf 9372026979807314968678) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701915) (lf 7231844334202947633172) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 12147925139) (lf 3375437) (lf 909835988728627270) (lf 12147925139)) (node (lf 11879702699) (lf 1035937877538422856) (lf 11879702699) (lf 11879702699)) (node (lf 44535120437257) (lf 828743704423596040) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616135) (lf 7305703369191469744150) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 120409073885339) (lf 94567328825388) (lf 972886378143219782) (lf 120409073885339)) (node (lf 101717107859607) (lf 1144030865799495734) (lf 101717107859607) (lf 101717107859607)) (node (lf 8707854107422429315212) (lf 7231979435594699227144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 7453340374375221149722) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 13221666949) (lf 17249018049) (lf 7674755351953225105444) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 119860995612762) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911309487) (lf 1080989268585611340) (lf 105015911309487) (lf 105015911309487)) (node (lf 1540282755513507910) (lf 7305703363693911605260) (lf 1540282755513507910) (lf 1540282755513507910))) (node (node (lf 1695883) (lf 3227943) (lf 909820590197129258) (lf 1695883)) (node (lf 10994466657705893576714) (lf 9371846795140289593372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377215173) (lf 114359276273686) (lf 125908377215173) (lf 125908377215173)) (node (lf 9371954918371161129118) (lf 855785094202769428) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1237015) (lf 3408225) (lf 118759604682840) (lf 1237015)) (node (lf 11216124835161333678124) (lf 126455917625430) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119310502109321) (lf 675614717875765256) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720617126) (lf 7969876227838769135638) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1279038238836817932) (lf 15302295563) (lf 1071975465952804952) (lf 1279038238836817932)) (node (lf 12953526455) (lf 864793388808405050) (lf 12953526455) (lf 12953526455)) (node (lf 14966989007) (lf 7969885227341442498568) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 7969930273233320935450) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1188989885118226438) (lf 3178761) (lf 972878685722574886) (lf 1188989885118226438)) (node (lf 160531180961796) (lf 139647037456470) (lf 160531180961796) (lf 160531180961796)) (node (lf 175926223028256) (lf 136355549708400) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909840411) (lf 7453367388276404027404) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 3288604689) (lf 3244337) (lf 855780693203468336) (lf 3288604689)) (node (lf 26941055082509) (lf 918833291573428268) (lf 26941055082509) (lf 26941055082509)) (node (lf 56629748359235) (lf 12752191550) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345490641) (lf 882786897804951572) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14563942551) (lf 3187075) (lf 909831585313407038) (lf 14563942551)) (node (lf 16174817457) (lf 16644866228) (lf 16174817457) (lf 16174817457)) (node (lf 14698520779) (lf 720650714149552136) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 828750302701420570) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 8117414157133615939732) (lf 981884783653765174) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 62127843418185) (lf 1071931485487693832) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114800375) (lf 8781442900588476366880) (lf 17114800375) (lf 17114800375)))))) (node (node (node (node (node (lf 548871) (lf 16577781943) (lf 972878685319921696) (lf 548871)) (node (lf 2214846491) (lf 1035927976698888203) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 1026930679088742464) (lf 105016045559979) (lf 105016045559979)) (node (lf 101553901350691461298487312) (lf 7969660049559096819724) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 13490069641) (lf 3326217) (lf 7453340380972290916390) (lf 13490069641)) (node (lf 125906229436579) (lf 1008926172627337306) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389105) (lf 1035951066443415638) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558297154224209946) (lf 891789699013197836) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 11879456909) (lf 3391803) (lf 7674737344151785357360) (lf 11879456909)) (node (lf 103915728511147) (lf 8265060173910305767468) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630151012419) (lf 114361960628286) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345441489) (lf 891794097059708948) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 12416458901) (lf 3408255) (lf 8191327250706466537534) (lf 12416458901)) (node (lf 12550840499) (lf 139654621200510) (lf 12550840499) (lf 12550840499)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 7674566195271317061658) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1597575) (lf 140753327849660) (lf 891800694129475616) (lf 1597575)) (node (lf 14966579355) (lf 1008911878707740736) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 1144050657679884352) (lf 12685107357) (lf 12685107357)) (node (lf 132506252353681) (lf 693631315408535564) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 86321394720901) (lf 3277077) (lf 936839988938145830) (lf 86321394720901)) (node (lf 88859811120685952352403462) (lf 16644866187) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602263833815416992) (lf 1080989269927788640) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14832853149) (lf 675621314945531924) (lf 14832853149) (lf 14832853149))) (node (node (lf 14161191059) (lf 3342661) (lf 936853188446388286) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 900825490670551104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166964805) (lf 6493884492663606050824) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 7453178242589612261398) (lf 15504007331) (lf 15504007331))) (node (node (lf 50031738724379) (lf 136349911932956) (lf 972885278631592004) (lf 50031738724379)) (node (lf 846777897163571364) (lf 1026926280371077174) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 121510062301381) (lf 7969786148149640167432) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 7453277323980437848090) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 2483200005) (lf 1153061708850118878) (lf 909828290805055524) (lf 2483200005)) (node (lf 123708011454623) (lf 1035937874518523976) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251527134608588390430) (lf 1080989268317175880) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 119311307415701) (lf 8781397853597086302220) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 385035) (lf 3522845) (lf 8191210146121038413866) (lf 385035)) (node (lf 11879620745) (lf 1116992773615435804) (lf 11879620745) (lf 11879620745)) (node (lf 42336097181763) (lf 81373255860236) (lf 42336097181763) (lf 42336097181763)) (node (lf 69825364451415) (lf 720657311219318804) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10537312389) (lf 3457359) (lf 1071965575314260038) (lf 10537312389)) (node (lf 12819226795) (lf 136353133527116) (lf 12819226795) (lf 12819226795)) (node (lf 48933703852041) (lf 7969660047360073564168) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 972878684648833046) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6862900449933387776138) (lf 1035922479140667403) (lf 7969930299621600002122) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 9371954895824997842998) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376005711) (lf 8191210127429340741640) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7969876230037792391194) (lf 1974385) (lf 1974385)))) (node (node (node (lf 319495) (lf 3162371) (lf 7969930278730879074340) (lf 319495)) (node (lf 11208532131) (lf 16644735115) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 123159530176598) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904298930389) (lf 891813890684928012) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 1695903) (lf 3195179) (lf 891813893100847152) (lf 1695903)) (node (lf 102815948431523) (lf 1008892084881113116) (lf 102815948431523) (lf 102815948431523)) (node (lf 125907840311429) (lf 114359544709146) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 101165002719252) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10671546515) (lf 3309929) (lf 7453367415764194721854) (lf 10671546515)) (node (lf 106114751783085) (lf 125358956773466) (lf 106114751783085) (lf 106114751783085)) (node (lf 972888033719779464) (lf 7231817306008113594376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960227) (lf 891795196571336726) (lf 16040960227) (lf 16040960227))) (node (node (lf 86322065875085) (lf 16644472843) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 954873084648161338) (lf 16711622839) (lf 16711622839)) (node (lf 14966972615) (lf 7969903241739952013320) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 8781650062872800903194) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 286739) (lf 141303956054201) (lf 7305766425083811184672) (lf 286739)) (node (lf 2080595991) (lf 864793387331960843) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1080980471687282752) (lf 105015911276715) (lf 105015911276715)) (node (lf 132505178595533) (lf 7969669056758351577100) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 221195) (lf 3260685) (lf 7305793449980110340134) (lf 221195)) (node (lf 12148056197) (lf 1144034160575987723) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 131956697071702) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610245066955) (lf 8191264172823892541452) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 14026940553) (lf 3522875) (lf 7674755358550294872112) (lf 14026940553)) (node (lf 130303739125901) (lf 136353670332460) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 114362497499206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191888) (lf 8191264177221939052564) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14564139157) (lf 123154362793995) (lf 7453376426261984362564) (lf 14564139157)) (node (lf 12282388643) (lf 837769592020877366) (lf 12282388643) (lf 12282388643)) (node (lf 44535388872717) (lf 7969741112153366380552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 6272640667264605274138) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1335443) (lf 210015244632126) (lf 909815092638990368) (lf 1335443)) (node (lf 8191210140627843104918) (lf 1080969471201902603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 136353670561864) (lf 12685058221) (lf 12685058221)) (node (lf 8855446076609906966672) (lf 7231844329804901122060) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 112710479093893) (lf 3227927) (lf 8781650069469870669862) (lf 112710479093893)) (node (lf 12282355879) (lf 136354877988966) (lf 12282355879) (lf 12282355879)) (node (lf 5033746499) (lf 1117024664016519264) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 7305604288900155785236) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013756563) (lf 3260743) (lf 891820490707484740) (lf 12013756563)) (node (lf 7449485359) (lf 125357211942976) (lf 7449485359) (lf 7449485359)) (node (lf 57729796874311) (lf 7453115184498247565320) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497435301) (lf 7305649325995941199894) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 85232590957989897477251082) (lf 819749699241558060) (lf 7969903275824812474438) (lf 85232590957989897477251082)) (node (lf 846777897163456660) (lf 8265042165009354391606) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 130306155323533) (lf 891813890416492552) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058063) (lf 891813891624452122) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 10000343173) (lf 1148553160883421374) (lf 7453340379872779288612) (lf 10000343173)) (node (lf 106113677893777) (lf 1144024264971190283) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405471) (lf 1117024662405906504) (lf 106115691405471) (lf 106115691405471)) (node (lf 972894631594852500) (lf 7453250294686092181516) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 1187979) (lf 3277089) (lf 7453376411968333201450) (lf 1187979)) (node (lf 101166882275492) (lf 7379562406379015110684) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111478853827) (lf 96766418878476) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202833862863) (lf 747678908983590932) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 14295408773) (lf 3359067) (lf 111063023288394) (lf 14295408773)) (node (lf 16040583343) (lf 15302557876) (lf 16040583343) (lf 16040583343)) (node (lf 119310502125765) (lf 6493929528659879837704) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941351) (lf 7305766419586253045782) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 8043618172539877081226) (lf 105565196386315) (lf 972888577166475338) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 1144039661892517942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449731147) (lf 7453367386077380771848) (lf 7449731147) (lf 7449731147)) (node (lf 62129454063665) (lf 8191246166121964421146) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1368199) (lf 3227907) (lf 7305676356389798494246) (lf 1368199)) (node (lf 11476983971) (lf 123151745466379) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751548574) (lf 125359359688800) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16711885013) (lf 101164465848332) (lf 16711885013) (lf 16711885013))) (node (node (lf 1140957193) (lf 3375405) (lf 999900284157935664) (lf 1140957193)) (node (lf 12550791339) (lf 1117012564825030684) (lf 12550791339) (lf 12550791339)) (node (lf 8412634141899923931268) (lf 111061412429856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315872) (lf 7453340371076686266388) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 819742003734659206) (lf 3309935) (lf 7453376422963449479230) (lf 819742003734659206)) (node (lf 132504104607919) (lf 1144034164200161370) (lf 132504104607919) (lf 132504104607919)) (node (lf 99739700883462732043010058) (lf 7969687068957837836296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906463915) (lf 909809595080851478) (lf 15906463915) (lf 15906463915))) (node (node (lf 88521223348365) (lf 837769590141796363) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515701) (lf 1008922877246570554) (lf 1515701) (lf 1515701)) (node (lf 1712209) (lf 7969930263337716285448) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7010528447911373914144) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 1106053) (lf 136905708208312) (lf 8191210140623480274976) (lf 1106053)) (node (lf 6375596055) (lf 1080966172666970123) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 1117012567240949824) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709085556937) (lf 828747003226963980) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1269899) (lf 3211535) (lf 7969885243834116915238) (lf 1269899)) (node (lf 125905692565637) (lf 1035951066443415563) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288670369) (lf 139654620758102) (lf 106115288670369) (lf 106115288670369)) (node (lf 999920078253867210) (lf 8191327223218675843084) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 7674638256168252833928) (lf 3309887) (lf 8781560002974881234992) (lf 7674638256168252833928)) (node (lf 130304007577741) (lf 116560447832118) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007486173379) (lf 13556842570) (lf 127007486173379) (lf 127007486173379)) (node (lf 9445746397715736690848) (lf 936830093333495828) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 14564139145) (lf 819740903416971292) (lf 891820485338775620) (lf 14564139145)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1495237412451287052) (lf 7305676339897124077576) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 6494019610548032061466) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 141304358953183) (lf 972865487422292000) (lf 1089541)) (node (lf 10625756950164884652048) (lf 918844284206678088) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 1144024264971305032) (lf 1564735) (lf 1564735)) (node (lf 14295916739) (lf 7969714092754625363980) (lf 14295916739) (lf 14295916739))) (node (node (lf 7526974222789667537028) (lf 3195163) (lf 891813892698193962) (lf 7526974222789667537028)) (node (lf 8486322024707295297670) (lf 136355549077616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235326147) (lf 136355549839472) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 693635713455046676) (lf 1826911) (lf 1826911))) (node (node (lf 1243008891726479364) (lf 3244363) (lf 999906881764573252) (lf 1243008891726479364)) (node (lf 4228243495) (lf 109963243077704) (lf 4228243495) (lf 4228243495)) (node (lf 57729259986953) (lf 5682263782215928414216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062975421309026468) (lf 747680008495218710) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 120407194837147) (lf 918828887084204043) (lf 8191291226307494019142) (lf 120407194837147)) (node (lf 105015777091751) (lf 9371864823832450269238) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117504253868195217548) (lf 999900281473581064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 101165405372442) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074117765) (lf 17249067201) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 15100813457) (lf 136353133158476) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117047) (lf 136353132757068) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232775720983) (lf 8781415867995595816972) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1695889) (lf 3309861) (lf 7674755355251759988778) (lf 1695889)) (node (lf 101166882259080) (lf 1026930676672823324) (lf 101166882259080) (lf 101166882259080)) (node (lf 125908377182403) (lf 114358605185036) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144037465621479630) (lf 7305703368091958116372) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 117110136348821) (lf 3539291) (lf 114361558171728) (lf 117110136348821)) (node (lf 62126769446957) (lf 139652205281406) (lf 62126769446957) (lf 62126769446957)) (node (lf 119310502125705) (lf 7674521149379438624776) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720846502) (lf 855766399552307222) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 15944730714125) (lf 12080701526) (lf 8781623070961850581072) (lf 15944730714125)) (node (lf 12416639157) (lf 7379562422871689527354) (lf 12416639157) (lf 12416639157)) (node (lf 100949364644900102929465414) (lf 882780300735184904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107185) (lf 8191264180520473935898) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9740205138888510980100) (lf 3293443) (lf 891813892429758502) (lf 9740205138888510980100)) (node (lf 1351717) (lf 131950455947350) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 16644866260) (lf 1581121) (lf 1581121)) (node (lf 16711885001) (lf 8191210129628363997196) (lf 16711885001) (lf 16711885001))) (node (node (lf 2214731785) (lf 3522861) (lf 7453340386469849055280) (lf 2214731785)) (node (lf 26941055131685) (lf 136354743943196) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 111062083518506) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 7453367392674450538516) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14563860629) (lf 3482023) (lf 891817186803892286) (lf 14563860629)) (node (lf 132504104607917) (lf 136354475704416) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893214411) (lf 7305631303900850290696) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 972859989864153110) (lf 15235375275) (lf 15235375275))) (node (node (lf 121506572181645) (lf 116560447496246) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 9371954898024021098554) (lf 16711688377) (lf 16711688377)) (node (lf 62127843434569) (lf 972852293282758664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 7453277327278972731424) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1597573) (lf 2105533) (lf 7453376406470775062560) (lf 1597573)) (node (lf 12819112095) (lf 918839882200645643) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 136354744238144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 132505178579089) (lf 7453178237092054122508) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 42334217805837) (lf 3326223) (lf 7674755353052736733222) (lf 42334217805837)) (node (lf 30239724199971) (lf 1144037459110920203) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595545776) (lf 136354744451162) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 999919527894007962) (lf 7010438369321756573716) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1812127763) (lf 3522881) (lf 8781623053369664536624) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 900822192135667770) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035941177416278150) (lf 15972810856) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15369789635) (lf 6272586621870053474326) (lf 15369789635) (lf 15369789635))) (node (node (lf 972878684649324680) (lf 85771235803164) (lf 7969930296323065118788) (lf 972878684649324680)) (node (lf 103916265447589) (lf 954868686333149238) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323595) (lf 828759097586614280) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143398363182) (lf 7453250302382673575962) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 4630585349) (lf 141304358756543) (lf 7453232293481722200100) (lf 4630585349)) (node (lf 106113677910173) (lf 109960223178824) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576148511) (lf 1026943873765343304) (lf 34638576148511) (lf 34638576148511)) (node (lf 981901281160872082) (lf 7010510422517748121612) (lf 981901281160872082) (lf 981901281160872082))) (node (node (lf 139275) (lf 3375389) (lf 101166479114282) (lf 139275)) (node (lf 12416589991) (lf 136351522717724) (lf 12416589991) (lf 12416589991)) (node (lf 14161633475) (lf 91268592222216) (lf 14161633475) (lf 14161633475)) (node (lf 53332690001999) (lf 7305631310497920057364) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 14295408787) (lf 3391821) (lf 936857586492899398) (lf 14295408787)) (node (lf 11879702695) (lf 1080973873812209736) (lf 11879702695) (lf 11879702695)) (node (lf 57730333745221) (lf 7231790284410349322248) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616103) (lf 7453277321781414592534) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 102815008776339) (lf 981879282806915083) (lf 8781623065464292442182) (lf 102815008776339)) (node (lf 105015642841239) (lf 1008906378532274230) (lf 105015642841239) (lf 105015642841239)) (node (lf 8707854109071898083468) (lf 7305766411889671651336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 8191210137324945391642) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221798021) (lf 17248952545) (lf 7969903257133114802212) (lf 13221798021)) (node (lf 1335331) (lf 126458065379430) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 136354744336460) (lf 105015911309471) (lf 105015911309471)) (node (lf 1540282755513507862) (lf 7453277316283856453644) (lf 1540282755513507862) (lf 1540282755513507862))) (node (node (lf 1302663) (lf 3260711) (lf 8781559999676346351658) (lf 1302663)) (node (lf 10994520702001000833034) (lf 1008922875233304604) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 117111478853765) (lf 93468823470106) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144037465621381278) (lf 891813891221798932) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 10256632915856606773254) (lf 3440993) (lf 122058139566174) (lf 10256632915856606773254)) (node (lf 11216124826914795126800) (lf 131953475846230) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311039013001) (lf 5903651732698609958920) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870067985174806694) (lf 7453376400973216923670) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88521223397525) (lf 126455917895782) (lf 1071978764487688286) (lf 88521223397525)) (node (lf 12953526455) (lf 8265006138411358617658) (lf 12953526455) (lf 12953526455)) (node (lf 16040730831) (lf 8191246156226359771144) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 8191291202118238208026) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 9731907717) (lf 3211529) (lf 999900283486847014) (lf 9731907717)) (node (lf 11611185315) (lf 139646433148939) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 139654621462654) (lf 175926222913568) (lf 175926222913568)) (node (lf 190221820584010) (lf 7453376395475658784780) (lf 190221820584010) (lf 190221820584010))) (node (node (lf 5436088337) (lf 3309873) (lf 7305793455477668479024) (lf 5436088337)) (node (lf 1351106279510458404) (lf 1008905284121002028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 47834058006599) (lf 13289062470) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025113761) (lf 7453376399873705295892) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12416376969) (lf 3219847) (lf 8781560010671462629438) (lf 12416376969)) (node (lf 16174686353) (lf 139653279023230) (lf 16174686353) (lf 16174686353)) (node (lf 13893198019) (lf 7305649318299359805448) (lf 13893198019) (lf 13893198019)) (node (lf 129757540335786) (lf 7010483408616565243930) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 8117414157133615939724) (lf 1008906381149601846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576050203) (lf 1144050657277231162) (lf 34638576050203) (lf 34638576050203)) (node (lf 62128917192781) (lf 828743704692031500) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 882806692772347936) (lf 16712130791) (lf 16712130791)))))))
set_option maxRecDepth 524288 in
private def p38884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dee0318074a5974b2c066537986624a7249ac97f12694dde04c833d01d54dd61bc80ea800b018c00252cd819a4b340b04005800a14329b9c06f067e03aa9b8c07d25f608ea9b5c211011e4daa9b7c5dd0dc14db61d992aaa6d7047c1d98984a6d30b8400781aaa6cf00e40525365a5f223a2438c0f90ba21d0443853639292181298fc063007a098c98f82e0800b001403b489f913e03329b0c06302c14d5606980d926a94d7e21c823490e314dc0318870a6bb0bdc1ad535b89aa1cda94bc89501990d8e94b8362a53f4a7c15152dd87664b7248ac91501994d6607c92aaa6af16ac258864709d94d460319350a6ab16ac05b535380c601f29a8c03d00e94d3e07b832b25554d3603192c0a61b018c986534b88f20d8a96ec3372557018c96e895911c20a84007800325554b76031888511664b72965d2cb05494d260e88236888f20ac2234915913625b448a5347823e083c04883ff076606ac9999345a59e22e2436c015019a21b4435534392b223b29a0c22907954cfe0748630a67b0844047933c924b25e4492533d888606ac48b89591179482644b80cc8c130334304920911294cee1a187e2a67300ec03180f703a601dc451c8a3026d4cde97d8234a66b4be44465333823e057a998c6b90d014cbe1a0847085b7024416d532d887611ea995c987120f26044835329a59e2332993c96d11d54c96112834b08e14c8e050932191da2564448494b812a041c18992f090f321e44a5531f91da005498ec95910ed4c6e4c389519302254298cd2cf11d14c5e44e80cca47f239491f835aa62b0994976d2ed25394c4e1f183caa62325e44408074a61f1b04418530d8a8600fc03c530b88821002962c1052589228e451897f10fd4c262ef80eaa60f040c43d529181a60364948530585ba4c0e066886d11cd4c064be88e4a5ff11dc1b152fd92f2237297dc8cd25f325e444052f580ce4bd211cc6e30471261603280cd259a0592482c98512094bde0738474a5af239c96b835ea5eb00ec03a488b92fe222a94cd29906bd4bce08492f180ae02d2977c09100ce099497192ed85ba236c975c97f11cd4b2e96588dca5d3094c25352e780ce4b8a963c20703aa24b606680a3112a25f4444487b812a013405a4879819a21ec44f486991b22384434887910fa24c4963489991320332438c0cd112a2264434887110fa24b4963d2c700f14b964bc892ca5c7099415152e1895e196c28852df823e4b2296ec0750002057a96dc0a106b64b6644592d792fe23ea96ac09b25a7176407552d1a59a0332964d2c901994b3e4bc88aea59b22bc965c97911314b2644d923302bd23fe43c88fea58f001428752c5812a07bc94848ab92fa22aa958c06525614b0e032803d01ee4b0603a9295819a4a5443e52bf92da22ea95ec54d09dd4a9e95388d8a577083c0af493992fa2362494c97f116d21d64be892890db25fc44b4007835a22dc45d886d10ea225c49c80cd000e15ba95cc8bb12da24e295bc8c9046d4ad623b85c1256708d406692951191072e04b81caa563047c0668895112e2264434886d10e2232445b88af046e06b435c8160a55f000403a52ad916225b446f52ab82be01d4954c8ab254f25f443e52a592fe228a951c3e3079d4a8643c88e0a53f2384066887911394a7613282a0a5370d6c94cc0cd252f23e494ac97d11294a4e2598730a523015405a528f81a6035423a528d87ca204a0e7c097039d11be2f3870e88db11bc072846ca517039c238528990a61eb4424528789b24a16357864a9ed33da4799873f1ecd4a0e3fe83f7249d4a0604482d4a4ff02140d0527d8226097293dc385075149e6116847124ef03a436f527590b2204a939c859102149c61f38816a4df09b401a526d884e05241c3926b87e60ea2934c249029607f2932c42324c9499e2f787e2a4cb0fbc9305263811215a2930c38702a20ea292fc6a5104d497630f87e8a4b71ff44245259826204bc3fd494f930a253a92bc42d104d49561a382f293071e1c352857d0b691f4641687d10c67260c4c289728c5318a406b8632a4a71cc4928c8210c95493e4288812a49b006c01884eca49709a418582f2a493114420c524787d2491621483a6a48349046f7852f1bb9490e42d8818a48348d46f985331bb548fe4be88f8a47b109420e523b8bce08ac36c523990ae48de2158826a46b15142968de08a3301c428c523392da22c2918c423070e0e9a917c0dd01c600d2136c26b04da1fea916c0710bc21462915c7fd0dad48a63f187ed0686489e2f580eaa44b049c31f52238d5616ea910c5dd243f088436c521d90ba206290dc7ff102d486601884b5096e056c1ce87faa42f1aac2df521581a2037c12e46718ce22062909c7fd102948462ee8630a41f039412e520d892a482e0888382a41325f44a4520786861f12902c70d0e0a209a901c6fd0dea209a900c2910e7147f604d84b323f91b6e2ed80710a9a12c428d46d78db6039c36b51f98bb647e28ffc06b0bb6155428d51fd8b3617642c251fb8bb6155428c51f98aaa18c214cc299050e00d28fbc6b3104d47d613782f2a3e71fe43f883e305660f3a8f8c75123c51846308862301d547be4c28982a3db1fc48f5c85b07ce47a633a8814a3cf04c40e451e58c6e18e401a51e384de0d1415b51e18d7219fa17fc35705fd31662fe860118b1) (ReplayFast.packedGroup 6 0x1e42e0873b095213f4291851b203d23860e986c504691416048832d03f60594282826502f605c446f897911d20b841ff8fb091bf22046d88ee111b303e497a487b8b5e4812282c16502f641e20fdc16503f605fc87441fb82ca141443d88d883f307ec41281f891b305fc85c48b3a73e23a243dc32d012209940bc887b1166387c7c282f906b70b74473897f11f60d6a459c265065a05fc734900301e60be40ea88b2917722ec0ea81d31c0922ee71981d71d8122de1648e3a916702441ff82e111da2564448889d000202821adc32d06b521ee43d817f1f6121ee1328091065a0ffc170887b113a04740bf88af82e63b8243dc10303a221ec17a817f115d22c680181d31dc122be473897f11f60cb4801835b81fa11e41ad489d812208441ff93ad035514168388f9502f23fac23c80fd07fe0cb428290788d8b024446788cb12da25fc47588b726d1141604882c9207e098c17b923f05c108e699182de82cb08e40b2908721ee430c7a891251f7a1414808811f041e023c44e80fd0d89227617b82c9209d1b16132832b00ce01ac16e92ef11d2239c39d897912fe22bc44b88fb02c203341af850b0b8245bc28f855522fa1f3c8bd45f3a09e0b248924505832244920b2c1651f4e41cc85a8f3f0893023c1ff833704ca0b8447481b192f222bc1b04165865a06c422486c51f3e3cec727808f0422047c1d9816520860b2485c416581e6019c035826105fa010c15088e111b225644be889d10ee224445988f9019a0054052816506be12a428285f3219e47ec86b46c5865a024413286c51e4e38341ff82e111d225e446a8f4305f209941648f31008609ea362c3b304ca0244033832d0d8a387c17c92ec8d8b0ecc132809100ce0cb41ff93b088930cb48388f951e6a390c048821107fe047c17c82df11da256445e81ab03aa075c7f581851d9906c60d884491f3e1b1479d479d8f2a16d2362c3b306c222c44b688df065a42e403382c9270a410a224c32d08923c9c1d982650122019c94e88dd12f223a416e82f71f1a0b247d8444984ca0244033832d07fe0b8447488e712f225fc46e88fb089203f49bf8f4303223cb2224c067065a4a749d383b303220b247968f3108f24d721b0c21100ce0ecc99941b1a0e23e5479a809107fe08441b0810101fa427c7f58193214206c479a811f07fe0244081832d05c20b7c224826306aa074481f933d05924e9a0d8c11f00ca23a4476897912b222bc45e81610362195c33d90a309f31bfc91043619e6a047c032821120e20ffc0488103065a13e40e8887b08920bd447488e711da25e44bf8959115e225c47d8911117a4ccc0b080cd03624e9c362867f12aa258c4c481911fd611e41b084450f3a20b227ccf35023e019410883ff01220cb40d588b9117625e44b688af11d64ccc17093a704c60b2481f423984723412263d38d0b8e1ba444a897d1192252411d83570c0d08e611c8cf48893024404a82e105be098c17a92f1207d0a9e47488e712f225fc457889709f20582151c6c70d8a24542244239854e02540338337098e4e9c1d98f271e7e355479d808f042203e41ff826505c223a447388ed12f225fc4ac888111ba225c46588fb122222f415180cd0e7617045e1867b1cbe3db47ad8f2d08f24d2c222835b0f8e1e7441482f505ee3dc479887c500ae035407280b50dba074411c4f5b81f2061c97a8ea49cbf03e4066938d0ba23dac7af86db1eb600fc03c85431edd2f0e07c808f255e06c2263c337098e35ac7d38f2701f2085495544c7866e019c04793b304220cdc9ac90b4854f131c15393a7178641cc8388d8b1f2a390c196809107fe03e401c82f905be23b44ac8891014207540eb8feb030e3b325e1c3b317863c9a153c4c7262a131c0478211054e41cc8388d8b1e6a390c19683ff00c60be416f88e912f222bc99942a78422023c0338337275e369485a8f3f1cbe0ffc132811f01de00e417088e911ce25e44bf886f11ba225c00a82a7019a4ede25485070e7617049dad1050a4301c429053af866e019c04793af27670ffc13293b185c223a44bc88dd25394ebe19b821126b34d6479d44f98d8a0332263d08721ee3ef48618dc11ea239d4033832b011e099407c820f023e00e417c82dd25de23a447388ed0e7625e44bf895910de220444b88fb1122005403c80cd06be029426384f90bee459c8b786db22f54c567ca8fa71c3e3e7c0338337011a0be498a53ada6220b829d5c6fb2753088436f5359a6b23662993c7a710a62132988d32711752f0e0478067066e0ecc79f8d551e76383407c83ff04ca00e4170931111d12e8e089862c922f256448b4b91903a209424f44a5a74e129434d8ba3178610ec5c8841b083e208c3fb877e894b2084412877f08361fd434f8b91174610ec5e1449d894a207c24e53a7a0f24e961d98f429277246449d53a3911222d64be88b4a743177c2dd539f92f2235413d531d802a4c74470539d8236057a9cdc03109e54e6604b8227270d4e5e0918034a72b0874075539382d204ca981d30305c10d8e06687cd06c54e462f3875ea71f019c151538d8202171c066489b913603329a3c067268d4e2e3398718a71304542ed80eaa70f0454565c5dd01d52b06560843d15954e1613082a0a7070dac075538186da03aa453c96d114d4dfe1d9929c90eb21d443e537d8002)) (q (ReplayFast.packedGroup 6 0x48848a852cb843e452402680b70b5a4bb2448c26506520b7447492cf12ce1cec08080c100ce02440bc819303223b847a19149208e452c08e804702c2195c32c886f229a44f425485dd0a410c8667a92cb19de0994033832901224cdc69782f912ce0b7439d88e926864b3c448832102e23554107811f02c24c5c28585c11bb2148425484b1002a01146e743219a5e22541908d42a67b18843f65339869e17a4075533783223402190c04101410c76190882306394cce0c59002a5974b2c67753238c321fb296bc32925ae0b72990cfe90592400a98fc04d0206024423b816505ea4c1c05c86b3085a07f2965d2cb19854c5602b810506324bd60f880b49293211436f46059266226c4a492330c0e18143318160a5e71e1c41352f1908a0d3c23952cb80f233d4965819125df0bd4983824b02f2013408280b903e207cc10f8f4325c20ec4976c787104e4b8e910877c85bf0b7c7b552e197864ab448a52db869e03aa965c07919ea099419482dd25d623ec1af819100d6041410f8095258f453c3e787cb229207ec8a8488f823e081c4468889111e4b3c45a88cf02be06ac11a83b125870ff423b846aa5774abc44652b1a5f24d4a957d2f926f501d610381d3007601d294fc1090b5602e294ec4b109e14a5e131803d252b0b749b2937aa4d3010c131926181424c8416e525581220bdc1318164a497247c23e523f8d56097291ac4b7096a1fea2d9c057063616cc05c522da6f64aa448a5221869e20f4239521390a2484a90cc8a326f547ee9528136a3f30ca401e82f723eb098c8f8c8b305b9479e31d869ca3c7216440c50f783ae0f42851c9610dd93fae079804305fa3faa850c1130c55427e94a88d8a10f074405a50798c6221ec31643d1823a22721e4c3c90fe60f42263c101098d0a9e10b82a685470864151503f84264ac2003c093000d1b0e03186c282cb0ca40b24feb811a4b6a7adc067253d3d4603392ca9e6b03c49634ecd80ba486272fc091263d21c6195887090d301a4434498184124b0a44ec333113925fe196934a92fb0cdc9b5497b8b9a4b824bcc11d267125de104939c92e301c49c4496f84124d824b6c209269d25a6046936692cf0cc497749658a8e48d203dc06300f501de03180768357023c0d542a180ce0a82052c08d01490b7604882dc835b023c0d6450f80d2143a050c08d014115c604985708a1b01a4286451180d214420d7c08f035d0a9603382a482c301940b0416380ca058a0afc06502bd15be049856e8147023405145918bfe1642170c09105c115ce049857292c725ec4b2494d92f62532480c97b120124fe4c0893e91e3260447848c193022302437c97910dd23564bc88d4914b25e4452493392fa4a5a433c97d10cd24864be8932923f248448f490f9242243a47bc92111ed231e49088c692c3258c4b0495592c625524a1c963128523164b188c48baf25dc2eb494192ee250248cc91912e1256648c8968924f2464493494792b225ba491c95912cd235e4ac88d6919f25b4467486b92fe21aa469c97f124521de4bf88d28baf251c2eb401590ee0052439c873002921be437801490d721ac00a486790ce005203ac0f700c601d26c5c063040e03e401d81d300e92f0e0339378922b047c03292ba92231ac49344505840e141247ec05926a923ce211926091db026492a48e78132492a472c07123f5238608791f88b0b026c2c240bd812a02f205cc0950171237e03791f0856f01bc15b42f381320bca46ec09923e9146e038851a82df01b40b740b7812a02da05ac095016902ee04a80ba917b025c8f341c9812e07220e3c097038d073604b81cc8a3b01c428e451f80e2147a44bc7ff24e51f4625c922c86b701bc8f142df8b5e209a11cc855104d07ee1a7930880f301e46824165a47e0b7203ec791104d01e60b281fb00fa1f4419682df00f23e5470f8f9f1f0a023417c826506b501e6108823900ce01e46cc8e4f1fe203e401c847903aa01d699b80748473023c19690711b163fac72183ff01f2075401c82f904710b7e2228171065a024416f8eb11f2a35ac70f826505f20b74440c8e912f2220446c42df812205c4196821107fe0b7c13282e111d225e40bd88de912b350c0eb8d2e85bf02447218ecd05f204740eb82df262206aa03ec16500fa1f467d39073216a023c10883ff066e099417088ed12b222f4874817b1fee14140ba8ed88a0b023c08e81d3035501f60fd816500fa3e7c8388d99042211147f884790a0a3b440ba90b88d871bac2a393708bf31ca401a450581f2074c99b92f4888b05ec85c40cd92ee23ca03ec1fb02ca141447080791ad63e1444a8eb102ea3ec203cc26500ce0244196806d04220ffc03c82e111d2239c4bc897f1102237444b88cb11f62444361817702ea452c8018db101ee11e411d934b00fa4b8c06684450bf21b9c2a5879b0fa11b0e1ff821100ce02441968d431d823b8407c847904764d2c0c180cd00fa4b8c22285f91e1a152c3cd86c30fa123861968d8b1f2a3fac07c821107fe11e44708ecd02ea41e244ac479041603e4132806701220cb404a92f510fa22044be8979112a239446688fd019a0b7411d823526960bd417b85f903a23e349798fd280f30cb4048826507fe0b84473897f112e23a44bc88dd110221bc1088067023a22740e98d7901f200ec06692e3002a) (q (ReplayFast.packedGroup 6 0x40c035809500f21e6c8388f9f03223fc410380fd0316065c0bf8ed121b23cec0e9811d0592410c130804721ba232486d822d0bba03ac1a790df0e7e0cac9c791fb11b523263738657046e4ca40b0479b8d7e02441948cf500ce09943cd81911f0a062c0cb817f1d6223247ea8f2702360b7410488e926864b3c0b086591f96239416484a91f1a011c00a46bf820601ac04a80790d7e41cc7d390b5221e019c198808f210e06440c581971fee3b64888820701fe40aa843c5c7210e08b488950878b821724075834f222d419639f8741222e4ce488246bf820601ac04a80790d7e41c47cf90d700ce0cac047810111a206440c581971fe23b4486c82072057074c3758933256d23462e388d1045a436a46ac93326c523462e085c901d60d3c86f46bf8f363e547e982650d7d232617b82c91f191afe08082c91fb23e343e786be8f3701cc11d4279869e1f1211dc32101fa081c67a826500ce0ca4048807904f21e6c06a80d3020604246f2818f26d6379c37588d1262e24cc9a188c905c24b0c11d48d18b8e17246f48ded108a0fd4239479b80f233d4190827902ea015407e820704ca019c19480910316355408f818f1bce23446f2879b262e22649a192cf05ba058417a8657016a02e46f481f503ee16bc11685dd24061b7c41f88268f374dac0ba8d55023e015413283290f360bd405a80b903a207d40fb85af2622209c1fe848b08da20f441f93688f371704132832912ce0b7496b873b11d21f1c3cd92cf1bda05841a787c50cae4dc2468c09501222344375931712664d0c46482dd046e0bd484348d18b82171c2e285c91bd237646f6822d00e24b6a35fc2f725ad09e61038265065209e408181091a8637940e9811d2696234213cc2791985181635f86bb02c24d140d64507840e23ac97592bf119e48240d682370b8219ec35d86e31bd2131e11686d884f3025407e82070462099403383290122013498f817f032e09e416e82e105ea0bdc1fe80b5017207441648ec91e62417c08e92e1076211b4263905d0b5641440248139114224e4499886725ce170425485072055131e17a80b90b0e0bdc07e806706520244263860520c22114832427980d603f410380670652024447488eb25d64b3c46a92fd257e233c90492e70b821cec8e4938503a6047411b81ad0dc619ec35d8279236208b41649060a3631cec03580eb069e4dfc8d886d923994dfe7b8873f1edd46c60b086590db24dfc8d853859e1a3a9408f81610cb23bfc9bfc5550a3d47261038f0f03a6047411b81ad0cf61aec9bf822d23921bac8e6537f8dc61704075834f26fe172437591d0a6ff1b648e4427984ca0bdc02382789e1f170478585c70b923c3c789822d25b5234606980d501fa081c033832901224dac235847508ee08d446488d112661f349bcc5c71bda4dc64228de8a6d70ec41dc92e11aa9234606980d50652234446492ff91fe4bfc94a4891912211aa9b4cde90baa37b29b3c77f0e3a1cac14d4cef89621482302c26500ce0ca404885c90f9a4c5c30293430b0e0b7417a80b886430c846775361830e39a29acd37b007239a294ac26512724c048f3c2a105c20ec41fe846a8643479c19080f919ea09941949359030e39a417c803925294ac607c82650652259c16e92d711d21d849585359a3ce0c8467a935901f209940338329012205ec0ca92c705f238147068e8d023a00ec46c820f10fa24cc455893910ce17040b092e7095219649aec73b0a4239fa963c2650652259c16e873b11d24be4963535984ca0ca47348ee105f223649b282dca6ab19ec0e881aca69f407c39d8520a6970ff4988c1ab26220b828f3ccef064233d48f38078a64317a4977c4b10a354b2e082914b10f6151c8a451e79a02479c02b810501f209941948489030e05ec0ca92cb11b64a84975888505ba23649a98c0f05ea3c342a380b925c716ac78552cb820a087c07c826500ce0ca404882a125ce0ec439d92c710fa21fc98092a505ba0b8417a83fd016a11ac0e8834f2596047401d8136a59722d47528f13041e047c49981ad0b92175433d8f0b09f23c3a963c0f911b24d4c6078f0d0a8e14d478586db1dfd479e8fc9047030e2202815c73b0a42414a2d9c5b3104d303e07c88d926f600fc77b488191020bdc678488181f20994194929705ba220476448fb908a11c2448c34f108d12468e78741235d0d568a7874122790c8619080f306aa38cc69780f3032239a21aac3210202030467a83551af240a499082650652024417b82dd11d2400c9678067031605fc0cb8ec11e5a40ac08e804702c221bc32c84a911ca407a1aac10101da33d403c83551bca0b4402b931511220bd405a80b903e616bc4138db10922087c0bd8d5525c20ec4971489180f233d41aa81011bca030407682650652259c16e873b11d24b3c4488db090f702dc43d825c9123087c24481871a8604740bd81951aaa379c0b086570cb237a46ec86ff0bba13e412e85210d4e479a1aec5db0a410d560c2804d020203b467a807906ba0bd417b835506b202e444882c925dd224617a930703e607c482e81930b5e16ac41386530922303c3ec877c86bb01340358079043e025408080ed19ea0994194896705ba23a497592fd11f60a841d8889105924c548a492c706ba11dc96581f325da0c6c99bc5af01714bb68a788270e7e) (ReplayFast.packedGroup 6 0x8a403681fa9db30cc44b392e705ea4a8405a8885006e01ea6c5c2370146345e44588ca9a2b48d427841838bd6060a67cc3c7077e1fea678c5e70a41336e195873f0f961e7a66ac34f244d303e2f3851e924f1c743bf4903826e229444648d38e461d6a468c7830efd22de5e192e707624bb2459d2fb046d22a625883b58bce1462190d1310b5645220c5d1490aaa44f20c1c84504f101e6680807919f105fe17d926880f305fc03c8cf50656060c07e818b1f3e387c13282f905ba23a497c83211f3e09941958e1f05f20b741648f8d008622ca0c5c18b19ee0cac1328cd500720ed2439c5db1201142e132806726f621f445589391266219c4b792e70b8212a4285935c831703f40c58e4f1b32075416488730086410a451c58f014521ce164904304c20bf4050939f11191e6e0ba8e048a0f0ec4235418b81fa08c4283879b031634bc6aa804102ea350a283c26501fa08c419580670f36141c0c5c18b10e5220673f87411d2121ce19588bb10e622dc02082c91d91141e08f808f01fa34bc17c81d50a0e0b72439c2f724d2011c702479b84ca0cac1da8d2f116e099419582f723e10ed607e81d505f249820c1ccf5065605fc0c18f9f1c3e3e1413282f901e60b7447492f903220c866b5831b80724dea0c1c32119ed05fe03c817f030641cc7d390b51b4a0ed47fb831b0f36443a41ec5db0a311e6e07b8207011e20f49bd887f254a1e6c79f81751db204740e981388f37023c08f879a907b0424198826500ce00dc01f91010b5602e417a82dd12ce23a4975873b25f2482436d93530a0244123cdc33104ca019c9bd887d127224cc43393b725cd0c6e07b8207012a1e6c79f822902ea3b6401d80f7040e023c198807526f611dc43e831b01aa4a523cdc11f011e1e6c01f9101107a21f49a98549222920f61988067127224cc97385c10b8a1cec67791048f370cc4132806726f621f449c893310ce4b9c2e085c509521e6a1dacfa7216a05ec0c38f3f1db200ec1da46c382c248cc43943b5811e083c1da84890d8644523cdc73b27691b0e082821f06620254361807b10fa24e494a92e701c24192361c1050a46150c2a585372202444488285ab0e12176c31544cb820a41e21dac489020a087c04a910f063703ec198806726f621f494a893301c2421a0c1c17f00f2060c8388f9f1b32019c195808f01f21e6c76881751e76083c08f81871fe225b41d884cb21ae1b0c82190dd00aa08ec0ba8f3b01f20cac033888110fa21fc44288ab1266234c47f81610b8222a40098003076a0c6c867865911450ed608480b90b0e16ac865854309910c6e17a831b076a0d7c3e387cb21be20f413c87470efd22a62e0893900ce4e3c39d850b219e148436d84a9219600fc433488180aa4d4c98685230a9614dc86590d926ae433a361c06704c24d4401e898110fa21fc43585c1115624e42548161271e142439d8521219d132e0ba8f3b1f3e083c04780951102132c2e485c701aa034c86f90db108a11cc23b86c31147063c86c4881926621f49a9854921b91e6e7cf811d00761e6c7f881d3114623623cdc79b21ae042401d8f9f023a03e4047832b00ce025410f848902f63cec107922d11b20ec443e88b51266220486f85d521b61bfc27c935504b922062e0834f01d611cc0388845219e174486d479b81f23e7c047832b00ce02543cd8ff1040e362c46c847710fa22d44998505099617242e383fd01aa034c86f88fb21b51e6e07c8f9f011e0cac0338095020a132c0bd8f3b041e427a2ebc87d11b1132e46885c500e2433a1dac31b0632209a11dc10903ee16b405b418399ca132c084879b19ea01e411d818302ea015408483b505ea02e42d78175076a015417a91f919e20e8c9b343b5840e03f413280670652024416e92b112ce23a49758f6f0e764be49679209023e25bc9a985c10a16148c28f91b28307220402b820701fa08c408485ef04ca019c1948091086e345c95882f5016a02e40e885ad0b5607f4607842d10fa220c45588b5127224cc46782a125ce08dc3a0873f11520ed466d89030452060c2eb92950dce0d3c8e848a9840e047c4b78605035a175c4a991e08bef122c41344cb899633d40bf8079115235ac7e985f71fb122a62658cf500f208ec4548d1492134a5443e49018962146246dc4b109d9232601984ee9153345c2fbc0ed01a6035419485490f9e4d4c43e92ff1109132e67a826500ce05fc03c84370f3603f44548d6b1fa617dc758805502ea063c7938fd50412151c37584cb26a60bd444180b5119e4d22454c79b19ea08ec454805500ae2202454c8a9031e03f468a88c926a622144918d170f9e1d92464c5490a8e473a454c20701fa08c413280671102345426582f5016a02e435981fd104610c49b3479b99ea05fc1908d6b1f0a47e40c3817b032a3e347588f27258e015c01d88d902360bd443f80b5254a1afe0e881368bef0994194803b11b247e443e887f1f1a24e498092a500ae0a8416e82e105ea02d420081d1121204dc480811b0769132e194809105ba4b5c47492eb25f248242fb935282ff01e435f879b20e642d488a8fa703163b6408e81911fee074c0bf8f3f032e4444103804d020601ac04a88c905ea02e42c385ab220214fc02481391152249c26548c98662099416e896711d24194967822d02c2195c889479b8d7e)))) (q (q (ReplayFast.packedGroup 6 0x4dec9a992e70b8200fc01c85230a021cec73e92ef1cfd3dc603c8cf502fe3dc46824fdb8f0e1dfa7b8c33104ca024403383ff21960b840e888e925d6252c97c92fd24124d449bd935325ce170401f85230a021cec82892ef20a5245687b8ee085470b14827417f99ea01e4151817f0be522ee3de8846913717542e38fdb0fba3f4a0bfc33104ca05fc069810d020e044408a8d2f1af237940ea8207113635546d881751d26350c1fe811d2621226e1038341066209940488067023e4c441fe88bb08d611c41d889152466226c2e493789177121c6d8417f82fe330a2f8cd551b6205d47498d4307fa0b8447592bf0a0a05ec6bc418b8d8a061c44a417f831617c419882cb117605fa7b6c71d0e6122ee0ea90028be30b2c0bc85f082ff05fc16390468be30cc4153817f0d8a22ea153c1d7030a3b820c5c5f1054e062a749c2290682121c1dc846a854f17c415391c8894b1e0c16fc7a70ef90a9e03582290682025407585c106620a9c1038213205a335483c85e7206240a480f874325ce238c48c879f0f9240ba153c06b04520d0404a80eb0b82013419882650122019c2529317115e07449a18483213e0b7417a80b90d664ccc0fe418ba3920b2c04a8ded00d60d0419882650122019c749818b1e5a427c1168f6d054e226498b889b25fa4d0c4a388cf17860b8416e8235046e0ec41fe82f508ee1ba42368383229220a43e387dd0f423dc2153c22d1eda039c1a085d50ba2171c88a8f711ebe45243ee88e10c5a16bc83886ab10aa116c16f83150705062e16580951bda01ac1a0833104ca0244033818b2006427c073822d229a40fc15385d50b8e0b748a8914905ea1f7431685af0706116c83851158ba2171c7af85552291427e198809100ce03ac2e0909f115d062e6f6806b066209940488067023e4b84988900307620ff488a822d229a40fc2e385d10315445607592b508d5427e23b92b29d270b2c0268ded06820cc4132809100ce07441b380b7094a0bd418b831501ce08b416e896711d24bac39d92cf24123a2c7b685d50ba2171c7b88f5f229216b43ee88e1104e21549034e8b823e0584801914d0cae074c8a5818d1dc10a9e47592bf023e0a9c0d64ded840e083c79645f182f217c26b5c47108e6109c84f48af86620994048806711324c5c97e934323cd17c62f881d1222a1b1610f848d06820cc4132820f023e4c441fe846b07624b822f8c21f068206447a1833104ca019c1078e69094b01ac0488095260e03ac17a85c126090a8e67a833104ca02440338079054604340838111022a35ac6e08d791a5e12946f283ff03aa1b1498882e1066608dc00092eb111248242f880a2854701e415185f39ad60b2c7d842a399ea01e415185f3115e330c198817f058e0b2c82348bb858e3cc2457c09d066209940ea88bb1af240441ff82e111d24b3c1b081731e5917ce1328de90be6370487b93471d2517ce198817f115e17ca6f4c09d066209946f48dc1112a0ffc17088e9259e0d840b88d549bd346c4457c33104ca0ffc17088e925fa05e416586bba74e2f0a151ccf506620994048806700f20a8c74584a5115e37046978d7907fe4d1c04a86c505c2355411b88eb25d601b437192bf241206bc2e0867b0d7637a4115923b01d637641a185d31bd922be67a80792362099444e9347023a445416588aea22b0b2c7a14e8b854633d41328e8b1b8222749a3811d1d2735540b88d429d170a8c67a8e8b1cea4d1c7494e8b854633d403c82cb1d1607bc747d12504ca227408e8ee0854701e467a833104ca0a8c88a8e8f222e47261658e68a22f12940e8833104ca0244033930705ea0b749759209222e46c61659124a22f01ac04a85c101d6099419881d1260e0bd416e88e925fa013405b894b222e16ac19882cb208e44c402591f4a22f445c11582cb229a171c8a4511797860b2c9d251158546074467a833104ca02440338e8b1b8234bc1ff8211012a0b8447492eb259e48241b085c11aaa444e03693949d1733d4198826500f23a2c73a83ff05c223a496783611d2705e47064e8b8662099498382f505ba23a49678179059644941b08f428547074467a833104ca01e41518e8b1d1f37046bc83ff03a60b846a188e9259e0d846aa81751b613a2e19882651d1639d445d83ff05c223a4967836102e63832745c1d122251296108820720210d9e0e89307016a35e402a81d31a850a8e03c834301ca0cc4132809100ce0d9c12e8e8b0dfe0a8c6e08ded1bd20ffc10885d526050a8e03c834301ca097438686ff109a0cc4048806702f206441e491131cea3a4c7478e0d07fe4e9c25285d5054625f2745c0790686024474591172226370488a8deca2270d949834e8b80f23a2c88983170ef90d9e1b384971cd24c1c6d85117812239d4749911587fe08442e49302a22737949838e8aa223161c05147df8fc21f7c413510f81de0c6a882c0e90c554406088862b0c5a1f7c90250df8dfe097286dc22d08d543663578826a1970ccc43e937b0002000c44e433387fe0ccc45a93012196003c17050b5843e12341a0810712964c5402b831303e602e41c1878d104e214c85a50cb87fe08440d550b588e211cc84fc38d0839421e22780eaa0f30d041169386a0e708b466a50718f8a4196391877ea0571ea40754ff79232238a7eac12102dd3cfe02f84ec83f7) (q (ReplayFast.packedGroup 6 0x3ec07b8cf504ca02fc061806703164044760902907fe047401d82e111d24be497e886f095201ec973852309fa1cec0d8901e831700dc06280fb017e030c67a8079031606a4770811d00760a8c89242a78936125441342a384ca019c1ff82e111d24be497e886f00f64b9c254852309fa1cec0d8913c835305ec06180fb031602fc0d4811d00760a9c18d82a286cb02cc317431b892e099405f80c300ce45f418d801f00b2459c2a1807b10fa24e443392e709561cec1ae916e8637030c076832106360d940f981f1104e48143f0838305ea02cc4b3862f0e82176c8b74365818603b405a82f523e90c6e074834306ca0db48bf80b50e7e07c497384cb2542148c442807a854f099403383ff05c223a497c92cf25fa21bc03d836125ce12a429184fd0e763d7c0d8c5db0a3506a677784491d49062e132917b07fe0b8447492cf06c23dac0bd9148818b01e42f9803719ea01e40d480c503620a9c69780f11af236c40ba818b1aa90a9e1658185063506c60628cc302e603b406181b10596030480182a701fe4524165805504760c841aa806b012a41e41a082651e86453408f92e126220ec41fe846b08da039c1b388e905ba0bd4983838303ea214c4134367a59e4bf40b092e70cae196c39d914b227a157c28f43558906123c4134321862e4cda153c06b012a0b2c07680c30362400c07f914920f209941b382f505ba23a496782cb01823a2c7a141b183de06c2062c2650186031415388951a5e03c46bc86c50be10a9e16582a7063739a40789002854f0b2c0bc8e69054e1b147a140c5998603b4061831b059602541a08265018a08a40fb900301fe45240fd897106aa0bd416e896711d223ac97e92bf17860ec41b8846b07fa14141904355809a0d0498380b90d66183c0fe848307050c8678987431dfd031605f80c50182030c076900301fe4524163904711623d0c026834104ca047c97093111dc20ec41fe8047064223a44b582dd05ea4c1c05c86b303fa120c236838310521f1c3ee87a122a10c86132806725fa21bc97384a90e7647fc1aa431b8362074436282cb02f23d0a0d8c21f05961234026826504ba4c1c05b86ab05ea0c5c18a82dd11d24bf445b41a9835233d401b80c300f20c6c0d88db086370b2c892826501860ffc17088e925fa2f0c0b993a4836305d40d841a999ea01e401b80c303523a3c67a826500f200dc06181a9059637041e88d42836309946e08d5507fe0d8498c82e083530c6c458831b1b6207446f4817904ca06a4734930705ea0b74474912503623d0a18dc31b0596350c0e98d78863705ec16581a99b8211246aa417f8f66211a01bc03719ed04de3f7881281970e141d3403f859642e201bccf500f205fc18d8037007e387c01c833104ca4dec43e9301219500fe01b8fb1020e0d041988487058a3e349a8803f10fa081494a403f86820cc40488067252e4d4417a887d070624cc94a889b045a3f5a01bc1370426081c1028341066209940488067007e00dc719902d00724dec43e893926022f0c97382e107621cec1fe81a908ea219c42284a920621d0c678901e806f00fc01b8137040a0d04198848d064100fe01b8137007e413c065427da16a4172065c107012a084c10380cb040a0d041988ded205a01b40fb8cd520f2179c8189029203e1d0c298886925cd00fe103820506820cc49a8887d252a12348014037826e083c10283410662121c94a887d26a24dec9a98037007e00e401d843f0f36383209bc13704fa3402190d29510fa4d6213ec2650662140417083fd0682121c749827d058a0994198850105ba142c0488067064221f44418933252a233c1168fe9207e3cc430290608a170cc4048803d05f63834719811f0a150c869a8937b007238ea13ece93090e0d04198821f252a11ac162887d07624d449708f30826f242409b8d0083ef01b411480ea826f0c8443e893917860ec419892e704ca4c0416e82f505c20ff443f8877254a019c0488933020e02541a08487070611ac23682c501be214c0fb85b3007604dc0e9827d1fd104de08e813684fb099413e41f780aa4a440fb81f501721e344134605846e047c30245b39e223c3c39f87dd1e250c869a8937b26a600dc000803f007610fc083834106620994823894b0626074405c93110d660ff473e81f50642123c1c187e110a611c423682290762452497085491edd0c8619085b323390c862a483209cfb3c4477b854925c510fe29182c5087e414476490630962152c2a4905f20ba191c2d584ec92130d04198848d043e24249a88e7d209f42d48234e7da6a2087c2468107012a0d0445793530b8203ac038843f858a414c29b9062863705fc67a80791cfa3ef482790f7063610fc43e431b8636387a87bc17f1cfa01e467a904f1c3e0cc4132850121970b7417d8f8d058a3ec2827cfbd209e082c7c2843f10fa4d449bd8f8d0076252c0f78eb0887f0cc4132893926022f0c21f82e0a09f3ef48278f851f620cc413290cb21ee21f444189392602233c5e1935f05c143de9a882c51f19432e13281d112963e349a8887f10ee09f284fc493104d09f601e827ca09f3ec47de833126da05ec793503f9c7607547f44915922a39a27b8ce0d21ee3a9273ece7d0422341273eccf502fe0cc41328f710a020b841ff8d048a030cc4048806711d24bac97c92fd2412) (ReplayFast.packedGroup 6 0x3a4e04481a29d23217c31087189d1f1fd4399873100be12d42764e8b8852209a73ec3850755397e27187369c771c743bc4e33887a28b2706c25309413816352857d0d2d37a63538de89bdb25743764de9837a1a626e0c4dd24a5366639080349af3208c40f87e28d071af43414909811e024c31a89089aab02242b54d2f90c20df42534927868e11c248ac1550ca122c6390871f00690de61bc885115611a1631a869686f322c41bc8aad0d0a254c0668aa3124e1e4c48a89c6916322c44868a96924f023404888271a5e271c1808357124d34be21789e0922b1a144ab890f118e254c06688b1152e023c046809106020d441ab8a2d122a21d4118825303b6269243ac3f509390de63d3837886d30da49ba43799a5e21d4424843711622a5c36786d10d0a254c38b8957121e03344c8808b011e02340488403142a118c3a380eb0fd20de41a88301138d34be3d38875108d345e3da80ea9a03094412080ea99ef16545294cf582ae0eb2474c42d084e23a45168439142933560a5864c999b0d5c1804bc3819a242a342c8b1152e24343428a8b14c221d44588a970d9618d434c8697011a02444258847044a1dc43b487750ff6209c208812f038e07ac6664685811e024c342490d8d52298245bc2eb0ef522c644a88b7116228b44868a151786209a661c18f03f92f0e21189e092e31c74399490d811e0244413840513c2243421888c50f422692458c895116e22c4413496b8842209a493c8b1145924560478091086e100c2288a1491fb0bac20b48e9811e02442138403142922de45b88e9134922de45b8a2d011e024c3d088c3117e25044a788fd12131a1454548fd912a024c04686a514a6226c2ca8aad0bde23ae3d387e2916f21d40478093116e2854228884b10921adc3d38aad11d62a2c345868919c923ae04780930d06254c4a0889b14a61abc53048e98d62298245bc08f012210140478093121a255453086850d462a2a458c42913c1226e049808d10cd22563c28aa290f70fa41d748758ffa2ac2434c371093d219e2ff85948fc3210c20c47a1811e02343cdc23303b51d1e2ee862701d51c5e3c58aa28e23019c49892e525422264005938e8d8b024c2e789328d77025408280ea8c0b1a9434e45f98962153c28c45b380b202da108c211041e16ca108c2111e46085c7df4211842a084410c8f288be70a8c79445f18226437a2d9c21304223d52285c22102262b2a284c8ab1111141639187788a030cb423c9317122e110a27ec6ad0405132e43a8076892b14ac29a91028923013405b448f844604a40e344878f2a16f2222c691117910fe33983d18e2e207438843678142345c11b4365a43a490c12e432187c605ba18dc2150766057a170c1230436077c0e342dd8f0a249a151c1c7039604c434b427d81d218b211dc8d30f8907d639585f883df19ec36c41a98bba1b7a062c7470e9a1fea061c6b1104d03061a08382817f2014423407b897a12ec3fd407988620e9a01fc6ab0b6900de03c8cf5006e03b406180bf1f3e00fc6cc80f701f603bc7f890d71c9e01ec02a92c503de08ec190831506260a9c43d9043043e087413090c301823cea03dcf9f00f6410c16290b880f73b4401d809504c203141a0821f12e2433c86e85370e8201ec953938e818b098486180c1088a3cea060c3b306c24ab4150403f80f200fc05fc0370182030c0768cf500f2099406280f701f603bc05f8f851fa6387c0d48eb100aa4b140f7832104760bd418a82a705ba21ec474821f043a061c97e86bb1f7906a604a803b03520d04246821f12e24a547e5887d00f614dc7ec41a99f7a062c793817b1f61062e1d9811b17864ab40af40bf806e031407780f7018633d403c80bf1c664d84702818b1cea087c246834100764a5443e807b1cd23a442a581951d19062e13283ff05c223a496783611ee205ec48a40bf806e031407d80f7017e030406180ed19ea01e40c581a9054640a48018055064208ec1a08265090e05d41628f2d1fd2047c970803d076209f40e881f52622209c1fe87e108d611b41c180e710aa0d92151c34100aa123410f92c503de061c94a83150626411c43e8189007a4b2c03d41a9831600dc06280f719ea099406181a920220ffc17088e9259e0d847968175200506a613292c505ea0b7447492fd178605c40c393a72249062e01b80c519ea01e40c580fb01ee02fc06080c301da06a47609029200600ec08e834104ca121c13e81d126220ff47498f2d25c20ec423580e70546228409c42a384ca019c455893910ce058497384a90a124d3a13ec341090e40bc151807b04fa21f4796822925290a8e04a85430a6e406c80f88fd12e109f6132806700f63b6443e873b1156219c94a81610952039c2848521203d06a607d80c303523b848a48341043e030c24692950076047445080730d7e087c2468341012a03b412e87050e1a1c240cf81f70c1a02ec18b8315104d06a62468341043e4a5443e8095058a06a408e803b00f609f44b882a3032a417c29a905285470d0410f8971032a087c246834104ca0f8c23583fd05c2397c47492fd25ce124427e854b236509f6291817b043e12341a0826504fa3dac97083b108d60ff40ca82e11cbe471c47484a90a6a4bf48d692e70e7614720d4c21f06823c2c7648971007a3bfc03d8535032a3c320c5c037018a))) (q (ReplayFast.packedGroup 6 0x28247da912b08823aec0d389aa9413282454386c11521282635c86c7154121b6257886c9407069c7da49fd87ea27da4fcc85d07ea265c40949f790ba204a4cbc0dd01b2026c04b87f10ffa1b7c34f45f38be6265c4fe91c713ed265e04a809713f2265c21691fb13ed27e60d38a030cf6037406c80970db227e435c8ce88be7282442e83f522ce037406c809b005a025c8e48997252e19ec0d389f913ee199c35488150ffe1ff42908a0d0dc21b1c2f98fe30cb23f3a94bc85d07ea026c04b89fd0d421a743f891e8a3a31aac8e8529584b20672934c259094d498612c84a0a47747bc41751f18136026416e8095005a00643c391f085bf1e0c16f52278f16209a8ffc6b30b7547ee358824b03fd47e63bf87810f061f128fac6d910993aa63d287e49bff3ae475481d51bfd473635091cca3a31e348e851f18b7a16ec30b84f0a3db199432551c9885a025404b91c8a3cf173c4a3c7a3128e4c5a8e8c09b012a186c2dd51cd8136025c365869aa3931ab412981fea38f026c04b86a30c6a1a728d8c85710953dfe0d38faa9c5b10bc7164e21813e38820bdc825103a2e440bd84a29d772a4422089fc85bf026c04c82de9c5b0a241924e19812a025c700ce191c023aec0eb8e2c9c3338647bf51ad858e129a8bfc6310b7545ee12584a0a2cf00a406c816ea2a307640e98e20921310ac4844eab904a129a70cceab03b23862700c1d303aa380288bc1d71c6d445602c80b8a22309c413987faa2073cec21980b6a1ef1b7c069862ea1bf1bec36f50dd822a18ba86bc5cf095e1d0c28850cb823e3f5a861c0930b9a24ca85ac33704322262831c0f301fa3492830c6e70dd637c282fc14d075d417608383090171414e1128413038d4146088904f843e03aa823c11120870884075503f8bd2147a818c33d060a40be13482f2a05b408c8b99109205a087c80d502d892e122487a450d9fe203ac04b841c8997132c2865029a6361a0280fc751056d06ae107811f035533de07a87cd008633da80dc34108d5404607780390be21bfc31581d122213fc604c834701d53fa63c3877a9faf019496642dba6ca0b6a7e9c26505b53e3602f80349ee321544234ef78e4a201c3fd4cf78b160bf405292d906bd3396111812902dd29262f08a48956b0824968816295630e1421883a8955b0894209834708d52a8e20988ec952f10dc16c8416862f0c5c545c107017129d6225838d082d298635980b30405281e38987150ce618b24aac955094d27862f59206938f19d492149a584b21aa47c64955a0f21c624a9c6c1261e1bbc486c961131124261b884a691df0fdc90e48e987e622560a483a88d0f0a241d3459782a20fac1d444f58d52209a1bcc6a90c950c0609181c683b72ac427a81db10b623bc1bc8a9683b713d44a188c5060226940478093011a076c11888ef12120de454b890d0e3217bc30b8cf686f32314047808d060226940ee813512aa0de455a80930d0629847898a8a89eb225447a808d01222a8c4f0871d0e6609dc14a8303138d0c0655184f5152e1ab4558885b11de0c045458379156a023c049881114ea20043638a070d0e255c487878511d2209a27aca610126023c1bc8ab506022a2c3418953128223bc35884f50b2d294e3258a2d8fea1cc22cbc9090126023432984c509b2165c52948ef956219bc530430191de0c040a489e0942b0d1c23948ef8862278238bc34911cd0c063538ab106021c5c55643018d4e2ac41bc8ab5011e024444a882710b621741808a97145a08040de8a150876100c487898b261e29d22c9c6671e250c063538ab106f22ad4047809110b6217454b8a2d0602271c0598a53113624f44828ce5037a3bda180cab110ba28b442d8a97011a02441ab830111de23d44a789431546164c530471790b21c5c4134ce59562339442c8f6b8f06209a672c379011e024c0488ce50afa1e1c34e869b1f3e1fd43bc83491e8717ac3e24ce5955a1b8c047809314a617fc6738ce50bb238ce084862e921324245304a498972146a484ca49156238cc42d8a9710b22ab4300881d1e860de455a864b0c6a24245458a7512a21af43318dec9c6738cc09a8379156a023c049808d1ee22a5c7b58a610d621a8c4d28a8b0d06255c46381dc9ed73d0c7b54f8d8e321c4c253907909413dc65588811121a3d0c7b84f6b9ed63dc63f8864b14c13dae4088ab09e873d0c7b58a609edf21644134f6b89c62a8a7afc78b0fd93d0e262808d0126294c7198a610b2e25144638135011e02340ee89a509eb055c4f044eb89d6007c27a4f3b821202e2798c0590b4a3cb625984ec9e5320443f787329c6729247198a609d2f1fdc39b4e3386f22ad40478093011a3c4c5458e330d5e1aa45298a970bf61a0c4a989410b2938ce7898a8b06f22ad4049808d0ca619344848a7512aa2544363898912ba3ca44188e33152e1b5c37691cd1d2e17ec2d28a529c671fc4558885b102a2ac41bc8ab523da0fe47198a069e530de455a87f11562198c54b885b23da205450383f9145a3c9e21e88309e271a8c31a864c9e1f0e1c20e4f0d8d8e1a1a785c6350ca13bde50a8eef8876100a76cc1bd0401164e1bc8ab5011e024c04689090d062a2c3518651098a13742718a4914a617ec2c94ed185220eaa764c86106fa1f92760c4dd0ca53ac6088870f044248a2752c85f104d) (q (ReplayFast.packedGroup 6 0x14f406f80d100e2008c00b803b0236269c81291950c8219144818e85114e07440e980b71f9e169434b81c8914f01bc0389099007604e4453888326a2236482c82c52215240e0ec8902934f33042918a050c0217ec3d1935726b219e40ca85ef01c6037c36c86df0c6a1a8c32889a714aa4c144138853156d2956013801714aa13bc4299310934f295c41186350d461944068801726ba269c2d280b5084a357a4d3c0710b761a4c4d38e1d9c3a3e0c0eb8e309c3b07640e98e1ca6bb208c2138d5f0d2616940fc53598a92151c03891bca6af33042a485470f464d2e038818f23794c4641387910f162952982c78d156d470e2be8778956b0ecc19b8ab49ab7198c53d4cc18f4629de03580711981264e429934e92331e5405985be8f47180448c852f0a5a14c42fa860300d6470c6dc8df72622063c6a5811b00d614bc03785311b224c442968df71326038c06f8071032a29dc36f8d5b0a06082455587a310061d7419b9304923314c429785f50bf6180c03591c3123236e2982c8451b91264601380170f1a1e2c277491980d614bc03785311b224c442968df70bde038c06f86df10a6063c0ca8d4b1ab6046c104889f123237244228dfd0fc61d0c3c68a50923301841d9833725924d2c2818990913f200c98247a3905201ac0378d9100c24b2444f83b3123237243d188451bf94d56257856ea69f037c01181c912ce073a6afc6a501be008c30285bb03d6071a692c0e101be12042394d239a4634e469081d51a6d348e6918d2503ae357a691c1d903a6348a481c90301454d2e4c68fd6a69301c40358daf0a5e36e29a2c07100d6352c2978d40a66f0f94999d2ed26654c46038806d00d635742978d529ab701c40358d7d0a5e35da502c3fb12b628148e180e301be4bb436f4a059ab6281407180e101be0fec976933308e64c445269349143a10f436f912aa62319dc502525f884e4c426adc3f710ba28144ad88130ffe356c8e1934524be4cda9a4c67713e5497e037925f20fd4d1633b8a46a6871e2c39852398a6214f489751df8f2648e21f0c80107c227da8e1c07100d62acc8e085491bbd2ace298852f1bf5281650283fb23be456a502c95b0bde01b403583fb2386477c0d0819f140a205442e92152686052c559854714754d0e51f852d266d470e038806b0ad137e6038806b1bf21d0c6ee4d5b81c6037c8e14a5f8ffa297a559c07100da01ac6fa8d5b0cb2377a4adc3fb12b5297e428881092b7256c8ef9342940b1ff440087ff01c2037c40c921d10b211cc52f8a05156644aa9a1c06d00e201bc8ad91431e9241fc32c88170ffe29cc92fc74122bd477e07180df23be214436f51df81c6037c40a91c38ffa1b7a857c0e301a218ac92f90ad81c60344318878d0c55297e07180e100e201bc39d87c513eb27d485690990e7a42ba4fac9f523821cfc8e149f58e821d0c8ef495b87f619bc927933313ea493c9a1933301be038c36f86770cc2038499b8a5f08e644ac55993450a06256a9a2ca4d087a2872559ca2b087a2aca9a1c07100de4ce63ff88d294bf037c92780e30dbe4cdc337866113ee1ffc4ad93390a06297a99cc66f0cee28ea4adc0df01c61b7c0378a7d14da29cc376895b23de20b43a1873d21594cde0389142a14720c48518988a667038406f806f00da0f2440083cf13ee0e342385329887a20c498fc47b2633247c4c54a6188662982988c6a7037a07f2986c35105a14c16038806f0f5a1d72981c423104d47de21891f6a5ff108425152fb8d4e209a74bc793052a3a5c1d3524f8ffa0fec92752ef8e361d6a976c7fd249d0016441892f0a620012975c7750eee1d52973c32b0e214b8e1958f5aa5c3109420c52db81ea084c0eb867d11464e8c96252d984c20ce49c752d78bd2146a968c7230f0105fe429817ea59b1694965c4b30b094b1e088848d04ba1bec0cf52c5823a075c0d652c3900a212295fc32f01e62262348c691039d4ade05a80b912cf109c8fb48e3820a078405a47eb89821fea3f3c7e710361faa3cfc12d02dd0d663a1809304ca3d6c9c7896711c60d6448c879ea56b13a402d8736a56707a418052b19a024a2253ac42114e94a9e3d692a19006211a91bc863246d0d762b3835d0ad54a5e40083e510294a1e3359286a5131ab438a51fb87b22ac28d8c80508ae46c28f4c21f1fe145ee0ff81fd00aa02e238bc71d05ba1c5c3bc50658e361cc27f1c7330e62017c7964ebb89a2138401a4ce987de02240cf4aa180364e6a548c43d08f92a1e3348f129503016405e4a71813602648324a5b94b617ca535c09501321e4c14a832494b7025404c837105120c7250cc289075d282642e866f102917ce2f98a091431283685f8e6f05f243c2504c3f510ba280c40949f98cea23ba2f9c3f50be6218c4fc91e91407037406d809b01321fbc3ff87fd23f117ce2f989f98136026416e8aa6937b200c944499f85fa39222f9c3f50be628244cf8a5b085a037406c80950132025c8e386b103fe26f436c8e6d1f6a42f41ff82f922561234877499f8be6267c50485f307ea27e406e80d9012e29ac36c8a0294130fd4504899713ed28261fa885d0be6204c3fe8a6b14e21af454045f38be60fd442e8a090ffa204a504c42d07ea217406d80d908ea45ea4d5c7ff102517ce2f983f501ba036c06c809713f21b644fe87fd08ea) (ReplayFast.packedGroup 6 0x1d743d18aaf0dfe037c0118017004a166c2d585a924060e841fa8d27058a353c6b9815b09c60a6c18584252566358a6b9c0e1004a10cc0f4842705e6358e035906301c2037c037806d07c611ac6c98d5b1ab2363c6bd8d311ade366c6c28dc49a4f1d7449687a3155e161c2cd85ab0b520fd4901861b0dfe038406f80d11ae6349c9598d4f07060c1c07080df00de01ac03083e308d6364c6c18d8f1af6379c6988d811ade358c6e24d9380e201bc036806b1aa636246bb8d2d1ad2365c6df8d8583aa4d1a6c1c06f00d601842998d911afa37ac6998d831ae237246b1c3371ac5353e038806b1a9d349e07080d1084a0e0c6934d7380de01ac9864d638126172c79a4d5b80de01b403585331aba36446be8deb1ae2196419582090126172c8654d4f9b52368c2998da69a4f01c4037806d00d601846d18d851b4e35cc6a78da51a4e082432c80930b9603c455a8da10812101c6b18d930662432a557c07100d637d46ef85331bf528ae01380170b4e192427647a3925a1d7403587a314561bdc0c78db694571d743d18aaf145601ac0c78db89a7313fc4dc4a2b80d614bc5154aaf8f462abc3ae47a3925a1d7469c852b0a8614f426280710f461bdc8e047a380e2063c3d14d39925a1d740388d390dee063c6ad913f1dcf14dc8ab4d5b80e214c46a6c549228935262a491969a7334e40c78189201134e60388d39031e450a69cc5230a6214dc8ec87030e0e34e432391aa9a7346ac07b8027002e13c427687910b0e16ac413818f0c063ed44978e6c9a4336e42948dac925b17d44964cc18a8646f2557c07100d6063c6d749a7934e151c2a491bc934f46d42a591b88ebb01c4035875d1a82269c7808a958a923c1a4d3c75d0bea01ac0388d411e0a3c1c2a58f030dee24b65028a9a8ebb17d429180e301a201bc036875d0a6214ac29b85351e323c5c77e8ee71d9e3a9c78d86f7131e18c4315859b0b563c4470485cb125a00e40778a950e86330478e492f83aa2952414cd470a5a35123aec06b1a9201b469a8d3d0bea1d7469c81951a8e14b432c8d450dfe29b23aec06b1a9201b4118819b0eba1bdc414475d80d635242fa852301c6037c502898f14da1b7c36c86790a0618d43518a950ca21d74414d3451a891d76414806d00d634d4104806f1a76038c06880610c6218ac3e387ad0b3616ac6a68d431a420ce407891e68beb148c07180d100d61b8c1af875d140a17d46a28d49134e18c2004c92f25ca48cc44c800902c1269e035806f1a7601c46a08aaf1a9517d64d386e30eba01c403585f51b5e063c6ee49a78dc6269a2faca051ab617d2812c5291ba117d63ae806b204a17d46dc50258eba0d7c2918a0501c60344037806b031e37bc6fa8d8f204a18c4557c741125a2aba812c75d00d637da2fac52300d61d746da8a050a5217d46d64fcf8e361cca79ac0431e693e0e3598f089c6301ac1684a2b831e36ca4a4c6c510f9229e04989808ebb1d74453835f0a4628144a48e31031e3e0c6ad8a2a9f07148c07180d10a6a47548ed892d0c6138c6291854b0a6e063c515c0e301be034403891bb236a28ac31849498eba229c1af8071129238c42a58f83031e061c8114f83831e03dc2a1854b0a46281407180d100e2464c8da862b0b0e16ac741803926f621fc44580a303a2008c00b8e851e130fbc0ad4e8582a22792718ca051ab64d2a6afc86112d525263ae88a70a5614dc29a8949031e469a4a4c5350a6e1d74453818f1292061c81b49498a6a281429188a70eba063c29b80e301a20d7c8ea862b0b563a64077859b239e172c049806f2156476c0368d5f01be018455785030e862ad48ee89492311357e0c78f768ebb229c1af8523140a038c068806f0eba14ac29b85351e2e3b3c78d8efd0c6218ac2cd85ab1e22382404985cb007203bc4968d5f1e3a1d0c5574d5f9e3201b4753806f1d9e33063ee8edb065633040ca8ec69983018410492c0925b038c06f8a2a8ebb229c1af8523140a038c06880711e023c1478386310c5642b42a585430b0e3c0c77a859b0b563bfc701803901de1d7478487dd125a3b5a515c89f0dbd24b606f8071032a0fd41f18ebf14624bc423c8eec8ebb024c0388f0700da3a8c0378ecb00c21e5c19c873f0b9e1d64764819514563afc119820912591d663ae87ef0eb1229e03888a7156f3b7c29b8ee6914f229c0c48a5780e223fa4d3ca051ab523fe47f854b0a6a4512453c06d00d6229c0d048ffa28214dc8ae48a78a46281403886790c8e221644285430a564512442d12f0a6e44e23d1d13f0a5644ca35fc7df05a9180e06f8023002e07a4959842302b50d7e2918a0500e201ac3d188a71b5e151c91c914106be3b7c2fac6470cf10d7e45380710f4601ac6d79239228601b47a0806f20ee17d42fd86030c02037c09a803b0236269c43e887f110a22ac44592a511fe0c6c8918a571cce0d7c0cc86bf258d0d7e03680711e8201ac09a806f20ee0344030801721ce0cac1af82f5017202d42d2913d012624cc107819903c23eba52bc06b00e236bc01d813501be01b401280a312d207440ec81d705ea40047d78aa3258e42dc17c90e6934f01ac0388daf00764dea453c7a300e201b49ab88a71d46269c7b248a78f4633049ab854900e2229c7834a5580724aec05148a78a46281430185fb0f4633049ac8679032a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c403580a510ee229e6a08d470a66352a43bc0a510ee14dc29a8f1890ef01c4781854b1e0d20a6038882910ee3c0c2a38f0090ef14d42988f14905301c403588291a81029600480a506b201c443b88ff103e1adc29180e301a201c4037806d058a061c38986310c561f743ac88a70a6e14d48558f7723ba196c3a18a72914f01c4037806d0f46166c49c854b20ae408c7b19097237e229c8d7493980e201bc03691c520b6426c7b390272366229e2ea8339114d21de40f86b70a46038c068807100da01ac43b81870e2618c43ee89391bba268e6a98d770cae1b9c536493980de01c43ac806d00d624a46ac8d8f1bf2196c539492980d619542998a6d0dce35f243bc07100d61c366d78db50a6636e2052c52301c60344038806d00d602940218a571b5e36d429387df1b5a18c42d492050341010e03880430e1a14d429891528e1b45042a3913e814b02941ac45f580e201ac4dc8928814b00242fa84990a46038c07080d10fbe18c431682c50706216c386858705ea21dc465875d0a6e14d42d5903720da029474c492da66a4d42465c00900da01ac4578d590cb629ea457c0090caa29ea43bc0d10a46038c316807100da01ac43b8ddd1aa6195c53d48778b0e01c43d185ab10ee152c82b9023014a3a0a43bc071204e416c74380a581ee00f49a8933501491e8e3d191930a96465a3d1c54119811d7629585370a6a469a2fac6b70a46209c0c38713215a0d6224ac6b700e201b40358d771bba41846a9865714d90d66038806b06b2259424a89af1bb5125629985351be50d661ac88af135d0d66038806b248237da004c5230bea1d7449687a3001221dc298852b0a6e14d424a835923aa148c298852b0a6a125429b89a300e2469c2d4882714a223fc07080df01a201bc0368493058a41b481b90ab1eee00f407b820926f621f44418939119e08dc46583830fba47743a192d89197109418a92b31d3207547f244959196469437a919e86b3002443b85350a621d7449687a313460d648a981870e310d663ae892d0f46002443b89df0a6a14ac4d180e101be01bc0368a510e260d6480e91351eba424424a80f7041225b4195936d076245ac692848108d62114204840723523f1c86685d30e86023c1328f5a86b31d7449687a30012268c43b853513be2944389853701c2037c038806f00da23fc81b90ab1eee447407b820912da0cac9b683b123123494240846b0d96211420391fd23ba438c8e785d306b1294637f818722b5277e4d189b90a6a14dc2958523104e16a48d349b98a6a22be29b853123a921de3d1800900e2269c49687a3001226e44d1852301be01c4037806d0dea1bfc45791411ec6425c81180f7041246f42a191930b52209c43b9109065625b49b683b122e6120497887e50eb246fc39f87cb155521de0388493058a415c01e807100de425c07080d126f621f443f893910ee277c1c187dd237e1cfc96c49df84c20bd413d48af8f46002403888ff0012152c2a0892d0f4626e437f86f51346148c038806d204e3d9c8cb80f704120f8c2d4882713be45dc69288af0d9647f48d949df80da01c47b3820901ee01bc4e2d2dd213522be03780712136038406f848108d64bc420391c521a6173c45745a981c603442d489910c5926e603889b8934701c44d189af0dfa26e68dd854b238126be03889a6934714c429b853523b61bf48ea499d842a4db2004c7a300e201ac00492411bc201c40358929a48237dc038806b248214b46f948cb804e005c324830b8d5613b2021c07100d636bc6da852d1b65002649687a3155e01b403586ff034224b43ae87a3155e1bfc37e86f50bea148c07180df01a201c4037806b004e008c00b830b0c5a010c00485330a7e36246bb8dcd1ac613b427789911a5a480c46587dd0eb2378c39f8a510296268c04f81d5138a35a447dc425038d232e035807124061bfc6bb806f1b1201b46a986fd01be008c3f28d4f07420fd414688cb1ad207a40e3840d0812365c1f18dbf05f20ecc4d748cb81e201ac038806d1aa608240378d8901c2037c0ea8237119a232c967892906c206ac6df83fd11f50e860378e308013148c37e86f500120344071862d00d6358c699400980de01ac6c8804300e201ac1d08de10a460344071862d1322480c04686ff00da01ac0308d5d1afa196410480f1133a1f746fe83390ba61d0c004499d80d61bfc6be80f100da357432c852313221bf43f28da9133a277c6ce82f91371277e070802505e610343ba8d5a933b01ac37f8d7d00da357432c80df084a10cc9598d7103aa26721d0c07100d60d9e6f085271bad00267eb800900221442021c07100d637746b9806b0dea1bf4068852301c618b46b18d31004e005c2778df70dea1bf46c283a10dfe01ac6bd80f100da356410480df13be0bd421292b31ade07541b38043051a36024efc06f00d6363c0388ddd0e821bd437e8d850dfe35ec69c8d4f0fba1d644ef4d3980de01ac6c780711bba1d0441180f1011a01b46ac820901c200941a8832b0fca34e417c8d9b05e6103421387a51ade07544d14d398f8e018469c92989b0b01ac0388ddd0a46209c6fb89910a52374a6b1c0d1002e440c79d878f104d0c2e3d1807100d60c2c6b18d839bba35ce6e985291bed358e1858d2780e201ac6938dcd0a7e3782693c06b0a4e14cc6eb430b925a) (q (ReplayFast.packedGroup 6 0x16be38388271036038c06885af1ac618b2386c52f2049192600480a5008619240358529031e34fa324c06b031e352a1acc8b326f502963868543014a0d6432480711e0d0d66004835890f31c2485648779a924642386c071001202948978043031e3bd22b7c78b20c91256038919686b301c444240a5801201c44428043001214ac29b818f1df90026021852301c603440138017092a0024276864706b214c429b80a51e2d0d660358523004e005c276864701c603449a28d45014b19a43154009814a010c0c78587001212542e880a50a46010c35b80e101be034403780610e1a15bc3558879042e196c43b85371e2e3b3c2d4859b0b56186c38487071e2238247638827012603bc1ac8929156a3adc76d8ef3081212641c18a61054521de2c385d100de01ac0308d451a76352c2cd87411a8625ec257887690f301ac03688788adf01ac24a800900da15bc32d88799a6a14dc753456f8e1a002424a80a50a46010c2b7853710f1126624c909e90f315bc2c385d101c60344037806d00c23c5c7678ea70b3618c410b8f11012612bc43b90d71e3a1f744948eda90ef24ac2fac9350ae115be03585870ba2037c037806d00c2008c6a28d351a76169c2cd85ab1a8612bc6a5874112f624ac49a856f0cf619f469b85f503920654101470d892a01ac298852f1a95181e43c8606892b01c403584950e1a3c0454a8d4090530984150470d814a19260c780428a0310f44174495814a010c0048523092a063c38180710b521c1c4138709004e005c75f85010c0719a427645f581be008c0e784270391140603580711a8201b475180f7042e1b8c35b80df0b0e166c2d5861b1dfe380c04985cd00720d647578501054607446c5450180d601c46a080f700da3a8c0378ecb01c2034403083fd0842109420483831dda3b5c1d98500892b148c2d48071014a010c00486b701c60344318862b0b4e166c0c78eff092a190434b85f514da2a0c363867d153a264c75745f58086148c00486b7014a01c407180d10c56063c2cd8eff092a16a431885a70c821a5c2718a8900e219f435e86b91d5e264c53e449587f619e2052c5230086002407180d100e201bc0358027002e12542fa85a90c9213b42c3859b0b56029476f8e670e1a18c441486030d7d20a6038913d0d6e3ebc34d867d14b91c3603580711b5e03bc38487072002209c301892f1f5d02962fa8523004e005c32484ed0b3616a424a806b0086002435b806d0e1a34f46a88db10cb620a438388270c06359434d80a4905301ac013801709da166c6d885ab0b0e038c06886311b7212bc035806d1aa2085c0378d870ba2037c03080230e8225ec49589350ade19ec33e8d650c0607243ef81df1b3e418c973470d8012192403685371e96196c52c464980d6010c0388647156e34f22fac06b0bea19247738db28c9317d429893488beb01ac0388daf1a9a44fa24ac523008600240388027002e208440e864509da1aac2d386a50b464d3c2fa84951dbe44fc89e8faf0cfa062454186e9200117d60358821004e005c32284ed103a1a949a785a30b4e1aac6d98d3d1b62359433e818915061ba46ba44959042148c013801700861914276881d0d4a4d3c2d185a7001201b42988f4522923ecc32d80a58cfa29a2021c52301c603440138017014a010c24a85f50c92169c27686a90c551926038806b0c9236bc2a0912e8c9314d42938dac8beb125402180a50a4601c40358ee51b6a4504515852b226912560528523004e008c00b85f50d561ab435484ed092a3c2432444958046005c24a807100d61c346a085411de91c3629a85271a7d17d602180a50a46038c068806d00d618ac35786b30bea298c0cd83f924291926038806b1a8e3c0c2958efa8beb0294291804301c6034431586b30d5e008c00b849582b60fcc531435981ee24ba021c0a500121adc2918071004e008c00b804310520d640c385f5092a1c348da853d232619247c184ec8e1b01c403685410a8e46447b086490cae29621acc18707a102961ac806d0e1a21dc29b85351eee0024052870d10ee14dc29a89df131a44724efc06f215521de386807100de21dc84b854b213521de386807100da21dc465cf630a963d9a43bc0a50e1a01c443b88a7a212152c886487786561c3407c8009042e029443b88cb0d6e4aac9b683b1114e195c1fd8a7a914f148c0388f0322e6229c4d18827135f16a43d149a381c2037c431885508e526362e88061042e196c4c6892981f20cac4998fd710fa4df2465c8cb0a46038c068862b00de01b403089a30a6e1d7488e90ab1eee166c2d580f90656085c8e789291d31268e465852301c60344315807100de01b403091091ec6425c3d180f9042e0cac2cd85ab235e3a0c494d0c3007221f49bd48cb80e2152c29a88cb14da1b9c7838187204d232e33188af87f62a6a43bca570e1b01c4035870d10ee029400488af1196061c494807100da01ac4d148cb8a46038c068862b00e201bc036806b00c2369c6ee8d591b1e174410b8df70a521d046e9859b0b56379c698897b01e64b9a457c00900e201ac4578ddd0d6e21dc45385231bee14a46e985a9104e216c46548af80121adc43b88a70a46349c2d489af104e216c45749af80e201b40358d53104e195c42d8a7a927314cc29f8dcc914f207c0c3871290ef01c403588a6814b) (ReplayFast.packedGroup 6 0x1c429180e101be0344037806d004606544d381e3004a09742f8861b241a0c1c21283e3038e11ac0d582110a96426c7b390d3031645da012c4330049078e07180d1240a1f7c318402583a201c44d3849706b20b6c1a8823101c2037c068806f00da00941c187df03c6109c1f182f308d606ac2a5909b1ece434c7e8934722ed06ae038806f00da3d8c741902d212e03bc0d542db80e20b6c0ca833486b3037c06886b3247d0cd64d385ab0f450cc60f8882685b7034400b80b7017210cc038852301c644040ca89a68357085496e407580ea01c4676407583560cc453b854900ea002407b803b06b20b6a198c6e306bd0b6e038806d1ecd06ae03a833514ee002403680711ec2046c07b803b243101d619a8a77001203dc06f80d100e201bc0368023002e07440ec81d300ea42547b08e811f9a082405a81c705ea0ff40d5894b06124154868935104c20cc416d41ab8046037c0e383fd00da01c47b0806f212a441c1b088d926da21f48b8930120a63f4c868407594ee01c403685491ece29dc2a4807100de426c00481d114ee15240d581d900e201d474343198d4a16ea03ac0df0046072403a8a770012034400b80b7016a0c644a583090a9214f403885ad092a16941d0905b21a6024c28344958a9214f424a45ad80e2171c2e183a10b4a1a4c8ca43a180e246ca18cc2090046037c0e3854901ee01c41b085ad07420c642e191b28b5b0d840688017016e02d43ca80df0046072435282090a7a03dc03885a50d2643fc8ca882712da1ba42e3936d07620c648b289a3131d0e860488093219e104c9b6916e86c301c4011832b066e0cc487a905321650c6610480f70076018496041ab83a601c47e84075866a29dc004807101a201bc0368017035601d40e881d3074214f42a483611c3a3e4c7e180b7016a169418683191f963e747c580930b863c94283c33113010e860388e810b5a3f3203ac33500ea1b8c53b800901ee00ec038806d07423d841acc20906b10e8653b800900ea06ac37180f7007601c4036854906c24dec44188cf046e08241038f2486c301c42d68e8683570cd4412881f00ea1c5438c882314ee002409a852301be009c0118017013a07640d5842703f2073c349922306c214f430181d901ee01c48c7858b14a90d86038806d0a0e3d820d5c669133501d619a85af074229dc00480f70076038406f807100de01b4030937b10fa22ac45a85cf212a3d847e6897703a606ac03a836107620ff423b846b22e1173e1af88ae874329dc03885ad07423a042a48e868b5f002409a806d00d606621d0c00903b216b41d0820914ee03dc01d80df00e201bc01185af06be425428381c7081a1024868917106624db2283c06f00e2425410480f701c2037c0128427086610b417990d106624db4955850722e116be10480f706b10e86004807100da3d047b08e0b06be0e822d6c0df01a2008c00b81eb11f602d21d0c0e100e201b401281d91342109c21982f313823ce417c82fb1e7a0b147974335866a08240368071041a3d9453b800900d604d41d086f703350e86036807101ee00ec29180e301a218ac2c38f670a863d649bd85ab10fe382c44588b2866b29dc00480f70076148c07180df01a201c401185af0c5642b43188587066a0e842d685cf0d661a942d381c91c3a175c2a186c5111a22cc74346c581ee00ec95745d781c2037c038806d1cf63d647e188b30236223c4469165259e0c6a2e7c58701ee00ec0388061104e1f7c3ec85cf0a864dec43e887f111622cc72e8e891cf60cac2cd86c51cfd173e01d8e87221a22cc99a88d88b5b038c06885230c6242b431585ab0b4216b407b803b00e2018441387df0fb224a419c85cf0a86463c4a4937a8b9f0ce407b807100c246cc88686c50bad0e8607180d10a4618ac53b8071001201bc1d08e410b56423c2a1909a874301b4038806f1e66046c07180d10c56161c07b803b12050cd619a852301c603442d7862b0b0e29dc00480f7007601c49bd887f111622cc6694335903e038c06885230b5e18c4856862b14ee002407b803b00e2038400b80250b5616849bd887d10fe0cd418c92b705e6343401d807100de01b4030854321363d9c8d990d3023624aa19ac81f01ee01c407080d100c2005c01283a106ea1f7495b82f3066a173c49486c5231e150c8d94929a332150c8e245cf86720cc486a433580e201bc0368f33212641bc81e909d01260cd42e789808b5f29dc00480f7007616bc95788cc8b5f1b8c53b800901ee037c038806f00da008c11b81d103b216bc7208e1d1c16071c4948409081a39cc0c58e4c9253037c0e8802300e2002453b85af1c3a072435081d9026a148c49485a91cf6150c743492980da01ac4138707033516be0e8806b026a148c068806d002e02dc35585ab0b4224a42d7819a925303440e88017016a074c07b803b01be01c4037806d00c2008c1868319084a071c7e58f8b1f3a3f0c7c98f25095a4d4408d892910fd0d7e374835e925712b449448b383b222ca494c09104ca21aa459c0f10145229609c88a511711c4606f802303c610240e3430b804e005c354830a8093012496d4649808203c448140a58fea1942021c6af09c6004e5168650801b1d0419580fd0e221444006801325c50026052800900e201ac0218d211b5d010e052804300e201ac324818f1a81))) (q (ReplayFast.packedGroup 6 0x106247dc80711f537b602b80b69bcf17643874de385661d6a6d4c109016d369e3cb92669b4b17642f287e89b4718f40e286989b3b1184402884a9b3746048b9852522d5364e925898a9b1f0a3418f49299252212a6c5c009148533062158cc09b0b026c8f2864b0c9a12cc0a180348cff1b1c33f4d81900249c26bdc0e708e535ce04d864b0c9a12cc9cb49158d5e139448a4d6f8cde19326b1c85114d5292e0048a4a9ab7002450e4d59868e353e11284709a9b25446f64d4b90b6209a6a4c23d01d5350e2308d429a8f21549504d4590ae211a6a1c805109d34fe401875e898313049494ab584e62ad269dc4db20c934e61e68223844604a40e44d37822618c2539c45114e534d638d8d2094f70dc453d4d338f3220b2698c0890acd349e15b82d29a4b117c1e64d218ffe1d52686cb27087a2c52632d0eb1fe61ba487746098d7a1b0463246038c061822643c6c7190d33b642f871490ff21fc0d04a7390ae29ca660c371064d2ade30d87ec956b09a43994aaf80be16fa555c4e7052f0a5c39b4a95843603aa544c3df07912a0e00489d094fb0a343994a7b851a0c9a53bc19d0aba0662539c775109929ae3fe884a94d3048c0ad4a5d843609721b9c373064d2966995882e94af08ac0b7416581220592050c0fd0141001607d800494ab023495f4a5180ce42d23d1c5dd21ed1afe2f786be86b31e241ac470d8a6e1c323aec75d0f451c5e4118716914703d44514a2d86824142515c85f267928263c6932292ff03f44bf49fd8d5247b24c0c6a7130123fe35188fe89f3089c27c489588622252184c107061122ce02088b292331acc48c49df8d5647c21fcc3f91411165e214859691d310c447449c1869a407a4dcc22d25e126be08491028be308842f849a78f1625c24bbc06512ed25a6077896893471084924467190b619c2455c857115526863c28e3a8beb089c2fa415f868e057a4cec42f14d5266e0a491fa9327214c9534445844e11124c8c85124b523761a288dc931f015c14d498d811215924c0c1bd0d3525ee0de86990ff210724b2c5eb12b70d24075494982961942497c5ff0dd924ae01982b692531fcc20b492184b21c4a481c253251123fe0de85ce91f70e341e548d987f6206246bc7ff119f0fec40948cb8ffe27f2457c78513b922ae22b92c2914f041497a488f8fee1d6a444c71d0f0a1cca442c7f9079d220e1c38423083121fe7ea81a290f3042405d48458bd608b442286dc90ef2154425486f80b6056a012c025222e3e22388c6a90c991c1e3b08cb48d8b041c18983828d7f14c416d46918e361d52301c603248118263018df312ca37da301c9b9134d17d609886908baf098419b82a08923040c24845cf8c6a1a622d7c227060116b63fd92350b531c9c01a450790c21fa2264c1310d2a073a025c04b0a76132205fc471017e11aa27cc5e30d261b7224bc42f1d2d125642c847f87e6204a1d0c7870e5215ec3bc4361845211ca1afc267056d0d66175831e866b0cb408087cf0c110c26184830b80b202d214fc6b3040502860ec80a084f71abc32841e38f4a1d620d5c5d11fad028e38180a282bf101c47340a38e0e209a030c853108d002600483fb07de2792012c1d903a6388a011c7f10ff20f4a004c06b004a00249a48db2801301ac01280231a420024035806d004a354408d806f1b0e008c29180e301a201840518d2903c6161c2cd85a71b62172c25781ab0c6203c46ba85f5115a0c6c0af8dab041e359438886be82bf00940358061001201bc6c3806d1aa2148c0518d2903c6161c011859b1b62172c25780f11aea06ac2f7811b01c6037c18d81611b56196432d8db51b6e256c27c90df0cf218d4302883f0e2242ba078c041011a046c10488b301e2223444492cf10de24cc14f815e835716bc004813500da01ac0d541e3801204d429180e301a201b4035862b0b5e06ae384819e814716a407180d1002e16ac315862d2206217c1858826804b008c29180e301a201c42988537004a03bc07b888511fe455c737900b0b561c24315407591ae09ea012c00900764dec01185370a62148c07180d100e221f4490888511fe455c2d787090c56161c2cd914f0b9612bc2b8402380e229dc0128885035629dc0048071004a01d401d852301c6037c0688023228a152489f85a90e1218ac31885870b4e16ac73380ef26f621fc44580a303a2075c90a8faf10c225ac0e341ab94ee01c447f802580ea29dc0048071004a0d7c453835f06b201d40048a7703c601c429180e301a2005c19a89a7035618ac881920483c70d8408d80f9026a148c07180df01a201c40378061134e11fc24a81e30a96426c8d9832b11b221f443f88ab11160c6c8bb848920220e848e041e381f2038c06f80d100e201bc030909703c646bc19588d9091221f443f888b20220e848dd4495804e005c2cd91fd1e2613b223fce870a963a0a1d0c21721850d86038806d11950d7e0ca807481430bf4050435980ea29dc03881950f450c1e1ab847e83c703e4038806f00da3d8c84b917306562672012c025092e148c03881ab10f2078c16dc8770a7a150c8dc41e381c20344013801713220e0c3ca879309dd06ae2918071135e269a012c071026a148c07180d1004e005c0128195134e1e8c31584ed09de1c1432687f503170b143994025892e0d6416d83510462) (q (ReplayFast.packedGroup 6 0x6ec84353b58dbe1a6a9d9c33d06861dea9d8c71d0f163f3c3d290310ef54ebe7f189a0a74b4e944d353ad867a0bca6c9cd93105d469606991a49d53017c39848a38f163aa2022c04511454e9e1c383a8a74b1e2c38e8fe323e14e8e2598034a73f12cc6d28584a73b03a4179539b8e3a1e2c3bd877f0f524e5e7928584993b12fc2c24c85991632143608c9ca57f034c95f53958c363cea5ffc149033d2f565ff843917a94e3621d847ca3e31c743c589a10efe09a49b44c6598ca11e48f841b7836e1a629c5d34f0286109c0dc813302fa07f29b0c7ed26c21f929c4c16b045d2eae403935f0ff52e665cc8baaa70b10ec5c4538189624d929bfca5703314df63c5936913414de61e7812d0ff54dd606a80d308e147068e08ab323b14dc629785491b5d4db60dd90e2a6d71ccc3fb83a6a6d31dfc3d582f28283050401a536587120e2c01a535f871e4d7a94fc059253d4d8e11581a0a6c3177c315535f872200d29aec5dd0c55319e1a682b697572f942208baa8c131824633535983761a729abc43b10624cac201535182ae0eba0d9c1b3027608f40fc534f8d62479401a81430c993a963568ea4a697080c100823d039d4d2611e822ea68f02cc8ff534582920eba99ec7f90795296621d8a5908052e3e21d843d171d43b689490ed08f2401a633cc670d8e31aa5edc8090ff52e7e5ed8441173d2e6621e843b17314cee11583c898c731442fd8c62a6471ab46a54125824a049c3fd4d498ffe1d6a124c2491a91121e3598486a63f1a9c34b531187ce0f2a986c71d14fb1e2453e50878c7a1a625a2cb450bf62cfa226c44d210d4c1602b80b8a603179c2b452f58b3e209a978d00b21e211e489652e7837a1a7296fc0d501a611ca96dc2ab079d181e2e18606a5b312c428e4d2f87d234ba963c34108e54b0e93883a6a58303dc03b50298d8e40a441652bf81ae1b8295dc42708ca06d420c52b38c2e4e2a955c67514bd187630e860d01d54a9e358864c952f2a5c23d52a5817207fa2d4c7250b513e767ce8034a52706f420c528d89a61942939c3dd1deb218477a527185020a3c01a5267869e0d2c3ac525b87ea34ba925c78d0b7d4926478891a9d47214c3c68ea2a483214c3d689930fca41e43f1523f82021f3491dc32f25313a8e3d68ea2a4730dfc31287e6a4331e344b34973a47625ca90ac6c7205220c2786c6c71e1a4c6c79351e790a229ac8f386d8a40b02bc14f51fb87e2205a8fac3fb102d320e35e86c1190535be0a58d6ea3e31ba489351ed8f1a3dba8f3c851132217ac53551e18bc61b628e2c3f125d946ce1638564a35f01ec29051a9a1661a728d2c0e70c55466686e811501d20e0a8cac0e9069245fa8c7c29107de48c28bfc85723e945be4018848a2d7039c317513d870e445e1f788949b4f25744c38da6a21b0a4439a4da78d82369a885d0e3220f016410051039d761cc2880c7f31025285620e8a1508311f4e1ab87d29987065466150ff867a105a87bc0d70dbd43d63c58fcea1df0fd40d14e3b8f1638ea871c1fd0402041405c50df803a00cc27650d780a60b4286ac2930e71434e04a809b019e03748bf4021812e008485750c3a18631ca81bd1d5206e1ba48ed50cfa13a105a866cce50339432e30f85baa18731a43318c2ea16f19bc52f4b338bfe180459949118d62052c48891150401353699886b91a9942d62f185e514e542ce2f186de96c742cc5b786b916c542ce36086bd16b142be20c841b01324272856c0970132106a84fc81b0e65404e80991830dd6405a809c6e70dca404a80ad01523021ba48c3509d87260e5401a509b812e0254100509988a21282849c1090c61424640d8848a11f03a436c506f90ae1144425506d8ff21fc423083cc9f8f1ac47e350638576204a830c6b91a9a478282dc06525bd41661fd921aa0af1ac40a5866d0ca53c460a58f10a0a3201c159871b0ead40f698f882ea05b1d6c3ab90278bd2146269dc7911a7540963c889668a03140421e931ea0471e4427190649f8f19bc7e3491d85fe033448e847aa03f0e342308418a03b0e342308416a02319dc90d4e838e361cd2539c8511d0524a62108a7310ae24a27f9c4e31fa71e4439846ef84661bba7e3c14b0ca53f0e33788ee9f5f20843f14f9d900e3e4e39387fa9f17015408380b499171b1c35e8c8a92931ac44a44f898e421cc27c1c6af015e13942df4f6585821f9a009c14b00253d762a2853f0a6646427adc7f7082d3d6635186350c963c4c259805d09dd3cf639082830e653ce63e887589e6b19b43264f2f8d4618d402f805b0ca13c963c584c09e3b1e2c7184f1b90b2233a78bc38d10021fea78ac8250b7d03c603380f09e23092c1014da7905a369c3764f0980be13c247dc2b311f53ade3558eb692631fcc3fb8754925311444944923924624c2783c67711dd3c1633b92729dff070c23286990fe2212a77dc37f0fd9366639c873309ce366277ac37d093d3b9e99d87ec9dcb0e3476dc807079d378e4038de29daf0dfc0754ecf884e209a765c8591d2d3b1e30d87149d6f186c3874ea786fe4e02751c6190fc53a5e400928c9d071ff44234e7f80ae02f24bdc6a7084e25ea73dc8610fc51fae25f87ea9cbb3f3c3ac82b90fcd38ee13b8fce9c6321643f14e0b90260afc3f24e098c421f8a6fec5e501d537e6210838d0896) (ReplayFast.packedGroup 6 0x2ea66128be308822ea257ec2fb0b1a2bf203bc0ef00ed3afe2ed851e9d7b1abc3294a91a6322a4275ac3f710313abe38781130e2538be1ee849c9c37386c0eb81d31c5d386e70d81d91f01380e7578e029c0f381c75a81d51d893ab675681d51d793abe75f81d51d5d38ae71581d31c2d3df60eb8f7ca90f00b427753878e3a1e149d99386a90b10b40ff5483a2220bcaa40c22508260a8aa3fc5e3259551f625b84eea8f7444447654798a9a21caa3bc0d301ce18b2a38c6a928e151be00d946ea8eb089c0e3547380be00d426b945c877b0f0c1de849ca8e319a438c4e138122023c7094363865e0d8aa37c03109dd51b60198031072e48d294dc09106520bdc94d546ba0ee0ecc891501590b61c62809d013202951a62f084b90a41519e3c58ec8a8471e14a1154658afa1812a31c6a10d961a626f3c6c91bce1a5aa30c151075d2c261ee83cb079e0b54229837b03ed2bf65848afca8bf092c216925aa8bb017c14d4b0d90364192584cb0d1612516e1f88291213e0e9c411881f026e1cca84fc7f30fee427c409544f87de513aa2cd365006a04f41d45451a3ca5142a2bc7590aab155416a545585221c6c1d3945390461ccaa28c1510cda193aa27c78b05223cf49008733075612dc02e813d00692ac60ab8ab0a89b1a9c7b7544b8bc61612a24c73126d2166c9d254478e461d5aa22c6310aee16f26d2cda50f521de2a21c7a90ef55106412864ca87f090ca1ec455093924162148904a8770a74167543988520a4448254378b061a5aa1ac35b059d50ce1ef824b09390f561ea927a920b0f54065479b8f3610e445f8905080150c602f93a29c671684719542f80da42bc0948034a85b1d0c39f9144a5a7086c04b811325a50cc610d81c683e707cc198542b83ce0722a14d243103221643184acb821e01ac1168acaa84f02641a280ea84e70bcc13987788a1322cc2848976a84b04242ec85a1016e007c2c254238e3a1deaa10c7a70fc9507e3d3877aa83b1a8c2e7507da0fa0ecc894541b80de01ac16949eb8e4622da4ebc9d713d528ce3fc841893af28cc4ff86c113ad4e3698c938c946728144f247e18fe61fc40de8de9084e1f82510c9ff146228143fe8a330d822882a0cc7f30fe21a644128418a74f0f8c1e4539b884e106266ac6b119a94d160d393309e6b1ac40a58f34a66f19b47894d8b8a56468a54ec009147e1b045264a9b8d62495a536c4dd2685290e1fa81a093ff27fc54d4a278fee1fbc1e749ff93fe28140388009148629b432d865707f619dc8a049ff940a038406f806d266e493c4ff8a9d268a362c33b8f0714da289c2398655087a3d4a9a2c3fb00e201b47a040018cb6000298ec7a7134123f621288fc9a931c6c038806f1a914b9e3448778916f1e2445b52c98f1648ce26e906494f708b44dc8d5f08e9175e130931d0bad02862158a7a80830104050509990ae42628f5c7832735121e0598486a10f10c49a24d2f885234ba72fc6a725cd35be3588d6e9207218c4814aab8f2a2aaa535c7911cbd0d662128358934b2144535496f8d4e421a2dcc423274d16de40091ea89970194964401190c62692002c5b9104216da000c0050a6248cc4b780110002132a474d36511d1500642a86a12801505e392851894d71ff4423834f14d550561468fcea82719943894687885e1a1aa08c8030f862122a07c78b248226f2a06c7311e7a3aeaa05c42f104d50260b7838b0751501e08993089a2f19a438847b38f66345aa02c343208d500e22d845901d524863348920a8031b2c38a5099884242629ffc6bd10614ff63bd88dd0ebd004e3c5801308620a441f7936aa7f710ec81e53f9812a026c2de53f7812e026c34e4d838eba360a1e9c81f0fd9038e1e682bb07a5004e07186b30f162d542718012a7eb05a41e753f38596180a9f8c36d0f621f9a9f3c7f10fe604ca9ecc78b09ce43529e6c36d0f561f9a010c427012e026406c80db1ad60082071c78b01c60a344b85397900e0acc8165395820602e29b6c71f09ae1cc26c2c19304052a0e39c87330e3e13b2071d3e70f16038c42f87ed16aa1ac49b693d9272a4f32071cb5526da1ac49f393d90f163cf4541881f0fca1fb49b0871d26d226bc07181130e6247f46c293a30c8e06ec0fc4a83a7b22d549ea8a829b2710ec6c9536d8f1613a486a4a838d621e2c38e87310e66135c2748283272e2a0c9a780350c8e4db29f7c3c905721ccc9f6c7f70fde0f329f5c2ab04e94fa60ca819305a54f9e1b6837f16aa4f643c5871d0e621ccc26b84e9222a0a0c9cb91f10b022a0c8e386b1269e4e8c0758647210e06ec11081f8a7cb07e49f1cce503314f8606c86dea7bf10b412984fca7bb08b423853db8bb218aa9ecc78b084e1c74398873305260a0c5aa84d727aa2a0c9c553d787c60b529c5d09d27154f56358814b21354e2e35891e5271600d2613c21b039d2f565ea8c26a7a7087c0fc40e381a2038c31553d1806a06e485753cf82764e4a9e6c14b049a19a438981f90bea19329e5cce5033d4f2610f8a14a78f0e1477b53c58f561dea9e1d04d1cde0bec85f4ea5884e3a929e0c4d70c6e19429cdc7a50ef54e5e8f8939b272e09a49ce53bf91ba3ce29dec09701321072858c81f040541063c58732933f42c44cf9040a747026c9d153bb8dba13e49dcc22d08314ede40f87e4a10f)))) (q (q (ReplayFast.packedGroup 6 0xafc4e24139823a1e0c42c87ed0596451208ec78310b21f8c3d48ee70fda005ca4694df023a04340758227035a04e40cbc2c711120b2c40988190fe219bca3284ea82730c540cb8138862b3d748c981af8a7646d20d6c11f11b104e6897853b227d047e33a86d6823b005c3c188590fc61ea477387ed29be411c3d2948d0f8e180c09c8ddb1aee14ec07f8dcd035e3dbc08e86d70dc6199c95f86e1133241cc102822b044e36246df94931aa635a419b808f023e36bc16284491112365c27587750b75047e18a92cd00b202e46ec85870c0d04763c18859291a1fb43f18ee70f521e9400b90471aee19ec132811d1b120ae44cc8d7f0c8e1b7c6a082050456089c0238d531ad2047c0e988a5035909963c188590fda005c36682648ae715f43b88332823b1e0c42c948d0fda1f8c77387a91bb6005c8238d77035e0474113826586fe48a208ecd69040e15f43b887751b2e099419986470dbe3504116811d03a622746df43339fc613aa103c69d0fe2233a0d7c6450de60c346ec85c30dae19ec35386a50d1613ac6b4888905ba081c02f894b206213b469683fd095207542b992b9035d04e600b878310b21f8c3d48ee70fda537c82387a5291a0b6c2a4902101ee04e441386450de6266484a83330dba2114102822b22e24b747b04333861a03dc33d86a70d4a1a2c2758fcd11120b74103894b20623a041fe803903aa06bc95788b8861b168c344947e8273005c3c188590fc61ea477387ed29be411c2a4902105b652344128675061a191c32086df0dae3c04115822d044e00ec7b091710d3a3f3408d877503a6434409c833311410c3641280170f0621643f187a91dce1fb4a6f9047204226d4275858713a2415449684f1096e12cc2dd80331fb60c34502492d81ee017402c8f011d0224b44594a0589d61e0c42c84f1096e12cc2dd9369020e4ada4e8c78300be0c442788033096e12cca2e842326d126d642c87830fda2224162913e935f0a0c44449998572222474b82b70b27007401984f0802f002400b43f39be214dc8db40178f06281400b89991a95005ea468a4d0f06216400b87ed0b26281433a882506a2204440c8801093227cc9948a1c802f281442c80170dee206400483f313a1005e0048017140a26663548a3a802f2814a46861b146e164c00b87831ede26bc4cc89b5084627424daca4d143a038406f8471142210ec6844999949a038406f83e1084248dc21689f3142211d44da89990882027c73b45938d6e52342c98009149a28fc3638a408b27281442c80090cea1a8440c8713030e164c51d4a05a91a27fe5028a9d13fd52363c1885914be0b7c3d3948d14e61f8c35b86f71409541e0ab9506aa17247c99654f3a9e60b52190c1a30642066aa84c2b305a9541e21886b1213554160a4909aaa070acc16955018136026446846f18bfe1bc2a7fc09b0132025c20d841f104a1fe434e54fd89ba3a0aa7dc79129f538b61ea89589c0f025404c8e2c804b009470354fb8d5e138c9fc42398d5a08e2050c7930141538604c92d129c211443fb8f7d23f153e6332871095232a4479354f78136026404b93b50d3e2084a7ac7f50efd4ed606e80d90136025c9da54f385120e0a8fac67723e94b4621093bc94b705dc93d49599e1e296a443c09b01324b423b2c0390eca01dc4ac88869f77027c2cc4f919f761d047c854f1903e204aa77c53705b553b606e80d9238e199c36c486d8b9621b2a75c79121a6136c9fc54e9871a4ef2a73c49d02f20f22a6fc32529bd387678789e89c07387470154e58f161f92a71c71b0ffe1d6c8318fcea8a71fdca2945f381b603642f9846a911f1fcc44749978136025c3f889970d421a728fcc0dd01b6026c04c91f8a7c303749f054e18132025ca704869885621a2a70c42108353c3e04c809708463c3aa4fc8030e46527aa6fcaa707f6026404d80dd01b64bb4501881310362164a6ed0710ef936663c88d98a9b700cc0188396a9b30a2484340a58d5e138c0528a6a9f27200c7c954d7806218ec30294750d2d535601a81c5215d534e2ba86c90d2d0c9604c809b05b90a5e3c984e9052d02de1928107016d534620a87faa99f10bc144831e9f5f3ebc38754cd869e1dea99ac5e504f125a699a8968966f2d7c3008b36a997179434b54c9837a37e2a63c5a10212176431654c584a61c4aa61c2eb14e953062d585b2a97f0adc16654bd84b2496a877c24b21dd52ee3da87e4a9730db415782d49d6350143f14e918c4228ac7588e90a96f041c10146238c4652d612b871886c704041b154b38f1252c6391877aa95f46c4a0288aaa91b1e0c3d38851291a1f8aa56c78b10a23c74a46d48d0fc942068408f4b076644b2a55c125006952a634786d8a94f0acc3db872310061d5aa52c8570856115c43454a388a2127aa50c6050b5e1a5aa4fc7b70ea9232600e88c8a93b015405e54058bd65012a4dc57d130152663c587e2a92f17ac2f18504a773089c9dc54958d4a1a5aa49c06300ca01a46a94feb88f20cb47f554919042208c0ff548f8d46209aa46ca7320f226429cac04d2729505602b8f3aa3d701743254f818f2650527bec72323d538ae7c08f7d1c55522e3c88738a913048c0938698a67b1ac432840cb87ae032a01fc61b007d41d63d285049f0307647154ec5a2461d0483a42a5866e0a925f1c7f12679) (q (ReplayFast.packedGroup 6 0x15f425250158e56355a7fbc4130be93fb61f790869fd708b44de4fcd91621cd227ac85f09e9269e3c189a700be3db27c8c7a710913e3631b93969eeb214c1b694ba9ecf503479e88b11d7643527b0c6771002205a692c16b071a34927acc7ab20553c6e217936507593c06272827a90f710a443d4efb870a0f640a683aa9daf10cc0fe4ebd80b601440cf43ffa25a42fc1ff8fb69d6b10bc14480ca9d031aa438c4dfd813601bc1a68dfc9c57026c2f190429c1b206c411849e9947185c90b4c998d723252640cc810d82326264dcc9b1906328a6ffc6bd191132ae65586bd197937a611391e09bbb1fc43fc83cc8e8b140c3a24dd990c610b47064d97947e14f46ee4d91811a0ca417c92989b1b1e0c4d0947d0ef136262f388389aff1a94a054d7d89b23af267ac43119e935a62138d689aef1e141788ebb1ed935a66f48e5f277242ca41cc22d0dbd122e3c482eb0efd0eee1dd848b107211ca6aec0350e560bc46abc57d1fb5354e40e881b0b6a16f46a0c1090169030e21380c29a5b1e549a34c4d8fee1fbc1e54c31869e413a610c12328552f7e07e8bde982b07647f545d782360ecc2eb42a5876625dc95682a4894710b42514c13903a42c2602c22527a5300e1a187dd07050f5621483d498031f142f2877e97fb02542138bfc800303dc0004bfd815e4f425fdc57717eb1e1c2824bf38b4a44525f0c59b0c592f7e197889897ab1c7439b4ba98c5a1aac3184b97822a2ea2098c12f02622f3a0b0cb9702c12f3e3a587530ff52ef64238bb98fde1de25d4c34326112e9e23c929a97331f743184b97a5524d4a5cac7230eea1d5a5c9c8210fd92e263a88add8bd21482567c22902dd248e08891128ec7082c1968932854348d47c6400f801e0a82287c50f12461d8a54ecff7271d29ee203843311d929060a5830082ff214c07587b302fe17743f44a3f947e374c298919e947f14942958dee94771ba47f64083810615aa51bc78f06ea533a50ece2b1bfd28465d48bfd08722f4a502cbcf184210e45fd49d193a22e9c2208be093a310f421d8b94938b2ea421e843b172d26e61af82d6936b2e645ea4999974a11045ef497d886a209a0dbc6a7036d252e35985b4925b38044968e2b1d7124b623c8e2b1da522e638a8678914b046c26548a180aa056a44ec05d02b5211611281328de7059c099468b8ffe1e94a234667848a0f42303c2450e25170e113868b0395168e3fd840f0efd15ce21d843d1725124e22090a288931b749da80ea802f005c78d4409825e071a18ac43d270909965de8bf30872304a07dcbf5178210e460a401790b2005ca4680fb0dee2362103c85911b104763c193b30f561f9207dc7f10bba48ac36f91a5044e519200bc017291a1e0c42c87ed0fc63b9c3d4811d102220643f88a03208e03ec1038825202a48ac36f82270d3a51947ac82c51111081e413948f0d5248aa07dc859023a3ad442c8783062a209c3f687e30f4a047440c8811057e20043f980fb181e1ea43cb83510d6e52344dc82650d424c8c3708227277210241038c4d176a2fac56e8c3d0872069c7c88fc0881330246018bd7159e30140d3902884cb21643c18315023a204440087f301f61f8c3d487970fda0d4435b948d0dbe4ee41324315802e1e0c42c87e30f523b9c3f6811d1022280c823881910021fcc3f880fb0f2e0d4435b948d104a124c80a8a7b24561b7c113869d0eea107c132cc011862081e41682072a16262a103cb8926522f5a08ec783023a3db407d81ad8cde30b20cbc40926e904763c188590fc61ea477387ed002e06b408e82271dad04e693883aa823b1e0c42c87e30f521fb4a46811f0cea19bc36f8573023a209435284eb21be222438e82dd060a4df49dc82c5220104763c188590fc6523408f866f0ae6081a07dc8590f061f8c3d28c0f0fda005ca46811d027206b407d810d2452089c0cb811e81f71e0c42c87e30fda1e94607811d0cde21643c187e30f4a303c07d8315045a099422485370a5e370c3f68ee7027226646c6874107663b2c5dc431590b21e0c3f187a5181e1fb408e8139035a1ea477380171dad099613288590f061f8c3d28c0f01f60c5429b852f1aad0c5613288590f061f8c3d28c0f01f60c542988d5c84cb21643c187ed0fc61e94607811d027206b43d48ee7002e5234115826501d5112600b878310b21f8c3f687a5181e03ec08e8139035a0c5429884491b920dfc839444990b21e0c3f187a5181e03ec18a85310fda11241d98d91057e36e2224c78310b21f8c3d28c0f01f60c542988db9002e1e0c42c87e30f523b9c3f687a5181e03ec08e8139035a411c18a85311afa082407f85c506fe0afc9148d91044e35c419b808f12fa140c7a84315802e1e0c42c87e30f523b9c3f687a5181e047409c81ad208e37cc81980f722ae0c5491490730456089c8c28f751fc211241629069007a48b2224c7ed07660afc853431590b21e0c77d4265a57e099436f413990b21e0c3f187a5181e03ec09c870d05b6468c2958df285b714c42928dd6827321643c187ed0fc61e9460780fb059604e48ab8525227104e6294852f226504769f9881881f7047400b878310b21f8c3d48ee70fda04e43018de105b606b407d8ed6835b0064016832529da13c207dc11d237204e46f080fb0f0621643f68205045608b47b39177228a) (ReplayFast.packedGroup 6 0x21dc38994d70e1d16ce437889d0e6d16c62d885b2aac7034c06a86cb017e2132ab0c5031c0520de37c80d701a620dc36f42e98f121cac174877aaabf0d6c3bd555d8dee18a250cc42f14312ebe0e2863d0265259604c8964881308942088408959b2ebc5e28503177d2b0e06980e70c612b065608ac31599556e5bc86c716b530de35e86b9186d556622895578842105aaaad5552aae40ca79bc06500ce3cdaaabc6e5206d52ae035804f295555563739036aaa704ec0fc55518f061f92145d0c30515553e410877ea4ab03cc92a476d8fea1db434e554da3ae1f2c88c554b88da427450a554981ba160434d869d20e61fd43c0537b843a05ba07bc849280a212a01dc03b01ee4deaaa3c09106522262aa2c1150c613936048808d1c99550e42f86ab0c3650863f685bb020e0c2a67ac8532841170e3fc86370c7249c467a45af8bea16bc2e1864caa83195432b8f4eaa7f1fcc3fb8756861716ec18585b49d23209440f88230ce63a42a9ec5e5259554ee40286cb10ed54e61c893929afb19b46be4beb862a2faaa9bc7b70a09521e00c9486aa6b47f43bc5103843e224270cc34f08e111be412881f0bb611ba4d4ce19135140d6018801f02b52b4e3dd8504959337741a5888495832b0c560428b996e457213fc27f051600d2561cac915862b4a7fed24d11392b0e2208ac29ff3449c8968c291cc53e3e21c8400959310ec21c8ac89e3f3c7c7fc87cb20693c7e3e787c91ff935863fb8391220525b67cb8f7b1f1e3c7c4b68d60aa5715f418c4d938466364a793d52b1e4d28161ad82b7069a508a4e8c9d1140954ce0958aceaa4301c4a90909caa634adc34e5521aa161fdc3fc814f298a19343e8902710421de2a8cc12f03994c3e220930e90631104418550b8cda1f4428c80e9204e19bc3fb87f30ff21de43c487811342520c1c38b7c994b3214652413f827e053c01a54d98e46542aa6bc1132a31111e10c8446a3870fd48e142db8a5e0b6aa69c57929ad379e3508de69b4b1e0c6d2489f913e26f277fc0e51dfd4d562e59354a98b19b4a904b99822a2e62490c8631241530643194c49ec30f9c7b0523780d648da6bfc7951afd3e464298f9098070454601528d8d5e4a32a52c6a129a550fe1f794d8807f1e3401f407787ba529201cc03900ed38ce2ec8e32a83f1e0ca0f542780de509a9e8c3df287d00860168020a613215498446858d461a12868c1df21a14eee3c28f6ca0eb1e0c83a4e13811a384a632c109298108c61188c64a6f3178c9dd5369884e4f42959c39126f149063c19368a47f172491f51958ffe1d5a008c6690021227e44f92409dff11648ca402180320082767c6ab2565397636a8efe987b1e2c72e4c398d4e3b3a619cc33187a1b0461c48738fa221cc2dd495b8ef21dfc2f4895aa4df26e416a4de98d2637a28c8c05b24dd0c6e121849c801f4b3c97e800f0635365e02c84b30b4a13ba5f0c5d917c1111e19d8446910b1fc44424947843220ac4a34a3f9b2e28fc29a852d0a4e37426cbcd972322150429c8ddaa32346442a38dcc9b2f365c8c9552f8fde1fdc8584eb790be3ada1b2c36510fd4af625892bcaa5b19b476050a38d82428a548c6c1152154ae48686eeaa530f74966c8572599549e3ff8fcf05764bbaa92c56b19de15a2a91c677040d2a461198a90aa43053c26f864ea65b216c409531988764cb498c88309bb31e7c7ea864c92ab218c356842d12aa3762a8fc2e70839418e267864a905f0acc54447d58ffe1c6c7e79063205918ce41786330fa9531635694c4aa3b19d41fd9242aa3708940e555198bbe30c2a8bc675040d3f361418fccaa2b0d3416a49218d522482763c85f0d563b1aa89c4e30add365e6cb91b49b1f1e4c21583711b1d5446a23835b082d2e662ef8b9887b30f64a2c814d24f5543e36a950f0d361a5c11287f1109d543607586d30f7a5434a87c821103a2ef2a86c69b0d2e0a8c3f887f520de350c4278aad0f01542e3db85050f021e2446e439782560e5a859c825103a0fc485954ed8e3a004ca6dc4db268552ee3bf877929470d243e24e8b90c63a2a758ceb10fd9523638490a0a917536c03d547f85e209d2a3ec2cd288f0d2c15b542b874e1fcc40a540d85721f92a05d39503314b36966884aa7e71e1c4b353d38292068a9c7c255268d2f563c28bd4a70b215c21094a2a703355c3fa9464a6a710ec98748d183ea2342614c53b185115762ae84eaa68f0dec25347d78fb61f5c41353298fee0e441c78ebb26854c8e2be94a0a613200c36787c1108d4b7626d948aa59b215c250849f280a212295fc987120e100295cc07127014ade0e381cd044e1a5a04ec09d05f2267a957c07b0a314ab61a590da9853163c61452a9805e00cc86f8d9909e14a6e02e8d14a533041405d527f90c625aa288c5d10cb6144291bc10b23d12246448884a981310e42208c08a45b17642c2522b83fe01540fe521780b6015c100486d812621b28f0c0cf01b209728e1c25524fd04e61f786a902a219343fc86370c7204e27cec385278e3e7286ac123039136a602a8da8a1a3048c10d81c8a16744041d443db87b649ea858c07b0a39429e31e863b0531425642f8f6aa0d34d943fd4ba1971e2e8259bcb3716b541566428cb2996f3124383c707196d413e36681b6a0871e1c8e1502b80660bcc1a483a0a043))) (q (ReplayFast.packedGroup 6 0x388609e8e0893d71edc4f54e0f8d963dc2704c00925853706004828124e21ca4ab84d8b84ba21fa6adc5812a193526394944a99eb1e0c67a4929a0de1fc435089290d2d33de3db92a099ab1b2c42a8712954b1e2441349ff80123f324f2c1b92aa50fde39187b70ef6206c95041418826072a037c00902a60502036c85f1c1101ae42e842922020e9a004c00900d60fdc035806d00de19dc97689ff00d501be035921d001101ae00483f500de01ac1698aa505222792664c2950f264daa623c3eb085230a6431926097ff0a541934be78f0e1aac7454bad90c23d7a5b2c78d21b12bc6431842d25d12bb642b847494c71b048ad4a4d8f121dea036c675001201b403582590341292e3c288268e231fe43884a4782ae4cf2522c6a31e1528c640e87e8944319ec2c249f38ff219424ebc291111119668c6908d0e8245e21bcc6591ea9002600483ef06f227923cec43301661e54193464f90aa45ba1bcc3fb001101c60a485b8801301c40048a630cda3a1432740e1a0fa3d1a06fc15708624cf43fc83a881a319a41bc407194960026999800913ae037c068806d00d619dc5ff83648013038406f92ed08e61e740048070928b51ac7a74071a5da01c403789f3149a291421e8d4914423b14523479d9ab628c44a2879d01c20344037806b29e62bb2518c79d1462275e33892ed13ad2bb63ce941a95cf1aa43874a2180de01b484049459ab628c442c879d0ce22884409493d89ba4eea46ac65b1ef122f632c8f528f3b0fec51846bf85e210722ccc05d220d165e31a88bc87f31fec20a9482804f165c43d83f90f3a0e2c3378027154a49c2013c6bf07ea28641fc866f10f60a3c2cb87f9251a235433480bd004e19b413b838b0fe610a493d879d11e62f346548c5f19222c4c6248af70bf6027c5738599127a25148f7894f11ee4c3c9a283031976327c16c8857259a1a8c40884092a92500a573caf7098a194435181cd193e069c6644a959042294a492d403259920461fa938e85b70b6c6f98d8b23711e7621481511c590fe6214815107d649ec327895907f1193e035806d033d0fe60a8887b0b2e1fe4327805f0c9a1abc1f588f319aa0e2c7898d170d7e1fcc1fc84290f3a204401a84d71249294e3bc877f0692520a492c7f308520fac93d89250c52469492d8ef504aa4284a6b935d01d23512492c3eb14322a041c581cd1952317c6248af7193e2c4c2fd81a71c411afe2cb87f307f2054443d83eb11e60a445fc42db8d7e0b6c6f048d5885205441f5927b0d62438c125820311733394a054811a98a516426794508f3b0e242cb47538c1e187c22440438f22010a3a5c7d113410cd626d8fd28587137433588111036207452941d78d62194a0e9c7ef0fe219ac6e04001a2be45142e891452016455c7a580011b7104c614f86b3104616fa003c751000e23947b2404b8096075c0ea8ec28097331c0e98e34808b2bb457386c715e1001e28c85e70b821d4416087d111ca01ac04082ad008a025401a82c30e961d4c71c82bd295604c43ce833503a2001c0c988b919ee19e44a58813272a207476b4007806a0464741921b0096430c003913522a614ec623888d8f921f3c88f4007a34e44747f291d523ba476c8e78101065e19f41098589000d0cd63a887d106691e764468491260e1aac3ce488d849a4a24356846f903e07f219acbf50921011602285188093025c54a4045855a0ac415982c101020b0c3a88e39057a01ac06e922f229e064c0258131032606140bc85e70bc2176c2e08e8300920112025d1e52ae901260c9921b030a05e42ed85e1000a179c2e080e71d0601ac86186e304b20934984846f08e642bc108804916ca3fe429f8bad18122f9a024cfad011e01240258e648093012476a404b83ae2b0489040499d423bf47758ef900ca151419a4045800a44d40228e951cc23a647078e9b1d1a388c3e781010a760194107832f0126162446a4045808a3f946148fdc808b01240228c291e3101260468f73223247548eb90672a9a019410780f305fa48ea022d14b03ae011444689250b1e012425691db009641aa8a7c2ad010248bc07382b32afe38e4156808101ba0b0c3a5875300d652ac15685db0bc21d442f380dd0e961d4c0ce88b90ef133dea8591e5179d22e640d8821102655e445c4b65a09a458c8788e6f22ae453c1978cf696c72d8caad8b6486c717241b155838cf2430c8ae5039993e1af465446eba0721bac8ec4e3985864d3c1598551096238e49a7851901ce05bcabfc12b2a431e7c5e7534f8aa24b6271cc551269e4b6217bc2f71c714d3e2a8957f0582014c25882bd00d61d443a995811202037407480d701ce179c15691e5179e479409f950b2a424d3c388819d0c9a35145c8825cab0313c427687911f9d35162358d4508e955fe2a882b325b106be29481aeaafb469c8de852523a955ee8dd91d30a5e476a57cc10115f1387e04680931c3d416e047905a9feb1a3c2f18c9c95f303fc7fa4aef95f22bbc3638ae8a42b069c90a4e3781b23c3c23840f581ea03fc71b5579a3ca194232cc6590cb6195c8b94659a2ea19648c355778a2a24c2abac13f0c9d55ce0e58132aadf55bc36c44bf813612fc1ec55718ff64f1e31e863b006912fe25f93c6aadf1b8442a8848aadb0fac24e556b824e21baab4c71d2acf2b4ca5d556590aa) (q (ReplayFast.packedGroup 6 0x4da434f55738d42209a939c421089649caab8c01b0171559633692629e2310b4788417182e20f22aadd22b01725212aa5c03305e5552632685590ca1550e4308e0d0fc909ce139877caa5318ac850811509393a0633482591d01543ea9881230d391b7606980d70db943de06990f6aa1b0164101550b8f061e943f154f38c6a1fea1e9c82307a5535e45b8baa8c27184c31280eaa76f208c9db54d588ba117c0754d73a3d635caa62c78d2a85513e0ac944ea9831abca60864d0c96134c09f54c18d5e18dc45b813f09ca194aa57c727295d52d636f82270d3952be3fa8725027e1932a0bc7590eae179ca0b54ad844a03aa8f5d1eb0c995206410881d0fc9435e02f90d6a8e708b4075546b82460732a2cd1b10bd622aa69cc38d089634e46fc545184ae30c2a27c145006950de12d93a387ba0dec24e53658ce621549d1861126c9388e3508e229f3b201c15983e327ea502c7ce53f587224fd2907c855241d50c636485810d2d506e0a1800891f7112c1ee88faa81f0aac14082d2a8170a3c77d534784b64d1a4aac3f512a9501e1fa8bea9ef31acc7bc52bf88824ffc0d392bea80b0df476487e70f1a4282a01c7a51d912ade3c68ab690eb096443a53fd8b061de261acc330d7a1b1c61a45c3aa0e170a934c14907de0672604c5c30c99128e431825309452fae431926892ab094c8e4895529812f5e27584c2976b1ee43dd80ea973732dc8964315862a2e6c18a8c0917ad0c565f58439062a2ed27eecfdd0a093c663378f189177214c3d3878311763e429e3c225283949761c0925ca7471b44303539982d255ca6a4c2bd033104e63348138917722ec6a4402782a2009a9b2d4b501d506b60d68a5f1891483e9b28846835b06b4624427d81aa09f2898c0d5241d02fe426821f017d3996334825c81ef215c24680f68b1b1634898858b0b123992898d1310b1e39a22c6ce6b22921634899538f803a0bca2f9c4570be648ea949c1cf2909479e213838d08c24aec94991e6922b2454946914f222d4e2e2698948a70f068c0cf823d02dd4e0e1a195149f1b1fd47c652b1a5623404075810909f94b361bd92cc92531b2c4945377820e02ea004c0092af125960048964809300240244925801224929b5c0092ae14da600493c6a6cb0024ab244bf801212fa9afc0092ae9464600491908b8700242e140f7801203da13fc00904fd04fe004813e9d23002474853338012552a4adc00912b535860048d60a6530024a6b43d980120f624aac00912a93ac60048eb09d4f002475348d18012234209cc009027135de0048d76a61300249944f1b80123c6a853c009214d38ae0048e2aa553002495452b180124ac22d4c0090b5141a600490689f3b00247ce4f5980123d625fec00917f94b5600492d48543002415052e9801250c25cbc009172d30c60048c3082ff00240bf4bab80122eaa969c00929a922c600488b08893002422452cd80124e0a961c009295d4ad6004940ea4e30024a56526180124e1a91ec00928e5433e00490cea4770024a0152298012501a8f7c00925a547a6004944e91d3002447451e5801251623d9c0090f65475e00494049ecf00247b351ab80124da2124c00904914676004938aa2df00249d1444d801211328a7c00926c91876004861ca29700249af511f801249c284ec009213942be00490ae9b3300246cc4d73801235ca2d6c0090b593aee0048ebaa23300248f4510780124dda823c009208d3fc60048ff08a1b00242864a2d801228b2008c00900210da600483688d77002435d4d01801234023a3c0090e8d142e004850aa0e700248395079801241e286cc0092731423600492288533002414c40eb801203aa308c0090c2100d60048034916f00248f242eb8f4e214c45b82eb0fee1fbc252923d1bd2211a83ec783113d327664e877ea0df0e1c1f78686a0d71b2c7024d5b80121e3442987a705be15f48108d5b1ff2543c172836924ba54327fcc78d0f4e15f4810904304e61fbc7f2c3471f213f763e8875e9ab7002407480d701ce356a7e6c7a710a64c9c42387f10fde201434c8aad283d3f263d386cb1c1e260499387f1100a507c55694629f5b0a8c34d49038012240c5cb8af09ef300240598a611232121c96982009eb720147ad4f718fe61fdc1c48f9111da507a7b2c72327f93d6e00484572a513d5602c88a691770d1c13988bb28f535262528d49283d3d4e00487830f4e214c3f18cf505be2ef43bc90790fde3e427a3c37519e932763fd88bb8fe232747fa88ba9e330fc49094f0ba356467433e8fc89abb002438e857d1fb60bc46ae93c709ce4eea6aec0090afa1c747ed82f128ca3bf401f840d09ce1354a6a498389ca35723a9d41d0d4618d434e8581080e425441c403f801251940e18e050afa1a943c1803f1306187c3a98f5905de1df277ec00928ca0714702857d0f06104c468877d20e6187c05483189df30bac7ad848a9dd713a495a865080ab02f454080550ca13b6605e8a8100ae2f5276ad3b3020e0e0a761c183082651920c1c7870afa355c3be872303053a86702949b0fea3a2a74dc5eb0dbd3a2e352857d1aae520434d4e8580124f1ca1b803493031a8436587f50fde1a5c3b88e0e92f7260461c876f12f539862138ed89abb00242779465038a3572716c7fb03eb00240fa4e2380121b2c8e695651c1d) (ReplayFast.packedGroup 6 0x1c4a780c2bb20593b3e7678f010a9214ec6d64f019b7214f489c4c8390c64d1a379c6f3190536d62698f009963138c314488d911a477488e87cd23a9326e32d9146990736e48ab853122892fa66418be88e4f1fdc39287271933513c1d44c619b6a44d2628c42907d62fac43185b70cea50ac1638a42987717ec6304be9991232c43638c9a97672fa46288bb3257e30ea641cc831932326a97bc0e925ed505e116883901d211d29adc1130c5d46b68a390830e82458a78dc185235936d66da852b22813bde37993709d9f455c6d98543226511fe3ff847e8ccb13743324e8d9a0248aa651c4612a752aae4028e0e933b3bdc2d48baa914f264c3d694168b1316242c78e8c892f0e9c1d58823103e053465188a71d9d0a562178aab133a0a5424b83a7029a57b2052d4fb02a2029266ac6a119a92aae14a8795075a2aac3fb935a95570a544ce83ad1e361fdc5554ed187de3b42ae9c71b2ba5139e3fb838b07121cdc26a84e70069571675387e894230a441f7808915160b5c5088d47819e036c1c1427b8d96351a052c4e3014a4a34ae2827aabdb13548a74f019e020ea2629cc530bfe31baaf5c4d7229d57a60aa81431161579e3f88876abcb24648b78d2ca86b3e041468793286a0c7aacdd59b16f1578e1ad82cca5bb0a4496e433f867e0adaacfc6130fd9291e2e18a46814b29aca7d959f014955fe28e84bb0c953c063fc8f0092ab19a44aa4e21870e38820dfc395037d376e3c68ddaa4bb1e3492e540f87ae503a2f9c4510be54aa601592a89b333f4c6cc40278852009a204c7f308113a064318e80828308940a04e618d4e398277cc4251df11db6410876ca9a71a94a694c4b835a312aa99c8552afd3f4e38f8fd29c3f023c70f54ff877e54ca946c637251951263c594488baf019c2eb54a187f60672118c6b7046121b6034886c9b2303cc6c84f6d8f223db26bbc0991aed02761a8809ca5530074954476381fa1d8a969d4ff25a550be35294a0a15b42b4a175261864a4982867d0ad219d4dc689c91450a4a455a013c3e926e2009a1b9c795015a0dcaaf0c4c30fe21d6aaeed1771b9214ac8b644098ff21024a3155bfa46a4fc602e84f29deb25641be8d2f07de10a477a95dd27e256faaefc7f90c7218dc88f83aaabbb1eb44c984590a161f9a9a8c43126a1576e0b982cc9c6f036c71b55d98c620012ae8c28f00ba0ebaab2c7f9251a3c02aa6d50700de134c06f4c09aa0e3022a7cd44f223e0eba780c389289e3c048a75103a20621da6aac3ef229e5742041c66d0112067c749821d2b92478408881132a120b540418d552aca1e7c95c8bcea90b137c267944f116e53e2446c88d2a994f7e12986ad27be048ca4255d7855a0b3c1698275067a021c1c155d58492515a749c3ef1d25574e401936aaba347940178e08ab5b206c40f831e95170a4454583ef07560e9c09e95ac95171fdc1c4838b1d764432189c313151557360d095cd159d38861f784231c4216e2521c3ef04b2311c43f82291485573e147814d10f535563368d54a80f10ac1b89406ab9b068c09081a0ab970894910408389be19b404150638cda19343369063027d55d60da82ef01d5550e2b4856b0a2a13ca664c1c32ae9321e0e18c870d361fe49dc4c8783861a72508c42f199127164e28a109903320435e8c86a8af0fbc044814927c92ebe1ca8baea7a702241fa837d05ae0b541af834d0696550a604c15718114e1e26f84cf229d30360a5866d1e6a18e49c34bed981a10e45f640798d9a3a9a037c079051e0a04037415381120fbc9e94079886201e41d78153229d01be218806f229e0ea29f8c37d10c23bd4253821f08ea1ec4158945727e1251e2ea8946ab930fbc04481510cda068c0cf821d04b94cde0a89336ab8f184c3f34a37946e0a241ba835b07de0b3a8f4c29120821fdc8f44f759eea0adaae2c639053153be1fa88b888131b2c20488769fdb0a447f653718522518245cc6b1085a052c1258203117207f2865c5331b7d376e35790ca8e1b53bc3868dcd0a76376a379d3711b6614dc89f41bf837e1bcaae1c96f2b4d57069b481c10c092ade42f8ab6ab7f11b42148d2f297a090c23a80e90f625012adec5a90ead423e072908eab77035c1c14cf195ba33c44234fd389aa3f4aadcd42305ba1ef42c255b7815a16eaadac12d079956ce02b805b04054d961248202a41f4d94367920eab1b1c6c97784b12059535e3c8958c8e6b135ca6b46658cca27f439a86370c72569aad8c4dd011219b41ae871f0c6e494aad7c349205d495e3569256ab5b208c7b3525790c6495aad5d3690d2d56a614880caab4f0a4cad2c2830069568e7e78f3d052600d2ad0c8b72b394946250871320f21c625ffc45307911ce63c98bfe8e6b1cd439c87f524a1567e38f8721289d17de06a80e90c5d120624085f6a9af1c6c27494d6ab3b04fc68b4615848a06620fbc6270c2a07daacdcb2308762cb2accd4df1d7622c4398559789ba415aacac7a92595564e56e87e2a6bf1374336935eab2305ac22f83c89c33089470c527da34a49f29afd36d29be1cc43fa872126bd563e27488b0ab1b537c39c84d51b31562e35c8cac850f0a1c1ec55898c3e183c075558786fa2eb2ac2c0d701ce0972abfc80508d21b444254faf8c42217c33992631aaa33bc2f385e91f5d55e687b830aaaeb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e424e4c359902328435c8c92986732046564c2b990a41546528c098d72325a5fad2eb09852ea6a3484b30afe18bc2b04afd8f0e57ba56fcc6b1efe2b7a4fbc09513ee434a567c0950136033c06e95d893ef026c06780dd1752001249cc78721a607d243dcf45224e0ecc83d475d89d6374a2a3d5d1257115060e7949087db19f46f541fb8fda1f9430f860f069e07ec42280ea87d30fa41f6854b0a7e15146e843679b061d7449c83668a1f1504287852b0a7a45c22a0d1691b7a14c48b244298f061fb21f4c3ed07d2150429c8df287d3375c2a391a287ab00c4278403790f627dc1f4887b006e0f5457882c7210d0f5601b8bf502920fa443d803708520f541d783a9058e0e2c125849d159e067243dc03715fa217443d4afd95fa00dc5fa886310f52fd6013867897cf541c0ab8db496cb241460484ea95fb00dc0a490ee87db0fb457e853b0a7a37da57ecdef0a864752521cc4f185617fc62149058d621acc275487b8496052495f4811907a409c3f1458996ca13ba287cdbf0a4a370a01bc027006d141eae8809b096601aa282c7d11d9d12a63e8903f13410faea21858485170f1416a410da50a53ec45b406ba29e3262027c6af0b7900de21483e900d60fac482924524620ebc4ac87f90fe61fdc1c58389009e0614a55925b021a27dc0c68507006e0a2c52987d1096615ec2bf8bd5124a18b46248cb72afa430c5f5836b275a53fa145c81b10421e142539251051500de03583e908520fac1d792450fee1fcc0c689f7120a48c40c2810d24b625641c494ab006e1f44259857b0afe160c5ea89250c5a3124282849d17d620e486184a88a0b0b04447403780d6141c98383e908520fac1d792450fee1fcc0c689f7120a48c40c2810d24b60e241c587f912b2294c40d88210f0a1e1c25392b7189213ac160836b275a49442828037218657cc833919f1d2a2bf4870450787d210a41f583af00d649143fb804f0fe606344fb890524620614086925b12b20e24a55817307161fe43c48371280e533c660849d094e430c8298491103a215ca32829517ae163ca0b8c490b6a12c4abd85071ee646d432d8c908a0f2fa43009054895355ec81c8cba87d701ac144930705020a4415e82c700a20fa421489f717d60fac33c90c30a0e06b4408862909d6162404d87d11aaa12a42c18bb30dae446c8e990a923b646ec3e787410b8a143a2c4c42907d22fac31489f710f632dc8ea91a70b1230aa43dc08507d210a4619895914863552408c3eb08520b1c1f48beb010a0a24140829100a21e1c5eb858f000a16ec278881d172200b43948f1b10f60f542dc92f68b1f026c2bd8d548a0f10a416383e917d627dc861867907d60a444088cb71d32141c31484eb23aa469c2c78525237a40fc4468c5c8a0f0fac14889f7102232dc21482c707d22fac8618679010a0a2414080510f0e2f5c5f384f1096600c439485bb0a0e20745c8834705e63c6c2dc4be7a3aa469c00285250fa246f25ebc63101ba177c1d08d54902310a416383e917d627dc861867907d60214144828105220af40288c3312b23554408862909d6290c3e895f494871c8caf0851710f60c6c706895a90f71134476877f0f02206c61884a690231c8c3c3857b07422b4c7ed8bb505e6113c18d470d8dae57b2282c62915862e6496a8bf4892b125439f8741228d125683b873d210501ae1f48429092a24149239231071201ac430837d1dea4472035c49507d20b5cae78495120a2564923914f07120e2c3fb83e9246221ec1bd837106d64eb4386850705a601ac15b8c490a0a290cafb8a3f0fa21d443c04505831219e45f38863188e2f5ca3b822d05b61c543e8875110421412386cbd522de0b72283c4eb22de3f6a24ac3e908520a0461a878310c23dac697837d297a20441218507092a3b249b087ed0e1a062481f8f590b4e430c6c18a3c986b0a0414895cf07d210a46288beb05aa1c3433c90c3186e30d44ac8255048635540188bd71c1a57e4937835b069a51f2afccbb5056214142bf80ea97af1ca41a5944701d62ed428b857f0eaa0e843f88bd6986f10a41f482810e1a0a44a848c368e1b21741f088cb0e1930de65b8c3698a30a446288c769d9f40fc3c04c51852230b462884292b9e0f844ac8d552bee0fa44658ecf25b21bcaafbc62917320e82afad1532282149489a55f398b231f29edc7830fc64f6c3bc55f18b061ad2283c7830f4a41d49ed8506abdf30043bd55ed9766456aae6c34905e555b6600947ca9ff51f49038c010e5248baa3ec77b0efa026c0fa4dd385b631221f6d1a7233e15246e9406b87da01aaa02c05d09e11ece3a8903e87d70fac4308429058e3c6c5f584a7093e021493d85b90752090c4ac87f3280a1f9c1a787b308e95016994940501d217746a2449587d6218421483a90fe6125495f824304b219e498952bf87d610a495f84a0a7b716749ed5313a4f64c4aa04cbb322563d241d9907ea68f40fc261521d852231da4fbc3eb085248744fb818d0fe649aa989d409033d3106ae684a0986f0fa48ae4c3587d610a45f5956d0cf25732086c429021930ce1ea8385100e05cc1e74aed900e4c4a086c0d501a604342538aed2ad92ece61a8c33186e311256ccc4117662b6295fc3a929fe0662386c2d5288e127a16dc70d05b54476a3e849e86cf1d741b3502d8bba) (q (ReplayFast.packedGroup 6 0x2b7c1d38f0f1c4200045628387006201ec3a685e9105a12ec69780e50f8a081c7bf482d870e01ec25885b9105a4a4400283a10aa61d3481f4001816e00041d386ab231e23cc3c38d4b18ed000656f83a7016e3c3c710918f11e6256441680e501ce00041d08c77040e486c3e2482d80620e1c69786a50c761a5c36f85eb0741000605b85b902ee06340c4866115be0e9c7878e210066463c4798387158a039407393b919921e1c1d087290f2e2a2c3f884c3099a19e43ff9511297649bc3ee80008c1330d461943f395660fca000cc790c1220b44c4896100022e346168ab38a922acc6ef4b8da36e4294376874118e12a2e05b8f0f1c4241bc4ac83a715be23cc5628033070e4ee466485b92522198491a8005171a27dc5454b8d8cf249d45614a8b98e62a2c63686bd18fd2b7e1d38ac50b1d28f63ac8c0305a90e9e05b918f11e628f41d341af835e3d745eb91a30a5a465a1d3c0b71e1e388401985b9231e23cc837838712b22b7c1d39275040e27dc42c87f10fde1ffc0c684eb2a220b541bf8f6b0d6a4f6c2c19346835f06bcabe4adf816e41bc5628f0f1c4200c401985b9231e23cc1c38959171a0e9c4fb8adf097a292428f8c0f01ae039c697895b10423a1256fc9f70c522b7c0c6862909d630b49b88f5d035f06bc8cf852f23252f5e29c852723712b7e2758ade977704541c14b8d92b202dc8c7906f11e616e47878e21070e0e9c4fb87ff243613ac314807b15c7063456fc2db18592a2e6398ae3182231fc7938bba874f02dc8c788f318ed02de1d386870fee29f405b479b8cf2362a1b9c1a70f35047e6e491850a6245da05bcac5074e02dc3ca8e071aaa2864343838905122e3461f8a8b28d651841b989590fe649d446f87f708da163c5eb83a1023e52ecac285eb17ea27448098adf17dd047e90d8c99031205dc08f822e987f19d46fb48df8cee47ea05bcac5074e0a243c480b714321a1c3fc87f30fee51845c68e071aaa237c40b8687071228641448bf5831a0cfa46fd21b2022063427582d317ea1f4446f8778980f12e428994ba863f12e449840b7816e0c7a5d8c67921861b5c6159186973f1244af14b8d874e0a24a308c7695b3022433986212a8528f64e38c7693bf1c44562858f13be28f46aa82810e5243ba287cac50b1e1c8c51e828121dd0e9e562850f05220ebc1d3813d0ff21fcc3fb83892105143e28789c70a1e31dc388c6690e2109961328b9f087610f45c64ad7834e2b8a388c1510e212b16147905e93ef02248088677040e3a5443f83652b0a044ca92476d93a231d46298d06867f0b5c19f82d28a1f438483b876d0a1e28f4140828f13ee163c93a87ef1ba128f61d783a7029a1fe43f987f720f51db687089590112404433b88171032081c3f987ef10363a541d3887f050244c4649450fa1c2469c287820724362b1428e8a3d05020a3c8f28097013200a406d91f915ae1db46354ac5a1c2143c90d91a728b641dc27580330e5232845628ad7a1c2081c314945b20ee13ac4ac846d0dae30b451f88171b361fcc7ae926b23160614aaa8c6e947b0ebc1d3813d029a1fdc1c491f90069143e8d390e128b641dc275895915ae28f4140828f1cfe479401480d901ba280c36f851929ee49d42874a3da8b613ac1d783a722d204f40a68389147a00d256bd0e1234e516c83b84eb12b200cc018801f0e52453c05e862918b22b64650850f158b160c31d84c28a1f18a4330846d039a2b5c287818d0326060415e8e011e3625145624ad7976630fc6258bb1180e3c9c56b4ad98e52007c016803312b211b43ff847f1be6447440d86d715b22ecc88d918b23061d6c3e782b921f531664ac846d234e007c870945b20ee1ca401883a70ff21fcc62c86d71a12182463c51a7a1c2516c4ac89d0a2d30ebc1d3813d029a06343f98389245e49d428c862905b5453e394803310b23744af88f6aa23b1ca43ff847f1036446c16d82bd0eb5446e39487d10976294a870d077243a43826f9c0310e46160c9b49531104237ca545ca8b29a600a48f249f7851e0a44140858f0f0e43bc3fb87ef0e520ea494d89f723c943be3c38fdb2b9a1de2870c3a707121fdc3f987f9075e053409e9077210631da854ca1118ed316654a809b0b06355254aca952a61290e62c8a42a1072f543c2916f14a541ee2c7878714a541de4ac846d02a251841d482810ff21fcc1c59077136a26a4a7c8db518561b5c68450778cde193440e8814935347844d45067810a4d8282ad1c71b6a53e281cc2bd111d409e3fa91f9116d0be686490fd05f239e27bfc1f50f4a2f6a7b9d5011eb251f278dcecf22ae3bd6292916c9d9f14bc29491689d2b03946c1926e9bef216ca1547118e220ea26f9c77f15a60bca6f7c0e92b75325e1c3914f2056325a6f5c51b25ae292407482729ba73df483a87a5277d37463c192410ef136368b792411b1936d601886a30b0654c26c1c0e501a60e0a697c1c91429349e07282f31efa349a660c383297d32ee3bd8ca591ba0b32650c51f273a141264ccbb508fe54fc40d95f8992f1fdc62e914e9517534c35293b500692566013895928720f8463b495992b200dc54580271e0e31da649c2f32bdd321624f82b90791320610b8fb482e305c424e4c6b8e5251f491787c498bb15ec7ed4c518e521e02623c08705a9310e8d48698986f) (ReplayFast.packedGroup 6 0x7d42899307010a28c454580351e7a5012289c0010a1e144c4ac8823104a108c218842f02a2053409e893921a607d41668d83276605bc64989df241a0684019940528b619e249cc35b104a208c49c947d069a57ba289c9590002108c40f847f02a211b4861867910463f3c2894a31904a208ca2285be8f3719e4518879b10fe044416b4a319b060b5a4efcf8b070604542df450f8002207c2878a3113bd28de5608315016e55844e24a318002143ca2d862912b2108c23681510ed9277e88083aa82a707d40a9809928f9143e28783ab07160e243fb87f30ff225640008423085e20944118a53111231dc328916f00a60cfc3ddc7d110463d943dd88250ca245bc02982d7241a27066c1890582de0662287c88902a231da27ec0e901ae57bc1c1826f059903ee2368b9a80e34da434c406f8a1e4d2a000c06f070e2254000406f8002225403880fb00021fdc8fc806f003e50fc0a49087049a277c27e831301724e54482498d8e92319c167479d847a1d24660834d0599143e05c80d3039d01c6000807101f60004356943f0292093427e81fd19ca066428793948ebb216c23f451393a244a207dc00100e203ea18fc1bd0d4e18ec2c1869c85f303a46bd40fb80020be40378099003200a407d9505104251f217cc0fb00020be4289831e8e9b19dc8f14513a472007c018803307421e0c394877928fa160c289868705120dd41729577056e0b3a289c0b9275a52043ae431f85f203ec18f8000897b46348bc85371b950c7e3c18729097a1de4343831f146d12f600f803100660e843c18a3d28fa160c2bf82f3275a035405c862b14621d7217cc0fb074203ec00082f90f3a12f44c685130e9926364c682f9097a00043ce803301f627024c6c2f9097a12c4886800101be03ec4ac846d0a2a18a45878c49218619e44c64b0f8a2e12f400f802d08fe1ffc40e8757056250fc0a490870492438c15e93e293831de43c48ca0931b26d4af991808e9b007c018802d00661de462888210f120bcc06a80e50e99262639f873d2109241606a926e905b15942ec90dd0bee49ba17cc01f006200b401980fb00021ca417c877918a220843c482f301aa0394074874d81721d7436f8e848a831d7c3f9889485f31ca407d800105f234843a68541010e2ea417c86770e99150625980330aca0cfc14485408e9b000425980df0c521ebc4ac846d13a230b4317c62f1d9e459429d91708c5f45dc77a918485f30004a1f800109661ebc07d82f90e9a26342a0c57f0b061ca401880331c6617dc3178c9301a6044c2a0474d81be18a46248679035d0be6259872905f255dc44a42f981be443433c882c81f7000407d879d05f21acca82806f09622e3217cc00101f61e7417c806f2a0a026406d85e9104241c483a8adc85f3000407d879d006612f44e082f91ba20a241ba82ce85f303ec01989c100020be425e879d0bd21d3428a920729760b5440d855710311d362f4851f097612f43ce874d08fe206ca1f8a5285f303ec25882f90f5f0a445ea42f981f600044ac943f05f2022428a898885f300040a4801f287e03ec3ce84bd0976256423688950fe6294c41090e30ed612c406f85e90f5e32dc11e920701722c3c4da82f88f5f00b42f487bb0cf2339412492688f3b026c25c806e81f7000407d86b30f5e1e743c691ed23ee1f642dd894b012a2f9c0378fd318ed1e763d780fb00022414a2d8b8d2ba22f9c3ce806f09e2280c46f479d806600c425b84cd21de0a24af28b990f392e363c386b327f2121c5b2c06f15bf1ca4545d02b18b924164ac800101f61acc43292f28f5f1ebc07d48e99fda31da3d7c001013615ec037475d82924d2a07dc0fb28b61d740008ac5112a05243fc87f30fee35bc46f84eb098623a404c954f21351d9e5fb8c1b08722f1a2b4d4bb01d2324a11ec0d501ae1f120a9c1f50ee61d9c06d8c6a81f725640008fed287e052407d85690112054c6749263047a459c6019515245115a65b2856881f7000407d8fed15162254a1f838902923fb42b484eb290e241448887d719ca2acc16a8199069a0adc3d782488ad3037c63b40fb800250fc7f680fb105a02242b4482d8c522d9441640fb80023fb407d8a8b8cda31da07dc9590002421c0a4943f1fda22543ae80fb09d6521c482891119ca2a2c559d3951b092a2e4c48199111e0ac43dc824881f71fdc3fc84c301f647e403740fb81be03ea51ec7291ba11c9639295e08e930d0c1c1456992b21d7400085670ad2262494f85df180617dc3178a3d05ae40bc06781130e921d3c3bf806f246a20841ce820293134e0c3e295bb24dd1d7600088950fe61d7493a9087029250fc04d806f003e00c42f290b321c633944c487c501ca160c0e749898062223c2c182bd184e06623aec00102923fb404d806f096617943ae882d1a6218ac850808503451d760008895287e026c03784b301be007c2f289590cf202243ae89890aca3cec601862528ae0b5411e8dfc931312cc2f287c50bee15923aec089287e223c2b282b11e76575207dc62920721d7205bc0b701f520b62b081af18910e9e2e88d90816f2e842208b8f17b9000656280b71e1e41bc71083a715be00042588d53105a1aac979482d816e3c3c71083a70742000405b83870bd220b44b0d3b90dbd20b605b8f0f1c42000425d8adf074e52544ac80b720de))) (q (ReplayFast.packedGroup 6 0x13ce8b391e10331133e000807f084610bc6e94399a7f22b4a154c07f02a20e6c0008825085e10c4211881f104625642679487119251bcaef81390c9a19bc6e9880905521fdc1cc8d8d14a613f402984f3033113f6ac293ab0662507496544f39a4e05ba267c15112b22b4c4f98653019e03648b386691cca066424bc2c720cd0e6e14890410fee0eaa154c2a1075508763f2951524dd031600e833e8107020c6de853722c9020e2a185291b7d01fe0008423086201fc10e867301120aa40cf848f0346091441281590106256450880c5085e207c411898d05020a3c98a8497154204b430b922328ca1c3c2bb86e08553000403f821d099e209404481590106256450880c5084610bc411839b074a017409e8643127200cc27e94bb102a13cc15482cd06b63fa210ec959000210c4217882500fe02240ac89f7215105660a8866d0346067c10e8dd8810701fc4ac8a110002207c23f808302b231da267c673104a207c311408392b2000440f847f00fe28442188c7712b205440414497a5d224e42b4415980fe0314000842f1046133c5388723270e521414089590756575ca2740c580fe2564000842f0862031433889f6818b01fc0448001084610bc03f8823018a125c1d2839905020564339819f10122704394835c892f03144c6807f011200041cd80c502b201fc411842f0846209440f8959101219cc09e814d092e190c01580330e5613f4a5d87fb235e2e742c2868f0ac61dec30382ed0c21031603f80890189144e0e08698818b0004411807f02b21d74217842312b2144c1cc86731d26067c0628567043a548416a475d904610bc2118959074a0224289c72314e20b4c16b82b111ba360c308877b0ea215920acc07f0112144c000875d02b2256403f8431105a0e644048e93033e4784ac29131222646bc08985608a2701fc0008823240220943ae815912b2148c211846d085e10c4044882d05020a3c1cc89d10a260664898920d24dd144e404848f02fa27043fa81530a261b5c6158ef1202e3efc4bc8dc69383324c3fd80e50f3d26364c683aa905b0004217842310462564560479d93e61944140828f204d056603f80890eba20240a8815900020e941cd807f085e108c4118959027a053432180330e5613f43fd8521297648942b18b9d2086437465d415980020e941cd875d12b201fc4118423085e05644048089027a053432180330e5613f43fd94bb244a15f4290882c8c87054c3ce41598736208c0ac81450c8620243fd89398e56054a3aec001104629c43ae9201104a24e4140828f001231da062c723104640c46c193b3102a1dec9068115033215943cf80c4927300043ae807f12b210bc21883ab0716022449c89c105ad20569d983828ebb000421783a512b201fc1cd87232bae208c21180890e4629c416b82d3275a1dec3bf813d029a1d3c0d5c7eb006901fe000807f0eba06aca2d842f0846209440f8adf0cea20543f887f30c9a0eac147852683571d740d58c4905222e323aec0010eba207c40c807f0cea1d72560c3ab0fee0e243cecc9327661e723aec0010356208c9008c4883572ea40008b8f07320a3c1488281074a1d7403f8959084610bc218881f10462b0429381ab103225640008423171e208c21782810eba2b04148828f07322ea4293843100fe0e9433a81ab88da274465b81ab1de5149e68a8b0f09d506ae8bb862f22da57746a08527057a0b1c73c9189211643f404680f30326060437b832b20323d5c8c5811b0cb608240d54ba980fe00045c783a50eba0a0414790271a2d2e3e03f8b8f0002207c33a881895bf516c217842302a22b7c2754ba1a6c621fa3cec79d2abe0b325cec77105521e725c7cb8d171d2e6e27495ea971b22245c642a98eea30041548274971b2e343ae8001085e108c275898d07562b7e56f9404971f1d74000842f0846208c4ac87af196e26341d58b8f1bd600cc560498d800210bc211882312b21fdc1c48c9301aa4ecc4c6955f059d2e3e23689d122da45dcaee8527031a46225c6c07f02a20eac3fc8d1693e727cc1d54ad3abbe19423aec07f15a61d745c5c9d718ed2b4e03f8001104629c409c4a318e462b4c817877e8edb1db4220843d17b11db65c5843b1739144e0b3848f188503ee30090a280ff144c000807f07320a3c1488281085e10c421189590eda03ec5188d15161f13c43f78a8a946330b44e88823158211b43178d411462035408a810f24dd03ee000842300fe0a04289876d104a0a3c14883a512b2409c32689d10cde03ea4efc57d1c0a57040d495788edb0a044ac842308da10bc40f847f0e4643bc2be876d136a2ec23b6c6d70fa2256421182911892209441190d3051e0a041d2846d0012166c4e88c2b230645d4297918a8a270004217807f052218a41478281074a2564211846d104a208c289879b13be1db2560cdeb0e5232824efd0270ca11e6e277946f22de1ca42b4451385220a3c14083a50846209440f882308fe29c43918c77001251bc8b7877f15a6239a287d5851a6d01fe28983ab07121fdc00088251046143c869842f0862108c4ac8c9700fe1e6c3ce8c931fd24ecc652479b800210c4217850f104a208c86985130756325c03f956512b2207c23f879a80ff4c1c029807f146124e6898920d05ad144e0a88001104a208c28790d3084610bc218813d029a) (q (ReplayFast.packedGroup 6 0x3c3c7108ecb051e05142db88df0c5201ec14895bf13be06bc61649df8c522b8a49cc3ef25da1e6a0a2c3871e1e051445b81f50ff63c5c3fe862291e70af41e4479b87de02f4918829118ee0fbc47980bc87b31fbc3f889df15a50e960b983c8817b27dc1f780bd00023ad44ac8a3d05020a3c1d2879b1d96200409e83d9055e2374409881b127255b21ecc13d10020e141e783cb02ee38dc476929707b207d440d87eb0efd28f61f780bd00023bec1f780bd0002032c41189f71d6a1e6c765880113e61e7409e89388f37275c3cd8c7687d70fac6e849f78f360fbc05e800113ae49ec63b881f1d2d1e6e0a8879b07de02f40008e7d05020a3c813866d13ed1e6e05e81510f351e7615582af19251e6e1f780011d6a275c93d8e7d10462094140828f0f3a28f43cd430990a61e9c1848f909177222463b40bda38a02f40a88b8a8e232fe421c8bcc89df19cc90743738bca211a05ec3ef017a275c1b992ed17150dce93d8825281620141c28373266e13bca7943738e2249ec4128e7d0502502c1c2895900120ea406795c8817b0fbc97689d718ee0fbc3888b9d02b202f431a8db5238e22ea05ec3ef0e2205645ce8a1907523dc41f7871112b23c6450c8b9d196e02f41d4951915a2317c5fc8af7179a32a464f8b13013e0dca1d4ca1907560ea4140828f1046207c4128bb113a23274277c7f50e5213bc3284bb18fe21fbc328946f22de2ea63bf87790f7e40ba5cec7af064a2e6c76843af85220eaca2983ae971f56e425982dc960b386c7568cc685a348b43f140bd9cfe4ddc98380bb017a0b4406a801d056d2b465828ad11816305c5f281a7013e389a5c6c6d108d52d963d388530fd250943bc4b0f90a63daa4e8c2f311da039407487bf2ade213a40ac6d5036d0c2686d884684eb01743fd812515b20aac4e882750c7e205418481152a552ade2f28fac8b1f2214099951b0791065e3ba87e6805b0a3c1408959156e00b41d2813d0b1e2b646e88e37189900b64cd878324f620940168ad902d24fd49f383c90fde065c1128aa315bf3d643bd4ab7851e0a043c182af05720af455b813d14ce2b6255bcab7133649ec40f882507a6282401686792b1205ac0cf4a3d89de51bc8b78a3c93e70e141e7934113e500b6016809b019e4fe4185861909e12b660fa8a8b00692b4e6a793dd0d3126364c6950091a300d42c188d0958351f404c81f527fa00d2558c7a710a60b7c54acf91108e1f8c83c8cf4898f214c3d3861b0c1e2a54a0f87ef1f22131c4234a95a05e23b407286d9264d2a0e9d68cf493ef510493d49f3870a0f2c4ac8e7d24624cbc4e84467900a119c15783ca93bf0d3c1a3877a93a3576c1e7406ba38e18d46da806b104600d43518711266e277ca3749c1900a2ac41c291c70c6a15f4a1781830755002640288b700120a840b49393079a11a40e549a98bd652ea4cccd410b6926363fa93f6830715f414090ef28160e146e0936902d24fb4702947b030525e640283852a661b2c55591cd13021a847d6936b0eea0a049f547118e2204e40a888230132026ca7a8d1685c31fc4170946291cf200c3db872311cd251621886b32a0a2d92473c75707ef1c8c3db880311ba0fdc3bd92ad21210566336815112b20224ae4815901a6209498948bb948a2324a3784ef00a6447c19f47bb8c6a36d48e3862312b2200c39194f307120e2ca279055152a447c52293870f7520b63c187a70ece1fbca0f87790f06214c3d38cf50fc64eb4019922c90230164037476790a61e9c45d88468ebb1b2c4c0906b1d16579a2b4c8030f6e15a2324c2c519e918be39488030f6e01ec3aa45738ece15cc4cc462387de00022cfd04f01d515a63918fe911ba1d5a293ca4926421de2282d52f0a09142607482b68553045406090ff0705028e15682d08107028c37b859f0d2d01fe35792f280030004411807f01060224154829121ea181a154c001104a020c044815900fe0aa4748801923a22b647d742a980022094041808902b22564218842f13ee31da041c07f0002208c15480830a120a448f4801923a22a0a284c083138e15a227ed03f1d7e1f8a10ecf592b89020e03f862324ea1fcc04183ab051e0a044ac8001084610c4217881f08fe516c15489d10fde478c236882309fa005c6e8811d0a4e239c15b877b185a1f1c3178d410fba087404284970326060496a8587040a1924284852922411426776900f1e9e39cc4a285088c9345dc8648e7921fa3cdc1d3918a810725640008423103e188c23f945b0552274403f91e308da208c1d2818d067e00cc9548811225a020c616439b873631da321c3ab0ff21fcc3fb838907162a2ca808a53006a15dc0408d271d4e0b341ad93c5056d188e154807f12b20004211846d104a26d42b491e9276a2ec230bd45518ed181e79e833e8ad30aa463b44fd949237ac267c03314790aa603f82a909e6133c8e8813889e719bc8f144cfa9be05440008825104601fc2678959084610c415484f307560a041cc842f260e0e6c272928d0b0e11b4aef911f0c9a04640c989d113be1b5c6158ef1202e192473b44f388da55944da89a8899f2564000807f02a20aa4411882507324a342178431103e133c40484f32bbe559432683ab0ff6447c27e856902fa3d540998ddb14b915a60cc8167043a0db41bf9589061513f62cd87710fc5) (ReplayFast.packedGroup 6 0x16ca252c3f7059911fe12986ad27be4a4a233c3df17d50ef61ee82cd077a0662218c2591c5d0fde1ef94e687e310cc1b8943487df215c54d43d789c213448d543af8f4e508a12dc25b1eb10eb66208ba1104a1c4a1d5cc450bfa316a1d4c5eb13410e76888947b275a12721ccc24304aa0a3a1c5c969221d0c5605b83150a0627121c4c825064d0e1e12282571eb1068e0d1937b033d0e163208bda8627218cab942e58d421a62170c0d322d50a5616d8565035901be13a934b00ae01ba144c56705110a463c58a2a851f0c941244289835a0d9c0d883e903590a062ef85dd109909d690b90e284931efc3de80ea835720ec560419580ae0c4a0c1c85708b250420acc6110e31055e3d38f91264e1fbc97341538afa1a94a32869b0fea20ec82141518fea1de20a6c6a9278104f6588809f18ad04e666a82e11c45038e3d38783094a1de43f780bc81bf17c475840cb8d421b2c42a9401032a1c3a004ceff205d000600080091e1e108c1c380df07ae201c1598edb24f6032c09082810542382425f807b0e49037e311800100120e1c787862f1c4102969a5881122150026000800907e211fc90d881f10a2188c1c282b314b63b6a004c00112b20fbc00480de805b4fd4ade4009805a002405283ef00020e1430b40a5800218d48e38f9c805b029401688e8814b00b40008009014a04f40a680e30ff20e241ce8c771f9e3a0c410916f2a1d038e1f786170001029601683ef075e31da016c00907de00043518635238e02940a8933714323c4c522802d0862553488b9351102a1c9c55988c928de151c974816f0d2e0664369824905621f0c2a0402d82a20fbc50c800907de00044ac8723005a1eea004c3ef0002256400480df8c460e1440382b31db62bb4a0593f502d638dc23885a9069e1d5a004c3ef0002037c1c2945518ee037ca05899b070a0fbc000815124f639f44118825050229c400440df81be00040a9800112b2239a06fc3ef02a2286406f84312a9a445c52386b1158a0e2c037891081bf0fbc06f815902a22864000880312b2275c39187b7110e15a41fb83a91fba34fcaef88211046151c32840df87de00044ac80df070a201c15983cb01c6502c9fa813913e638dc1409369133904e63db8aaa81c7256400080df100e0e141f782b307963b6c114940b27ea038c4f98e3708e2447c2d4834f00f61d7a071c0df07de0004403838505663b6c1e580e327ea1c8c3db8cf91a7e12ec31f40e381be00041c283ef28aa2a9c09c40df8002037c07181539f0231da0a4c8550f6e52cc67b864f05ca2e32071c3ef01be054450c40df92b200044738622814b0004148945517363a0a016c803132626f43d692ad0ead0006016800124da037a000c02d07e2000406f80a51d6a251206fc02d07e2516c00080a51d6a0e1440080df02a2502c46f813d1d2e205c40e818d2536503c0d540df805a029440083f129e249ea052c02d07e24bb4311406b8c3a488a016c06b18ee4994016406ba31e00b60168149000200b403586b30862426c63b82910f22139c1d6406b800200b4a8381570b862452016c06b01c6037c31183d71d6a000405282910059029645d806b82a2000405280df0c460f5c75a8e7d07320a04147806b01be188c1eb8e7d05020a3c8138001014a3ad41c28153154e2b620a9d39302d2072c10d8d490b1d038e071815118ee037c071815100021e1c311838507ae3ad44ac82912b524b743d7871d09520c9441284d504ea1fc4991946b1129038e06f862307ae3ad4000927b1cfa209414080e30afa43bc3fa87ef27ee060a071c0df0c460f5c73e828f050200043c3838505121fd43f7815301c64e62144c62307ae39f40008787070a3ad48fc879d1516447c0b4858e81c705b442280e281bf00041f780df10a61e3414a8289085e1a1c1ba8d7f0fee2d94193439b8f1a214c3d382df2b12571214ac3ef01be0a54000838508ce20147c884690f1a214c3d382df2b121f8a14ac39b027a000414a8c770522535a1cdc29501be0fbc1cd42958002037c7fc83ef01be0544000878d10a6190c3d38281098e1f8a06fc3ef01be000414482950755037e06f940b07de000438886a529a625e44e0815118ee054409e940b100a0e14000895905221e44a7588b104ea1cda4e0c0df0e2220141f789c114ce39f40c1800093832704000471181be2014388946b02a231dc1c28959142242c444a471181be0e147688c7707de39f4140927b104a0e14768940b154e002206fc9d718ee000406f94d313ae4cdc0d68cb70a3a32d464885031a250eae1d58c7681bf275c63b89d7000205446be81ad12b232dc000928d0a3a307c06f87110396089468543ab82a235f435794610756208c3fc95651a2e434a44acbf118f631a46368c2f0a062b5c67141ab9036354c9fc81aa87331abc93d88230731037e5fc8af7196a327c64881a70a063f4205ecfe50611000605e913d017a0fbc06f80008f374c04a924507869e2b4a06fc0bd287e471405e899b0f360a4405e83ef112a1fe406f8f3518ed037e3cd829118ee1e6c14880bd07de22541c587f902920a3c140843101be541c358864d2216141c2a38ab319ca01bc34281990da6523449cc6f303591e6e1f79087017900064cd80008b7309249f2414590024cb205ec0bd070e0fbc2dc879b1272000440092310502)))) (q (q (ReplayFast.packedGroup 6 0xbcc81887ab2aa110a62148ecb147a015c02d8051003e216417792191cc248b483a835f0b731e0ca2f83fb05aa49d46018bb888533b2c51e805700b6014442c80990f0610a49e687e3058a1ea42dc4a3d84d2000414d49a3884e1a9c3c3857d1346526c64387f5240628f261dc2dd071e40ba61acceb2532333a484c3f5121130ce06a80d308d530be3378d6f0fe2205a2cec59d25e901ee03d8cf086f355041bc46fb8df60cc41724c2d8a9214bc6df4c1fa7924b821eac01b07a9306e06a91048097348c02585311c05305e65b900a9817399c69485311cd5301e03180691b5d174e2ea85d322851c36630870c9803177c3e244e187ba13825ffc81d1d552ff62f5939097f300bc00d829a959304cc7164a779e3e40cc81d87cd1ff527f653b87308e4318242818bb2852f1c8414b89fc922b13742a087308097012c7c3804b22a23aca3c9c6bd12291c863c98721050a1cda14bc7f5052e22da238cac908e12fdeada87fa97eb178c38a44678d5219a4ad088b709ae192a0acc67304b2218c2338431104a114c0ac40b5816a006c02b8d9897e341cc99d908c97df13744fe4b9d8e3a2e745ea414f8102053a5f5c78b0e3a0e1c9d74b8fa60e4ddc73f82d693a31e1492b44e18f1621841be808927a252e4acf44db900a4eec444871d0f0a138426d82831ece0ddc9b581690ff62e3c83689d091631e745ff8c92908f214c40287a71f220ebc42389a108d21184a3d85e329510fae3c58f3d27b2053e7e98034809f1e2c79e837d24e62184a338f5f1162004c939804f0f164db4a338f3d05162f6c38e83ea809f013c0a745c3900e170c2b74be78c8e0682458c71d2891170e159958c85171dcc3ba937c829f1e2c1be927310c2519c7af93610bbe22c4a94810f0515013e31a879109c63e2452289490b86053c02743f387e647025f2c29305064db409f88b72a72569a5edc4e31ed91b66a2c91b108ae2f6c36c4bdd8f3a22125edd21f04564fbca1e404f8af2013a5ecc807056656349dd4bd78e3a410a486c6c112192f1ea9792d90e612436376890d1a6517862f0895a9763563c2a04bab9002204c40d90651f9e1c6c15992ef256612c4ad348b18c6a1a8c3c2871d29e622c4775914a973b437c6494b9bab12492a5c6c7831eb21f8a5c5d4450c5127ae455845713d64e8c1244b65a56600d2588c1e10645129e40d8823094d1b66a2c86d9236127ae36a91b08b331ac40aa8599267915ee3c389eb0af6130a576c4eb05b525ce4b987d293af10b412589d690e71f4443985bc8e9308f43a44ae582d609140d04a438c52266465b91d89333290c6578c3b189d013e3578999009d2b8e337921a95b319bc6c04ad78f0e38142be89a895a30acc76d4ac588ae5164a9992cd10e92b0602d829a956715dc13942ab871a0aaa557c383241652da3efc7df0b752a6e04c809506452446313891103ed11c62388ddc95171aac9fb94a501d529c600d81bb0276438a05ec7f10fea02f2533c111009111fe21387871f06299c23f42418f0e15ec266894a83e3090412881f094cf1e1c269857b1295087602984f083e31e1c40f81f123fe026c2bb821c91d7214c4754a618d6602bc5574a5b94620b5a523c29b04d24d9a51ec78724461de47ed80ab12c926a64d4877892d315ec01a415382a6109c4d187f512d128660c9818d14c1054e3c386b3084e054c4134a119b720e2c7374153837a054a4ffc6a712de1f0a4fbc1b9027607f24f9c7870aee177c4a549eb8a2a301a4efc8b71c590dce71583728427179c2f4884c841f083c6408f20841f083c1098f4881f3040407c8db28f831b4c3e092a093af051c90249c1885a1fdc9de872b0e522ff48d589c100ba0a7a4e0c72b0e521fdc3c386b32aae2ff43bb85bc934715f472f49698d6615f4821949b190e3a6a2a3c371098f10b41fa854688ff25a48d541cf898e11fc0e7417f88b61164430923b02fe1fbc6d240bd817a507a4cece450e863a1a4c1d1770e86422a3ddc2df0f4e356c82187f50fde1eec7c84979930600fa4b4c2f1219d2566ac495b6880b0b6420249478afa53124a2c57d09163be43fa87ba922b1b04572425b848e096a0a4c9eb029124463c180e5068e2b7a481c78328050eb612c83f510c6022433983ac91d30fd412c86691d0224842ee8ba111cf0224087862c91bf0c946ae41578f06055a45dc6a9282522c631a8db4821b138c0864815803620523afc4331ef10ece00e875e871f1e141c7400f8766003a44ac3fb09e51ce6430925c885f10bc39c42c38e5231720e9c1d30585213e84d93648ea7104c3a948458676251a2ebc0470bad20b606c8cc8902b0364ae04811a392240a3e1c6871d091eee77e87af9d863a823afc02b13fd1c9e107905a8e4b2154ab1438f81d255a21c0c6b72aa90dde1c78d60801f0cdc007431b87ea0c6a1b7c8571ea633d43d3878306ee0dbc1c087e325aa116c42493270fe6436436a89a31059167e8e486ad2862167a388c8611ed51a1e04b809b0d35193e21692fa8c87471c31a8baa8c5f109c80e4623a2de56aa30bc1472a19184681687188b8704fc52242ab855651fa2d9c71d0f0a1dfcaca94228b1f1de47fa884e8ad303a494543df885a0f7c2a3c24b094d15063fa95e9267912961ef84a489cf1ac4788447faae211fa263c2530d5a10b4aad44bf824a) (q (ReplayFast.packedGroup 6 0x247c1424287827e3c4a142c055166211f46708cd103aa2afa135c367004600e43f3878b09823d7c42c87710f4a06dc04d8b550f161ccc9a1805f1ebe21648538221901241a20dbc78b004600e47af83d30fce1dc442c80ef0e66026c260828717ca2d52077c78b0982008c01c87e70eea0f4c07785e50ee21ccc9a18695044201e41b384f900be433c7af8859036e1374009826a836f1e2c1e987332686017c86784ed00021e2c1e987330fce1eac7af8859103a1e5c5d681b7050a213c5ab8b2116622ddc6c98abe850b0b241d241b78f160f4c399934300be1f9c3d587a51ebe2074a928285031252245348117036e3dca142c84f04d7123c9d340ef804600e43f3878b0ee21ccc9a1822100f20d9c27c80ef02064f5a110c02300721f9c3c587a506ce3d7c42c87710e664d0c34a8809061900e603c8367044213e4346888900720ae43d293b11efa3ce46d18d7680730df4444822100f20d9c27c878b0982026cae1837504d62224110868d0f16130404d828500720b94524829905a10b969d2802323660a66247830100f21e2c3968001086a1f5c91c82c504ba27f2142c88904421a3403c836709f21e2c260809b050909ae44482210d1a01e41b384f90f16130404d826b050b368cad3426b91120884346807906ce13e4011809b0f1609ac40f8d790bca1dc49a182c7050a193c24c82a7091e2f9c0cc4285858e1e2c40f8ee7062240c4797828311a227fca4481c1025210d4075839f02220662135c8892062088434687d7284508863c5871d0e661c743c584c1013609ac40f882504420a12135c02304d61f6c3c585e52a16523c7f18001058e549433b8b5484d71e2c260826a850b1a6431e95a684d71c749dd877b00be42bc81842218002008c3c587e30ee24d0c34986891112489c3ba84b301363ac49a1805f030e0c440ca95a706fa554c21a4187a13a107a03cc02301361e2c42f8f5f0fc63b9c2f2877126861ccc965805f00f21a843498a6719d901e603c82e505064da2011c09b0f16176438e93bb1112088496584b30046188442f862706660474a0e92d500730704ad34023a7761764965871d077629b401c8023100205860008b5480474eec444805f01361c7498486250f161fec9b5826704d2008c0b58ade8073026c2ec871d11124eec96584b300be061c13580392776222402f871d02c109ae853906882c309ac84e816084d70a0c9b5416184d60e5a01cc3bb2776061c44482210bb24b2c312871d14da017c1b3809b007205844d792e926d24dac5d7851304ca4eec2a6888f27a5084681887e482c3017c259871d01361e2c0928299006a464444e82690d2a4d2456f4039a776061c444871d00be12cc04d8039024a569201cd3bb111208842ec92cb0776189401c80ef80be44546f6828513fd00e63c593bb077608842ec92cb030e189438e867b1112017c04d828325d24da408c8513061a1a6440e80390eea1f945d79030807308449dd85590ab6153429187c72846384c3ee81e306f200e473b8e791c7e39cc69588711cb500e610894930072371c6d08d95074e36fa01cc03901de21f40b088b51e464b1474f41e3a11237148b99187231221c487c41878776189438e93bb11121764965822106ce1fc428982830a9a078c3f885590bb24b2c04d92e90a321a6440e811d0c26059c11793e71012061c8f145198382184c08e88591011144e15c8267140a4ba44518f7d103a144ca1343bb8f164eec44485d92596088438e8333214218aca0e810f0776099c974812302520aec0cc43bb8bb218ac08a810f27ae1e2c9dd84b30bb21c7444492cb066618d4110941d061a14640f1862b022a043c3518c1b06ce0eec40443d7a12e195c79943bb850649bc4068d72861b1fec136812f25d1088604d871d04420d9c0d4885f023a1d1a110c5d927764b2c3498889061a1c747fa83670136088411586cd234a156c2ac83bb07ae1e943ec85b911b2202413692e9024a066a2dcd22714da4c243fd88010b720aec0d045b987920e7c5aa43d781ca4eec444805f09661c743c5877b276e42bc53e902e87771c743c5818b27de2e821b3c78b10a64c9c3d385e327761f8c3f292cb0daa4982168c71d26850a2e03480930b9622620d9cc1d15ea08cc65340a58d623c4c95381d70c72029209dc36700de1e3430c8a61147a1c74a6d406f827628f402f836720ae04ec51e805b00ae01bc730836705de007c3c1805100be02640d9885905a241d41458613036a30144418b4e8517564c2b2427590a60b447a941b3827631da037cbb9103a04ec51e805b0036207c03788591e5e31da09dc36704d202649dd8ebb0276505413a82ef0366184a13ac13b06ce026413493bb1d762ee48f8881d103e29c48fe413b86ce4eec134809902760f5c818828b0fcd04ee1b3878b013209a49dd8ebb068e2a8c4768a7b02761ea413a881d0fda0654516955284eb4eec75d805f0e3a1e2c7b58d5f04ea1f5c09283bb01a6087c95243bba4423d641dd83c5188d04ee3f1881d027609d2214c17d0ca6430c38643678852004c2dc41b187d206c41b345b9800210a45be449780022df2168c7830eea0b42214c4290f1621645dc8ea52432125c000885908522ee43c582ef2432030c747871d1e2e3f8c83a835f2776269c27684b107f616e43798b34885321642148bb984d2) (ReplayFast.packedGroup 6 0xd34a0644839a0211f63658e0f069e21da1c0c3810dd640da22bccf3285a46b222acec52259114e37f935c888725fc3b188f8887f52d436b443190b226aa214c67b23f9107e33d92ca87ef10f43cc903c87e300045a743dfa6d24d6401a43c790024c421dfcfd32b4e36621dec57727422682191c2e306450eee0e288d0874f00045c143a5a2c2326c7a64379869a0d6caf741d583aa0de442f870f10421fb4162924286f3217c5738b54848334345a141f786f222f20eac889040e217c75b824103aa2b9c27581f70bd227a43338ea68483217c5c9870e83ef06bc5a041d590be1c3c1e882570cce2084515820706da498c2f489e901d5071e2ee9472833f1fd43fb813282f70aec00083fb074905c65968b7506ae2bfa0b4c64109e1056600083fb16f9045e6a883c31b0d041633d86d6817732dc8ab404fa61a1e1438e832507ba00f402788891ece136c2708283072205a456888b0809f1e1405d8f3d009d02ee3c2832500220f7445586d9073227aa027c3dd064a00441f0804f17b212a43c2871d007a22c43ce8c9302d205ac229838f276650cc0bd84a517c612740b883f7038e4ba46218428809b00d48a592da802300042db89e904b2501c026845508a6115c43183dd007a056400883df094e2ffc13980bb0e2a17ac3709073010a045c08289471cfe52741de4105a0e240bc16b40bb84e6177c07580850c4e296c11e401182b216dc026845507ba120c00880bb172e268463b40bb87ba0134241801108aa4b341bd837d02b20964a0385b708a6115c4318001007a067c1398bb50bd60414408843f0d561a8405d81cb03ee32dc60b8abf1f6e075473741f798762e720cfc3dd009a120c00885b70f0a31da0acc259009a1154229886307ba05644108823094e320c0cf92cc82b30964026845508a6115c43183dd04822ffc0ac83bf078e0f0c0b481f70e321c540c085e30dc21a3c16680eb1c5a015c08b41f782b201341e38455077e0f0c22981f70bb218744738b0882b3013422a824102b209641ee8bff10c60f7ca03845308ae000401e83a70bb2187496a80852386189c0cc86692aba0c0481a85850d321fd48f98bdc874f1c542f186e101d615f40428117293a0662120c2590b6e013422a845307ba0dec24192cd25aa00442f18577087e31dc38e8fe2809b218c1ee803d286e21a461482590862208c412837d06d6537c562804d02d64b340828273033f4b545fa4105972e17ac38a404d87ba00f454493ed105e1e7201ec42108960f74614819f08420e349688f5b11f649cc53a82ef05e2112c1f08105007a1e1c026824b13ae27048d587791fa630041208cb6809b00f43c38105033e0f74210838d25a23d6c47d927314ea0bbc178844b07c2092c4eb89c123561de4600847f0482560a01ec47707fa0f841c68421089629d46fc94c325a20bc4177927311f63d6c1ee819f020a53240dc83a727461274250881b103a06d4075803d18561b5c8af403d809a300486c8779189a0ae401e404d80020eec9dd8cb718be163482e898f009a007c16985651712179c01ecc2b00790eee88a820300ba07d44d48c2b22aa453473689990b16566462f43a78496041622583dd077612747068b91020a37e410d8421071a4b447ad83e124e6067c47d800114ea0bbc17883a7180208f44b28b550b2e1a148318c2b133245521d3c3e10002067c20f4105833e0f74210838d25a23d6c47d927314ea0bbca6184430ef21fbc1d38d390a160c6408283f08887300411e83f087770f741dd8d0307c20004210838d25a23d6c939819f11f6278420fc9a116f90fc63c3830a87770e3435b819f08424b447ad800107c230ac3428b54874f1fd43f786971a71067e1f0819f00020e964448b7c807b0ec4895916120964024105833b0886244c97c92fd105241fc160888922be36dc383803d2581067e0cf881d14ea0bc4a618df908420e940dc92e9074e126cad993bb14790e9e1d2844b28650e966fc8421071a4b447ad819f10c613e41ee8a7505de112c1f083a5093a095402485811856340a1d2c3dd071a4b446fc844b05720f24ac882230b024b320cfca7508420e34968876f07ba37e422584a1093e086c9668581074a088c642819e874b10841ee844b094237e40f2896a833f112c21083dd094237e424f838d25a2086c966858121a215dc53a82ef06f638ac3b78f5b11f649cc1f082231512209c160819f1852222435a8c2b0cda290a127c24f01d50e7e4d48696872f055445b406b863201ac36e40a19f02363c0508371051a0fc45cf4311845a3fc2172c71b0ffe3c02168d38d26a50a660008b3e850b2ee4444426b93421c743c588591e3a4eec00b87e50bb2166c8fe8ea71fc6070ca0e422190b21f920dbc74b1a6903be32a865b1eed00e61fd8ae28047026c3c5802300f2130401c85852776222406b80e70bca017c2d98b8d0fce35e455a9031060a0b1c0378861215e42b4ac282c521aa066201cc02300723d7c42c800116aa1e2c01180390fce1dc439980ef0f4a0af415d934328d21bcc0008f5f10b213745a040ef8f16008c01c87e70ee21ccc9a1805f09821e947af885906ce026c0db826b0c6a088401180391ebe207442c83d30fce1dc49a1826b09ba004c3c584c10eea03bc0db873300be433c3cb8bad06ce29f4a0e86b70c6a26d45c388331316))) (q (ReplayFast.packedGroup 6 0x118c124884c835b0624065419b8196062471140cb81960646a9d8aab0d9621546ce9533239a1a841268ab728a1062e0c38fc8819747343658855019621dc42687f128c6086c12b82488197095c0c591cd0d962154350819118620d3c99488410bd21c3c27780cb032624e20c8c21f0316066c1a584631c1e1fc4a3186a10d961a5ca348a7303162a1c1268331035a064405841ad806206b438482890b362a820d6c8550e1e19cc0d683d505b5066e35086cb1c1e1fc434b9469030e473442a80bf01d62a2c96a87e11bce3994339819315da06b20c5c1870d9621540c58e0f109a1fc4a318aad2845062e12b8245051d061e12c819b030e1b2c8d888552802062c13d884d0be6116408a810f038d062e365885519ee1b2c0e180d52802043c0c591b1038f0fd493741c38316066c0c385f310e9062e0c5940103361b2c42a86a10fba04543ae8a068317500436588550316128c43b884d06860454252418b885a500466a819b030e1b2c8e6885508b617cc22c92b1022a062a0cdc1870d9646c449488550d4203a406b80e7033650042ec860d0502177c0e78fac833721543e080e701d21b2c8d889290d42094c7d685d90bca1c3c4268489091a064c937418b831e2bc20c3c8550d4210ac552415f8e3a29b20a0cfd305c904ce31a8e8e81bf3a5c1af40b188ae0e9a03cc6690cea0582037c001168101b67548732804b217c012861b1ebe0dd40368111004a1aac3c582a70e3a217c30d92f3064a00049a193d9293207c426a8b8d016210d410f821b00dd01b638e802529b61aac42f92f30c360c94763806d00020dd49a193d929320df41bf84d5002e2e3483994ed044e02c421a806f8eea061a036c0250c36070a012c9a700da217c192878b0fca1fb43138f59004a096c10880791112217c7b5806f0e2d01e642f806d0f161f9419287ed0c4e3d6412d821105221c743548a7d27490096036878b10be1f9419287ed0c4e3d64102871d0e62222467a811d0522228c6d2851f00f2209435686a10d521c0c38286f50b624e7c27680df05760b240998e1f07f605040cd891102be071c20c838d004a38040f18ad50316152c29a9176804b009463f81cd1a46380c29a8240839b304421e8ac6804b009455f41c78e3a222453e91f082bf10bc44184ce82830e8c7fe41338f161c74398924d1d1e16cc67a8223039a122c1fc83e3101200047fe94a081bf01b4148878b0e3a1cc403c86a9249a3a3c35085b310be4e7c3f687050e061ab43138cf5023a22244518da52852037c11181cd0282122c1fc880907920af40d040df90be1e2c03687ed0c4e01e438e87310d4216cc37a87050fca0c947ac888901be4e2422f828d0509037e42f806d0f161c7439880790d421fb431386ad0b621c0c6d2829128521aa427686f50e0a0c944448cf51146147c4048ecd033a24441d38c11125a2bbc250914280f301b43c5885f0fca0c943f68cf50e3a222414888a31ed601bc3bf8717156a057c205840d00f21fec06f95170265062e8658dc88267189c7ac8cf510120e1c9c440df8e3a217c7b5878b00de1dfc4448717081601b414888a319ea2ad403c87fb0fca0c943f686271eb24c0c75287310dfe1bdc00b822b1012119c7fe83e3033901e68138e8e80df01b43c5885f0fca0c943f686271eb21c7408e8731052201e4199939f038e08942e7406d8e3a0c943c5806f01be01b49a1862100461ea4a9e8a2d0d4233b41bf907281bf01bc38e878b064a217c444873100f20ccc27a815f28461ea43ee8a2d28e101be19289a10f523a9c83a89a10f161c74444877f060a0b1c0ca82b920621f74000818b06fa3ebc3d4878b0e3a1cc467786f301a61e2c444806f0f4e0c9442f813303aa037c5f88ba08267271c444878b0e3a1cc402f806f156a0c9413f936d09ea1904323923d213a1034099816d070909fe3c5871d0e620c947fe8beb2b2218546728a1d15b5084622792fe8387217c7af40ad8f060844a11406ba762228a01fc0ad00d6214c352885f276a070c31a803e838701ac352885f10a64ed405684d30c6a138c26c8978815b01ac42c816080d701ac81287bb11bd02a604985cb088501ae056878d0d4a15f44c69381202a40847ed877d0776070c3fa87ab1eb2562434b80a900d502c63c69420815b15f43c686a51872209c6af840b081a1a6c30287f10c6a18ec05683190b7a186c30c861f0be24a6c278805304fd02b635280ad0f1a30e4413840d0d36181431e86350846357c98388a101620c2c30d86190be209fe13f89650456005c33c819a84ff18143fa904281631e343528827020e187c1e940ad8f1a1a942128827015a1a94429885f276a0c8c28582e3016602c413f8445087d0b8e1ba850b0bd6183c3f3427f884a18143fc951f26d102b6212878d0d4a209c1ba80ad0af2026c3c6827f084a0c9cad680b105ce00d2056c50b0af215d4349809b0d4a10943c6802f00360e5496993b9083a3fc41b482e3015a0c9c5cd849b10a6217c41c449b80361a949138a090935142e352868712890c8e3528425190e1e3418c87df06465622270c421251d136e7f984e329f61502253c55b24dd073e6a281cf094b1fc42cf411f823e30b48b885371b851286574850315b5127e019801f0535126e2c48f0889331ffc8328fcf1026549c02f88da891f00045a6435f86be) (q (ReplayFast.packedGroup 6 0x3247ef8e311daa3ea43e68ab9145e4d5c50b40c98eee38cc0638859023a4e3a005c4430ede0f4c46e808f011a0a9c00593ad067a045400e8383036e076c1d980c78b423cea005c00b044238ca005c00b0192031c047808d1c2238a47138e1519b61cfc54e42a7811e339c22187770ede0f4c03d8423060e0edc1538a92860f0c1c3f183b8884721641db830707732ae43608a78860f1ba42ff83b9060e28d450f86bd208628921dcc9b71392410c35e89be860f02340488306876f023c046809114522a7c0c889c315323bbc5e18ccc84e7023c0488a29153e29640c8407b87a6022c047809100f642d413984231ac629cc4d287710eea3e8c1db8c3318623dec709808f01221da43d38e331daa3e847cb86e91452270c1ab8a98876f11a404580eb0762023c0488e131f321aec081810707720edc4b64443811e024466f44338122023c217c3e51f31108e047809104e60f4c03d8cdf216a1ff43ba8991045a52a4a3d427380f61ff41e982730eea29cc4c88ff728f509ce03d84331bd202340488d63134a0894205846a80f7214400083d3084610bc22183d30002023c04980911f3e0d1c03d88af04e501ee049808f01223e7c1e9844311da09c446e8f950f6e076c42887fd011e024c03d8fcb0e823f62221c3d3084621443fe8001011e024c048899108863e7c7de876b0ee63e440f98ed51f0a3e9c23c89ce88870f4c211843390a20004217c1eb03da22bc41344238ffa024c04680911c9e387c2118d63132217d43b5877314a5108e04680930122393c70f840915591036046809108170f9c724440987ca39a21c3c851070d0fa65118a7f0876284a1e9c001261a27721dec6c714dd0eee00089ce83d328e45d981e887673844714873f1c4d0c1e6669249060d009e1d98a650766009c4f343b3800223bc33789d4827b076c0468091027a0eec71e8e410eea1cf4723413d83b60ecc04680911caa1dd409e43bb811a1cfc3a08e890eea39321d9c093011a220472143338e3a4d0c3c18bb923e2355c0118333278e11d21d1c00113cd0e1e45792fa870b04eca11431f884e18d418f81bd1ad2166484e437581d22aca1a1c6b30f0e252c2df80af06850dce3d0899486d3026404d80db01ba5372059c0b3171624621afd1cf1d32162c8ea434f8c8e180a164c2c911e50d0e04d89688393006c02f8f2f267a0722191d0e7224611e48004319813e399a185c63526dd0c16226841881ab035499f43018c064b641f442e7899a15ea154c2a928dd0b9628e851f0066142207dc66301f50b8e0008b5c85b700045c242bb800201aa155c001164d0a3e331828e855300bc01494c107a90a9e42c80ac852f10cc55242918ffe20345e386f2851f180448641b78f4a06da065c85b01950a263c283bc82d312d40b4428589ba0a5a13fc42713ed09ee39582aa84b70e449e74257807e3fe2129c03f0f5d0946089845282a7268c0a9424d8f0623aa122c02f1029090601783b284471ee45fd41fb805207ea108c7f10b1d07c6343862283d3161c14c86290bfe45520a0c78b10b205042b787d509ae12620eace9710363cf41f288010e3a0c949868889277601b45d5879d187612cc5b241cf80022cea056c0ad1111061e5e28cad087a30620a0c7ff10b2204c0a090f480d701ac9868b7082e318a468d406b839e2ce45bb867700d6297c5bc406b839e2ce40ea8b75030e2cb40b8806b16e607a41fb8b1883d33d845bb41cf830e2cb40ea8b7500d62dcc5bb8aff0ec2073c5bc879912e607a43e984372b362c644ba838d078e258c14e874516b5061e0c38b7680d701ac5bb885111ad06de3ff88590d161e0c705406b96e24eec03584dd091d01ae5bb89db036e2dd442c87a504d601aa0dbcb77111207c45968b790e462bfc4ed835704462eac58c8211036d088e3ff82bb07ca1d5c58c82118f2e14020f8c8cb16ed07a621e897283c70f945d541d5891e22545bb41cfa49e2dda0e6c78b122a004a0e3c81f103a2aba0e1ce2b29b22ff20d6c44529a1066e28d92d90e3e4d0a0c3c18711dd06460008b2283171ffc42c8813112e1e2c2b795270a9e12c43ea41878cde123a065c85110ba15ca041c0830d96215467b40838106032c33a8cd4828f2bcc3b08af4827b267474e40838002020c5438b54827304f45744083819650040a385df000204e40a38083019650043ae8da90d421b2c0c38fcd2912335442a86690ce6281c4379477022a3eb43ba8769063a25f209cc8550d42051c0659401239a39745cb87bf194633540c68138828f1a8436581871f9a2604041840901963354a00818d10aa2aac707884d0fe2518c55682250ef62934180882308c60aa409cc18f24dd020e0658cd528021b2c42a86a102721fc43f0869728c607a40418827280217640c386cb10aa1a847e687690e4a281a09cc6a10d96383c09c869728c607a43b482388273032c3658855109633543509489030e473431d8139044a06f40a388908273215431d80cb0d96212c350948919aa061c8e6897b027230cc0a3c18f028e05dc02641398d421b2c34d8e0f019650042ef818b0afa215450340cba39a1b2c42a86a1019604e412881df28c61a6c3f8847d06e6120a09cc6a10d96032ca44818710aa06440cd910302721fc437d419b8d421b2c8e688551cba066c3f8869728c606b43878eaf23de) (ReplayFast.packedGroup 6 0x3363fe88ce819300045b7409d933e027417d9044818f044488340af815e43cc3e79158815f1f243e590ea813f1b4ca65884c80fb1a9403e4093a2be1d048a1409190c622ea047c56f23fa30f2046c7a710a602b2045cb0f075e4c74203836680f72d1c55f809f1601009e3c3857713e61de2005c02707760f4c00580011359002e03d808d01220004045800b199a23d446287a100d5002e04580010746002c457806b13c60dcc42c8207249e230433089ed1b4e2762045d51d074501ee00580011329015e3508d4a80170e8c013951d07f6002c03d83bb07a6015c909808b137e27ec547921b23c6076c546835707ed022e02b92130016000403d83bb0dae024c4e5808f011a022c53f86b91cda3ed40f381e12199022e21e808a8127023c0498a9f14023c3453740578cde015a045c08f01261a0c98d93fe80af00044ea400b80f6002c400838d00ae022c06380af0fd60322057c093011a102402b800b019a104c00088af015e0bbc1dd83d3084e024c0f681e1104e3dbc0e383e5224a400c23c90e8819b023c049813d018e002c1c688010fd6022c03d805701931ddc31f8f16818f0004457800b00ae01ec1e98427011e024c046801b0372407c36b80c90fea0f9c7d88e171f6a1dd40638fb91f6638c476a8be90f9a3e92064c1b904b5022e005805705e20e34400808b0192467401889de8193032402c8fc68193002c35880af23ce01ec36b805705de0e3440084270126023410182010072104c1f28e691cda0f34731876f0eea47bca348fc702f23dbc7388e6b18163e0c26f8be9105607a41d540af801601ec05783e5011e024c0468fb11cd206d461040af8016015c178838d100201ec04587eb0eee3c5c09283970c7d015e00583d300f60f941c68427083a06e431788010126023404890b91c921fac9bc81e1217a015c06480af00b248b45ea830715250326048838d1002024c85c87eb011609ec01a40578122024c85c808d1c92015c0638307153e0ef4542407b8002002c213838700160f4c0a983bb084e022c18f848f135a024c0468091115e51344f18ccd11ea250c43389d2801703241f2807b0192002c0478093011a39a47d881eb03ce0f6c4e7407b81922004005807b07a6024c0468091019a10dc0c883e51cd242e40f088dd20060f2c23c8271275a43a20c8c08f012604f2066c08f0126033409ec3e71f6103360498091019a35641f290b8819b024c1f391248193002c03d809308da03240668a1b13de10f468240cd87a601ec00580c908da023c049808d012204f44e48a0b087210047de8e75121607ac0f680cd199a2ae442c9227155104f603d800b019211b4049843b1a0903260478a0f146a28a44f8930b121e262c9878a228017023c00586b7027a03240c88a0f13e24c2c99588308323000409e800b0d6e023c04893571399032603d800b0d6e0f4c00089cf032201ec1e980c91d960eda064c13d07a6032446e807b001613e404782211236261c7658225142e0d5c23d843707ce0f1c7d282712759089621d9353054d0886047808d012223c44838ccd1dde3b2c50b413d80f6002c27c813d133627b209eca1b146a11b45058439011e0fec7d540c980f6002c27c808f0122032451a8a1b086611b450584391f35032603d800b09f2023c04880c9085e283c047809108da27c42208f9a819301ec00584f9011e0244064843308da27bc21e8f9a81931adc110400b8122032409e800b011a394c03d8273044a431c181846c84e70244064813d00f609cc507830308da27bc21e90c684e701ec09e80910192023c9ab827306070f9485e4273812211b44f88441218d0886048808f26ad06460478091136626c49ab89c8827b032403d83d3027a076c11082730322270c36089ba83230f4c03d80c9027a076c1108273060606443608a128607088409e81db00f60f4c047808d0122100c48580cd067a0edc1818e3b15250cf61e9807b019204f40ed822104e61b0435e808f0122100c48589411efa0a9c5128a2f0afa226c50f42a7811e0244201890b019a02346668a7884e7023c0468091146a272450d8403121603346668f7d15710886064800b00f60fa4139822504420a9a112c1eb03ce0892139c6c1105609ca183ca3b21750a9e50d8a35011a024472b8e191c9610e42058a0a827b1cec064800b00f60f4c046809128d204f413982a714fe0cf472686550a060c1c728433d9436272451a808f011a02440f581ed03ce078411284031216033419e8ccd08da2ae41ed88af1edd0cf60488fef21821b9c28190c5060f19dc52742a7811e02443608a1314b2288a112ca35143610e419e8a0a827b1ceca3480c9001601ec15381eb03ce0894183882b027a0cf61ed89ec860f0244860873d21910896064800b00f61ceca3482a703ce07ac3cb83d326ea11b41128bf307b6132499e9423169d0a9e04680911c9a1d0c71e8221264a392a110c40d027b20ac51a8a1b0872282a064c3d30eea23743bb80c9232a076c08ed46913e903261e980c90eee1dd446e919511ba51a409e40c98eee1dbc1e98775001601ec0f581ed019238c441383b71daa04740f08a77077104763b787770eea38c476a88dd0dce04741dc41b7a8d2115a08ec88d101e202c33b8b950fa2115c0ed400b88861dd4221807b07a6023c04680910ede1ddc0058e251fce))))) (q (q (q (ReplayFast.packedGroup 6 0x2132004c0190732508c12c88890e3a29f43c282c7032606149c280291e26002200cd2ed074e215c00c842b00ee0dc43c48a9b10d2116422d926f021648ec12482e9056e115ca3480a880334bb40008477013e00649c290f10056012416a939500a239bc14d8a3d01e6097c85f8a0d02c9012613388dd131e2834580402ba1e20b5c167904d272a23747379255217d006604f92ed10ae0dec1b5848d00322a9c96180f7179a1fc43f9802b06b60adcaac801d005e012405c83ff27862c0a015c2d302f2420200cc09f0002127c15c81951cde02b40158019053502b6246836b06f64bb41d38857015a4bb48a284570f7a475c124892322be08fc7a5865b0271027e97683a7023e123404f82b904860deca6f885704924b341098494813f537c08f92c306f64bb4589809f01724e54062409fa9be4b0c246836b06f64bb41d38857013e0d6c67982d30e8204dc22b884d0426411a09bc36f25da32dc62f94df04921dd411f824705c2163457b85510631027ea6f80f70fde123442b809f0486092204fc84d1c561e02024c049184e0cc40f2809e813b267c04e82f71cb1047e1b792ed196e537c000825904860954044824905aa0b5c4558267137203a42fb849f28ba148414a40b5909617ac42440a98bce2ef203ec8571211012e2ef8ba28053222438e8ab501160bcc5d485f728d2498c7f140178052548c00b40458caa2352021c1f705c600fe0d086588053548c021837d00024c3442c8029008a0b144098997009600fc03e83eb12de10d2025c8590086011416288130fde4d0c014899705261e2c025837f1e7a02a40f886451fc609ac4168f588153010c022924f1d960df41db404580861e2c0228f3d06da3b2c0c582b707f60b4a022c859058e0b2c09b904080531e2c42c818b09fa00a402183fb119e1fbc82082c722860094927930d00860df45d9878b10b2012c46787ef26860a44601953480531e2c79e804306da3b2c0c582b710b2012c01493e92a46010c1be8ecb0f1621640258029058a4bb406f881306da0dfc9868025008a0ccca0c8c3914b90116021837d1d961e2c42c804b00520b1497680df10261fc41638f3d06da062c15b837f261a00943e380a9016a01140c4831512ce09748f081bf07d5037e10f92c6816b02540f980b48153010c986878b10b20b1440987ef26864bb4163804b00523cf41b68ecb03160adc1bf837d000200940548f1d2a7a037c12e817d043e0a44a048b1481530094601838524f9012e79482c5103100a6337804306fa3b2c0149523249e4b1c06c846d06da0d8427b8001261a216401283fb119e1fbc8209343058e0664025803f04d6300c5b183f31669012e820930d0f163f8c06f8ffc80530fec014404589ee012a014c859102613cc014804514060faa022c78b004a000479e804306fa3b2c27b885910261fbc036934320820b1c27980292a4645bc3f88d6306da062c15b837f261a1f1c05c8045027606640ad931f0097012c08f8c03097a068430480a8827733940b7869f234a047c025cbb307710116021837f0f16216440987ef00da4c3405c802500023cf41be8ecb09ee4d0c82082c709e600a4a91916f1ac60db40c582b7062a037c7fe819919ca05bca0c91a5008a2cf45d9809319e5011627b804b07e61c8402240df82760b72054cdc70a6e462a014c859103219dc42c88130fde4d0c926802900860db442c88130fde410416380a92b120dfc5c640a982ce08bc091819880874c3442c80250f161f943f680011d96081c0cd855f021e06349b0804307f6493c467819303023f4c0a088e5064a1fc43f987ef07d641049a181fb01be4a7c2cd85a7093a489c34b83bb015210d40df8f588153279405443bb893a0c8c09040a9893a00943e3806919e602a41dd8bb30c12140c05b8454877744ac8048f4901260a92054cedd1da63ae477080a91dbd066e10383bb0f1621643f685530fca177ca3c856f03350eee3c5885929c60fec42c82d501be0b5a022c0450f262baa1dcce771b8e1d948c543b7a61a11b401191f0875f19bc33b8fe280e31a1c03841f19b4607c21b3c853152909d621291312b0a012412e8c1f08be10620d0c989130504860008b28815b084c290408b8f4e519c056931d1e4a0ebc01293bb09c6211c13a83af263a0d9c55683470d46507404590da815b1c749a183250f4e000498e8f25075e1c7442983b9015a0174444813b2b4e55ac5348cf50c920edc09094650b023a9c16381a1043e008a056d31d1e4a1e9c98e871d064a214c444934329320edc0568cf52b4e166c2ec8baf1d4e08a401143b9864a1e9c938871d004a19e49a1855904990ede9a191fd29310ece07280e908b21ed48bf43ab810a180a005c00b0d850e8e00588a4870f002c422438180162f7a1b9c00b0bad0d8e005934c867b002c1b1431f801648fa183c00b09950c0e00592e285f7002c52842bf80163f5a153c00b10d509ee005920884e7002c49942718016226212dc00b262d00560058014844b002c7a8422180162612101c71b1bc6414438d88070a2a1d449598785064a568a100c23d1802177c5f0956683db2ccc5a241eba9620e9a0f4c2f91071079e1c08acc83c31af43638bbe83b726ac40d8fce82a710c415f815283233fac4c941538ffa229a0a4d4a7029104f60008b6c81930324000924f16d9) (q (ReplayFast.packedGroup 6 0x3220e1d41d019107061d8876d17d901f6004807c80570fd401541bfa4be03220dbc42d0e2106d600e8d148357359c33e8dce834328fc2b18036828f051c01b413f90420e22099c0011655020e04180c8825f11b402180b70ae6271435c89f481ef03dc33592870fe2205c1fd80f6825301ac55f8b25268a2d8207bc00116fa34ecad840b190e6176c849408f8d4a0322043c3f50f16009476488612b0e0df42ef90a126c254a4270925a80e30a0c14682930f0a41d43d28dd3098245bc79c940d0fa206d404740618f4e018202bc921045619a41fa9294804720044094019819201c401180190b021ef44d0401980320c943c28f6700ae4eec00c84dd00460e9c014881d0e3a1e140368325005e18f49b58377025e281434c8cef1076115a011d3bb0032134440f871d0f0a01b444480230ef609a404392d3206202c41a2928081631e1438e877b01622222043c8890f0a1c74011877b068e021c058d30d205d021e9dd801909a222243c2871d00461dec13487790b020c941a380b100ae207c40e806d03e242749dc80eb010e112c1aa8a05188d021e40e826903e24dac1a3881f277203ac41b88650dfa021c3cd40b1864a1c743c2806d26d2207c40e93bb10c2009456981f1213a2582011c81d0e3a1e1403693bb064a008c79e93690162218401287a9107207c428340b1a66a0e7a011d3bb0032134407b881f0e3a1e1403688890162008c3d582dd04d24b4c98682f281634eec00c84d1103e1c743c2806d1e7a29f49698c932766068200cc7851e7a1e1407b8133003202c440e871d00da4eec8b787c3073e0704012843e8163207438e878500da02c40d587c2816322243c28ab504da20d4a1140198f0a03dc099871d2776149c02b881d111200bc00c86970d320c340948835100a281405841298f0a03dc099871d103a006434b888927761a641868057101203dc01787850266207400c869727761c7403681f111121a64186813f02520f2402783d8827f1e1438e8a05078a29f4011879c80330064192871d0f0a01b49dd80f7249a07040178133027e06dc3e280e508ce1b7a0dbc1c1006200bc07b881f0e3a1e1403680251072008c96981b6827f006498681c1277603dc9268031005e1e14099871d00ae0c943bd87792b3a04fc011875311d904fe3c2871d0ef60c949dd924d10ca013c018802f027e202436f93a9037e0e7200cd30d0062207c38e878500da00bc02b883b107e1dec96988dd00320e9a0e0c581075106de018802f103a0c9438e89a105ba1a741ef883b294604bc2d781c11eb220dca7940f7903a1c743c2806d11120c947e9857d17ae355c1a4826926d200d4a328e05048a07142f5883b12ca43bc4ac94ba80e303240e18f810e3a1e1440f81d3039e4db4036864311120c9479e95a7036a28c43e8949f11121e1438e806d103e074c0e7936d0c863cf419295a7036a28c43e88071038203dc933847481ef207c0e981cf0f0a04cc40e832511124db4ad3807103821c7403686431e7a06d45188d730b02374c02b959d10ca4b3424e819304aa03dc16a407191121e1438e806d103e074c0e7936d0c863cf419295a7036a28c43e885811ba604cc02b881d277601c40db92ef024a0ae432686f9275630dc43241b7903e207403881b7006e0754ace88650dbe4ea4115849d27ce0b1c1a741d5903a0f644319416836b207c40e83250f0a42746d181c52ba6525c0da41d38e3a1e140368889064a3f4c2be8a311e7a4b4c9b48252839f00dc40f881d0e3a1e1403693bb064a04cc7f188db2a6e41d41c789a105ba1a5c34e822707f22ed441b81b70755070e064893d00ae05820dbd2030f4506d6969896127720c4c99941ada28a03bc8af4057835a0c9438e878500da3cf49b4930d25da005c40f805727763d9c26881b503aa40446498a0527664a020dac85d103e20749698da31e2e07a20d6c3250e3a1e140368f3d26d24c34976881d111206d43ff81b70d2e1a7451882dd037a06b20dbc71d0f0a3cf440e92ed036a486c2be83ae836b0c9438e878500da4da400b8ad7073e3f8c2c183250f0a1c741d7828683430d34940419b8f3218ca09ecef7006d032600080c90342416409e40c996d203245ac819b006e04f45b3801716d60a3ca8e806a834304f43378b4a83372d9c09e81d31695065626b84e92295062e3b080368313109c1c694d5082e55d49cd4183836a03aa0b3c7970f3207aa0b2c5fd006d05061ee820317b102861fa80a082770004597413980022dfa09bc4bf198d047e29c803681ef0ac407540f3845a11ca037c11104b900de000803700de00e459a4037806e000459e4037806e4c340e7403780de00dc0e78017053204dc1ab80f70f32140481e811f086e1c7419280f300de000479e8b1511124eec58f880107ca0e345fb82a081ef03dc0008b42826f000457d4037855600dc59a82ab1f8601ba08fc35727f503de927806e81e71e140e740c583da01aa056c7d112b61c8ca9740a98296213a04fc6b314d6138c14982832836569a03bc2170cb6088203ac7d10d2101461c986be802b01d400a40498d5a0a5a015c009213100a63fe81608013002412a880310ae1edc4248489090a11444438cf70e46060c0e1892480130fd40044019836e2682004c019009e1e1479e8a0510ae0e6412a89a100120b541b5848d1c56) (ReplayFast.packedGroup 6 0x2682053c4270472000401993d500d62d8404f8b7d084e4f5402884190ff216648d584d72775027e35881a5037a4cc435c895112ba052c5be93c10e3a54b404f8071052a1bb202dc1f70066109c11c862f05de53a401e80b5104e0584178901f037220141c689df02aa071c0de92bb08c2029c6a1831308fe06c402d83e301020b5a053c7bd0492029c05440b5884e407c0de838d25761184402881d1b3a02d40f741f78002063a01fc03f229106d60de8247050d05ee07380d701ba1782047c7870e4628c404790ef1f9e1fc43fc81eb0369028e0388cd680af27e4000805716a901c65c28165168d015e490813500e23a0468b8057061501c636883f5026a004435486691bb24a5202ecdfb07da35c2025ce6b21d60bf4824403fa2aa19f47d94013803a00e4009401d802600fc03880a3003a006c00f84df09ca014c02e947928ee1aa4a6f959d0cd252bc3f8832100961d52051c4970026135c03894df02f6045408795a10506028a0bdc03f092e138c26e801309ae01c4a6f862d0bb6177c3ac82ad2b4101c601f813b092d00fe0fb8013007e125c03890f482db09140e2403f802607dc7c6803f02f6537c269914b0566201ca3c93970eb216a43d8958902da4a8a0bdc2b3100e537ca3c958d111e51bc2d6403f856651e43ac87dd21ad004e00983190575004e01f831902f6084c24b84e302764c3424b801318ca1b6c18d4325809e021a18dc4970f163cf40098001074e2cc403d886106fa334c9b082e90e82013c502810f197d084e01f81f682f700fc0bd81f789ba125a0bdc03f0002125c27183190276004c8d294df08ee306c1098c65261a01be55f807b0466332a01fc8951f860c6403786290d5e2b0c09d817b076200fc36d831b216e066c33781a91bb207dc647431b807e0c6409d8c1d02f610f485b8cb883374b7c17c863080df0c640bd83b100dd05ee01f8319112a2b6409d8bca80df156c07b855905c217dc47783fb185e21fc037926e82771374658403f8cde00fc09d84dd1b02000458d413b8cde00fc3e38319031618a42718d81179100fe3e38319007e18a4271818b00022dea01fc3190db6156c2ac84dd007d04e60f582450c9900fe52f87c711de0ec407b82e10bee11cc3e38c01076217bc09d800102722dec21e803f033605ec1a889b8807f00fc21e813886330c6426e951d092d0c66a8e83a7092e00940c582da862b0bcc8ab43138bba07ba0eacc8b181232ca047c269011e43bc13681c5005e51d20e9c6c1052a1bba0b3c18f03a62c945c38abf170a1e1c5be84e317aa2d840ea856d04d2069c33f902912ae059c487840483a7074c3c88496806f13ec01b430d89fe00da184c525006d0c162978036860314b401b42f78a5600da179c531006d0bb629e803685d7152401b42e98a6e00da173c545006d0b7e2998036859714ec01b42c58a5200da155c543006d0a863008036853314fc01b42978a0600da14ac663006d0a4633d86e0851f19ec31f41cb8cf6072a064c69901910a1e34d80c884db1a74064426b8d3e0322134c57d0191097e2c080c884af160c06442558d920322129c6d5019106f60de80c884a318ec064424d8c7a0322123c6a70191091635180c884871a8406440778ba201da054c6b101510726210830480b7016c0e4422d8f0e0dd206fc48d01bd073600b81cc842318dc9c542079b020d92005c065001507ee2128c1e83ab47c461d41b78e520b9a0d8c7f5042106be336864a831f4c345be417f8d8e2d8207dc0fb2b2e00da0abcb7d17b62d520a0c141092d054e2ff8b4681df00cc6c18001157e01ec598823326ee01bc8cc8e34819b01ec66b4045808a03bc0668f6881df1cf40774045808a3da432b91be81c706a402140cd87ae195c39f91bc80c312cc10e403380c200cc16f81d4817b15840d78036811b0c0401b408b8aae303a030c1fb05d6493c04584968067214c06681530f063d1c01980610fde2ac2030d41f15061e0c3d387790b02507c12b82df011a214c13482ed00c23e449938157042200a436a8ea72b3e23240c74061a83e0bb401787830f4e1de412b806110863fd4a41406180c200a4351941d1f9a06dc82940339e8e1e9c3c18853017a1d9c3f7941f0ef2038c0bf8033245a512c2c287e9264e039c80d417f83f60bcc476908f264d038e0fd8e7b0766552c91640bd85be1e9c3c181fb017a0df473d83b30e72183c1cd817f063502f61268f4701c6214c00091fd0b3a10d405e81fb129200a4184908f00c106460008b24831f192c328818d031e0b320a9c153092d05661ae81b082a7054c3c58f3d1ee9054e42987ad02a653940ac878f0fc90566a6f81590f5a054c3f38207137a06444c981fb0002090c128822d2a120b5c16a8bf904ce2b049bf42438fce571c1a5855524cd08b660d8aca82a7054c11688031e0908b600089e920f9054e11692b502a508b610387ad03f6214c06780dd0c561f8c3c5815382a6125a103c78d113e081c0008ea302a627a2103c78d0f5a081a115c001168d07ee95581fa844317ec01b4213804a044c309801304b9081e42987e4833f067c0fa41bb83760322101c8ff019107ee012849683e7104c6ac41f19f82462c33e917c83db25bc06441eb8c6a03220f2c38d0ff507563c187a7100a0d9a0e9c6ab24fd06c60d88036839f291406441c58d2e))) (q (ReplayFast.packedGroup 6 0x2afc01980090dc62d1c5c2802b07fa012409481a70cda255c5be88c700ea20849af407580022afc0148ec123be04d403d81dc80530584014805b927a125a02bc4dd035d00a60048029045617fc0b086e3000200cc31489e916622d8414a804903d6015c2b687d100ea2574378892f04661adc55f81c303da2524687865b09662df466e84e919ca2ec402d40758bfe24fc2c88d191a1e131417b81cf031a331202bc1610012000401583fd005208ac5b0804903d6091414a8b3113d205b413686b704a60694497895d12be2df4483894d1f1e19745208b1d052e073c0ca83a71f261cd2024c2950bfe000435c906116fa24bc2b6878512be54dc4a683a7052e1972004c009005300cc16d4009800201ac0148009029221540048049010600ac1fe803300020e9c4f48abf16fa2d540d3828516c201c4254829719c6343ca3b81ca805301f4004c075000201ac24b8057010600045a38b01001200ac1fe89d1157e01ec01481a703ba230c45f8941129e1a0406986b7012101d6000806b00560ff4000849700ea10d43c2871d0106215444493bb1752107c21480e90d9e1ef405f928880eb215403a8a4a805700ac0008abf00420642015c02b03ee036437181d1006600045808b85166201ec0288357046603bc61a40d9805600040fb81d100662c045c28b3113d201ec035835710aa2df45aa866500e203649bb887919f503660198001199e033408a80c1050218b2014c02900021c743c28ed9026d00ae015819081a705947dd8595098a15b424b82dd17aa56bc4d040a9933202a202fc3e70b6e0f849768ad91d2e206c42c80d31b72036c8a282f7019e44e431485870b56166c737805f01b243c4076904d020e1cb408141078b363c2425b810384021de206cc6290b0e551408a80e901b103b60818e6e80bf0f9c0698db901b6451406782f7227216dc74b88590c52206c40e90d315b203b402f950282070bf4508405f87aa017c2d48de281db3a5c42c85b71036207431490d303c5036e74b8859103a206c1f38d8115b216dc3e880b122ae0bb489c85f909624b6406e80da81a73a5c40e881b07ce2b64a6f80d3019e03b46d78db30fa20b2c6d684b101b64b62076d4df1d2e207440d83e715b20aac1759133227e12c428e87d101b7036c2dd805903c64a7206dcf3f1f9e13aa069ce9710b2207440d85b707ce034c0588cfe81b30e0c17a838a816302c431440d38b6e3a5c42c86290b0e0f9c9768ac30352537c6c082c505d236b46db85ab0b3634a46d880d301b60b8c06c865b26aa354449d817702fa224c69e88b31ae9036e39e87411b7633cc1a68c0081b30b8c363958a81a718a42cd8db11b6e2004391873b095e174403484f70c52161c561875b0eaa0a7415a85df172e48a43188d9f1aea03b42b8820d126e24d413d92e5065a144408b8daa819f033c17483051b65033e18a8db88187448417b9122815701ac1508b84814f3f848ec867d2395027e6f2867d1be1008624b8785004101d600086a916a9016e402914b0ff5014606c806a8043058424b802104ee25c2010c00100ea495c358849700b600840e6805100d6027c5b0407580ea136c24b407580b62e1c061849703ee016c01081cd10ca1ac403a8427014e053406d90e30e3a06e406740a79662125c02d802102aa029c9b6909c814f016c0108497039a2e1403a80ab084e029c0d280d312ae05fc34040d386ae247c47b80d281b71ac400d84e91762075c39b870b2b6503660a98b848137026c13640b5816a1c4a069ca9705fd033e01a82f128fa1dfc2f28a20816b184414840ab83ee000458040a9852a3532053c357083a106416c8437123901d60de807480a337e40fb842700a2029c06b824b245645ec054822300b60084404827f004f07d401a8e2d096a009a054c05b00421fdc84e802709aa125a053c42703ee016c01080b5014e07fc91580a91c66033c08180750156288425984b9034219840838df901a6120421b88b918aa31fc63e848f18d217fc85140d3884e07fc71984b309720684661849c819f109c0288bf3017207241ca83428153016c03a810500b602d42138021014e07f491581ff00a201d40548109020e040c067848101a60e5c093828f096a12ec0d085650cf1034e02d80b529ba103c213922b004209fc71681f529761de43a782d4819f109c02d8021016a029c0ff81fd245602a421381fd03fe041c24e81751986470a054c1f700b6008405a80a700ea03ac05c81c9089a1fe484e822f036e08443188173129605dc26a929d03aa430c8dd91d305e637d2010c02129c20da203ac05b048e01d404d80cf01b2036c06e8021036a495c2244075884e091c41380a901a6014403a811d0ff2093420c841d006a0d1c746411d884e091c03a805101921c04915827f0069034e12a825f036902a62138247104e016c05a80a904be06d413685eb02a102d621382ef083a106c3fb94cc8153091c03a842700a202a491591ab213a00d420e81ed21ee0c42054c0a710ca02a49d481b48153029c12384270152044408980d3084e02d40cb8d6a816b065c20d40a981d638ac10f8a330191029e11f824e80eb094412b826c80b70584000805b100654dc3db8b7d127a01d202dc3ef0002016c213823900d600cc1d380c327aa2d8404f8051014e119441f9221288e080c35c8497023a) (q (ReplayFast.packedGroup 6 0x3d1477190051e5a0c3401b858701e1010699c8008800f0024041800119e601640c6819305823b8c802915700821ffc467881b103e001c0488e6b0096304c19381d91575001e004803d00b201043ff88cf103a0ac415981db22ae537c92782c121d6020c0c99005010a19d4000809722660b1489f87b3000e02bc25d8517291606cc0c1807e812f002401e91490ffe233c40e82b303b6020c0c9900501fa06047a2820900ca493c04090490cde000471c958102d2345489f946d1262172c03f95cb082a449c5d390ba80ff0024041867504da041401f4041801200f402c82c121d6020c0c9900501fa06047a28209031a3b8c08d806522ae493c824808f07623a5c1578977103a22b4967888b119a010473580912292025c9a7913f0b960a2c1c09547065a456485d91271e8607cc03f4097807a024440e881b21d6020c0c9900501fa06047a28209031a44cc2da82c509224e5489f81d11dae56b40458237046a07cc118915481230024041866f1e621f4489982c5227d023e00480fd2092011c8ab80830cde0d6c17290bb227e098c19482c510da44cc8a492a91e62511c7358c15224d01660048db3010619bc02f915700420aac17291330ffe076c275929d119e016440d881d10e5014e098829f00a60f542c9882322de47fa041c0092436020c8a992d922660a648ab408781d2147a041d153227e0b7c8ab407f807e0a1a03ec2a118c5007600e92d92afd01ee085808c80eb00f4090807b00fa01d4247807f1522000458b407d80120f940a2807d00ff0024000924f16ad01f601e8121091e08cc000807b05a22c84004848f00f620048fa8009007a0e34360812104660f94400829503a6254c4af8437129a0f340ae865e80f700045a44075aa3a0022038cb051c060bdc691406fa5da002202dd2a9048100f601e8f07001100f600488cb001223bc3308001007a2d245a78b51002e2d4c02d8b5700e201bc035407185422432037c9f9001101760178bf9067d016e941800880ab015417582cb060a373202ac0551bae0c246f0405780ae016c02e806f0556027c6b6406fa33619f47e2405d85d60b2c0d5405b80b60bac1658dd480b737c415591a080af017478582ed014d015617682f3232d013e89d91590612451a024c0cf004236ba01ecfc3001100860678021228900ae00487ff13565634586402985c62f143608bd2804b2b0c287890480430bac89f401d8012207446c4011852a4502004c1f700020044598849702c200740f5802b004200945f780710056002403d8b01092e0084012802906ae0b6a014c02b092e00840128161003a07ac5f78245001201540088cd7199e09f45dd4021803a00ac00480210052058412281eb00aa00445a3806b00f60884037927d19ad00a60b0815f092d00860158161003a07ac12284970042015c4cc40218056058400e824503d6002402a8497127a021a004c4971112058400e81eb092e002426b89488013058400e824503d600ac0048021027200a40dd81ed04da178c9d581f9260a345c87b402982c2125c00e824503d600a4ad3402182c2007412281eb004200a604b809a804305840a195a7092d007624b81610056537c00e81cd0012125c01281d5020a2d8403d804919b22a042b7401d807a00ac014849702c2008476c93bb00f6007426e80a28093002424b802503aa041424b83a702c2057c25482971a2100f60158b01001200a4008849702c22d845c386c7007a2e141ab893d004201c403d8ed9199e33640668d8324c100f65b08b870d8e125c01281051a3900a601e8029170d00f65808b2516c210ec90a8abf092e05845b089e90d8e073498c8357170900a601580088023058402780110012408c24b401182c20124431805b0022108401e802900fe23a2008c07502c2016c0f58049009e240c00880d11d0225541d688e90b36023a03ad4070091016e02d8903009d016e024816112aa016c024800102ce058202dc16100921aa443183f50cd23a04490825911d2177405a88e715c901260008b6100022e1c03a805b00920754041807d000201ac58e80ab052a124a03ac0910321016e02d81608093058402d804f02c201d40508001009205840f5824500fa18a44cc805501990286048808300fa00045c38b8502c22df45b0806b164a2c7422080fa809301240274075844601d2048c001031e125c027807d000200840b09023012239fc0529233014102960278161204600840488e7f05060a4c38d807d00021cbc70e88b724a619b4050c62913320332048c04f02c2408c03e8001004253f4741862913322a0406640878c520332041c141009d01f603e804f02c2544c24b407d892e058402792c90b86021a027c16100b6013a03ac6af03d609a421f8074809f00ac027407584d201d2027c16100fa013c00888e8809f01f41fa86291332020c02780ba810701f44cc862902c20fd40008083196e0284a778b8f0199020e03e899902e101f60048325092d01d60f5816c80a3039493b40499f02125a015c00102ad00a61219094801305840008b610052215c024842d0d620fbc125814b09ce00240e78617062e131a004c0490052215c004802b07fa00cc2a386b1029610b412581fd034a1b8c052866d01510126024824503d600cc00080090dc601440148b7d23be01ec02a8cd70c5204ec0d740498002) (ReplayFast.packedGroup 6 0x804090823d29461dd47a1808d003201ec0ce8123247a053c05c8075077501ee04880190b82000c672881b008e1fbc036881d11c60614144807501de03848dd90971ec644247818219066e04041d140758006027c0688301060a03848ed835f03c22eda020c0bd0122206c04d881f008e1fcc00e93bd0fde01b43988f3d013e03cc02080c1027201ec03a40c1a35612cc3bc404181b2011c3f98091103e007405e841919ca206c79e87ef0e621ccc3bc819d02464ba2014c09110362f1c02387ef0e66027c001808d058e00a4180830501c2079a014c09f01a20c8c0418041237e03848de91bb212e1cfc0144041852a0b9c8408040817b007402387f30122207c06c80d1017a08a467280b4817b024440d80470fde1ccc04d8bc7013e03cc06880d902aa023439880bf000629f4060810904f2050440f87f3003a3cf4a8887f1103a02f4064841d016a48dc102877909664ba451085a50232032c07180ef85ce4512071d1bf111a46f48dd90970e7e32aa065c301060a17148558f7701ea47748ed83390cb60afa05ecaa3284502de048881b01362f1c79e80d9008e1fcc40f801d2a221fbc398809f01e6034420c80b719ca000c1008ac301c502de05b82e7060245da05bd189060a45ca02dc5f702a6129a00ec0d901a201fc048881b008e1fbc03687311e7a027c04d80f3017a24f4086801d0276000c05b80cb0442016a05ec0d901a203b4068807f19f902de89183012251010e03f8042808b03ec05e4043808603bc05b804513e904be0b7812e81f7002c2c9405b82a203ec5db403d8d720aea005c28300b5001e003800a804b00f40124155807a066a0a9c03d2331017e01e8a368013017c0044151807a0702011c023001104be01e812e829b00f413a4017802e00220a5c1db0011052601e8568828b00f470c4143807a07ca0a0c03d03d104e601e850e826f10c400440cb8196002209ac03d030d04ce01e8470826300f40fd4129828a0022093c9ab0011048601e8748823b00f46a34117807a360a060c03d0181042601e82f8816f00f405b4107a4ea0022081c671001103ee01e876c81e7478c00440f1807a5612077c03d138903b601e826481b73a5c00440d99b020022069d09f001103469098008819f50a400440cd807a353a05fc03d25bd02ee6b78008816b00f450a40ab9a6a0022054c03d124d029e01e8360814b00f436240a394060022050c03d24f1027e92180088137486c00440978cee0022048c8190011023e400800881171ffc0044087807a3062041c03d026501fe01e846c80eb00f412e4063807a0e0a02cc03d1845012e4098008808f205c0044041807a2e9201fc03d184900ee3378008807337fc64a4037807a37ba019c07515c100864118f14802b0fec004400d80ea2af2003c009007219bc003400b80121d3401e80090cee40448fa808924c61fbc2b5952528d212c407480d701ce49bc103838314fa34b455093f10345001e0448c0d2a4a035c073820680070024001867723ea022480892631ec220643f895250f3651a440e80d701ce071443f8207007e077c9e540038012000c02f8009007a003489f802121d600540058cf30656000c40083b1000e020c33a8181031a3d1416483cf1dc6493c08d8077071a49e48aa400d8012000c1d8800b19e6001c04186750fa2452401090eb065600540068db3030206340c98f4505923b8c802924f0236362410483070b9a4552006c009000601cc02f4003801200f40058cf301060084019803b030206340c98f451dc6401492780030e761ffc21882a5119e449c40e846d001a1f4495787f9082201fa006c0090ffe1d64933823a8007002401e8083007606047a28193200a08248ab924f004243ac00a8033001633cc33a80370a3e452489f85cb0e82003402580028077008400582d4804300240058007010619bc1638db322ae0084155913325b212c40158f08806700f400485c121d600cc89392ed05f100ce00a800b19e60cac0338083006609cc138887d001e3d140c0817702fa36cc771803b200900ce041821504163d140be9004802b020c07c80fd03264012001c00b19e60cac0418303044a000c43d8363030236ca005c009007a001c15e8db300c6002c39d82b3057243ac07c924f22ae008415587b322664564057890111520be48aa8387224d002e00482bd00be0af41728020800f0024041800708623b2c00a8181031a064c7a28ee3200a082408d800b011e0b04875400b801200f4041801503023d140c68ee3023641240238193200a08240038ecb086200cc33a8cf304c200dc8a48041227e12bc1b9800b224e012e32d81e922a90106004803d19e6020c00a8181000e455c7658431006619d481f808b0a3e45648aa82f90e7e21ec014401580b20b4a003c007053a0b4c01e806f00824524824800704c2019c0418181031a064c7a28ee3200a0824023811b0096005489f84af06e60a9c0059127115a196c1a0897722aa0ec40794015801200f4025808303023d140c68ee3023641240238193200a020404280412292001c13080670cde021c39d81db054a4a748939133018212b417a8014810f00f402594df010a147c04380e707061e24056404ba876001a020c7d1000e0a7402080378012020c3e8913f0cde455c06780910e820b140c0818d0326020473582e32266)))) (q (q (ReplayFast.packedGroup 6 0x22c025881d19ca05f440f81fd0016025c01580790076011c01b804314ae05bc073801a8017003c005834b00de029a005c00b0116001c007817d02ee01e404b8ce5008e012c40e881f03fa006452b816f004a039c024801b8fa217e402b82868033003c003800b0116012c40f806f0076025c023802f003600c4095812d215a2f3c3fd871b07aa03b400c400b800e003c03c8097008e0b94005816f005e0adc06a80488017001c03c803b012e011c0728ac3056e000c005859300a9011e0078181000d010e3e88031025a0f541da805704d500de007800702ee20f40188024803b0a3400e40298a3a147c01880e702dd007e21280b4803b052c30340138a3e035c07380ac801f011c03e8063002e004c007808b024e1c6c015881b103a0ac415e801d0c522b0c0588fd329d602ac03a95a6803b018c0098059001e049c40d871b0e620074454881d0fa2022c03e80070bf2037428b95a724b20a1c01e8d02803b018c007807d00560af4024400f80c601f402c80170026001c01b82c7057a064c021801f01aa000c0148cf3003a171c0074043802e000475f8bc700061e44062401f806e0214003806300fa064c15e82c700b2004c679807b000600742e38029001f007c14b84551e822be400782fa803f004c03180170002007a014c07d006e0af40098063002e01bc000810904f2115c00f401d80de004c00e814122be0c148a1401d800e018c03e803703260af4163806f002e004c03f804108ae010c014801d064501fe03e8037057a33cc031806f002e004c8958093005101ee00b806f15864b5460089a0806f00dc024806300fa0a3400b801301aa01ea01bc06300fa0a3400b82e50a3e00dc16a407d9112018a02cc059010501ee02d926e80b3011c03180590296049c40d871b0e622074045801700260004ac682b1057a2cdc0018629158602c4a7583bf015601d6092922903310166171806300de005c009800700b22f046468c95012e018c0378017002601d40c582a10f22000c79e80d502aa0adc840405980c6005c0008b5f008e0164031806f002e004c3cc818b0542000c06a8c011a3d0166031806f002e004c6448bbf0f32062c21e912d00b2458a036c323061201b203ac2bb0c5201f40014063800e00ec1f8405b822a018a023c097000d00fe58382a116150076182912c8033030c6d5401380f2001a008c7950b7d001e00880470fe2024440e80d90206001c001801d01e600040098b4901ee192c170855b10fd004e00c8001169e004402387f10122207406c8103000e000c00c80f301a203dcaa4864b23d60b843d192bd1faa004c0d6401181b2016c0038003013603cc0688083013e2b0c0d48011010e00fc14a8a628023016c0418297013e001c001805b0106026c75f80110575016e068805b017e001c0018109019d01b689090e508f23ffa02dc0070006026c75f801d00b60c8c87682df25e1016e0038003022a0244023809f019e206c3f78b990bb21de2014c043026a0a8465e843d17a1001e06c85ef000e00a202cc10904f1010e02c82a1010d01060288f428053026c01492d900820b9c18091448083026c01492d922820c148ae40298bde007404d8029226a401c1849141181e456c1e886e9057500a62f7801d0136047c180912f0a3e303c1e88028806b08842474029860244bc2f391370dca0aea00fc06b05422e0200ec0350052011c3f88091103a206c06c809f0032026c07980d1003a010400381130086007c02d860b27520714a34859b0acd016e2fb82e10f464b540e24043981a03dc078935a803f036406880f30136006404f80911036207402387f1005200d400e8041000e0004021946928f2176c0ac935b0062007c243815b0345010e068809f020a0364079809b0032024440d881d008e1fc40148035003a0104003856700b617dc1708aa1180205bc0d1804312564fc202dc0d901a203cc04d8019013e024440d881d008e1fc40148035003a0104003856708521fbc30594ba808302343148ebf158606a40898d370272010405980e90bbe02ec1548593056e04ba00ec04701221fc440e801900020072022c7d1181e0712020cac3035218c42ec81c4806b034404f80d90122206c40f80470fe600a447e807f017e042488c80df02622c440a64029808e1fbc048881b01b2034401a8029017e042488c877a805300d402387f30122207c06c8019013603cc014841708320d6c672821b00820b3c01b80c680833af451e4035808e1fbc3f88091103a206c06c809f0032026c07980d1000204841bc823d059e0b54051849f17f20224040818515ba00d4523864d008a1794318402981b2027c00c809b01e603440008029022e00dc088811d26e64ea402080430a3e1484044849f05a50106000817900ba05ba014c0d9003200040148bf926f6000400c849f008e1fc4048881d01b2027c04d80f301a23af414d826705aa022408581850a3a19340219211008900a600080470fe2024440e801905ae00760c2864d169d006604d80f301b20244023809f10361fbc53e873100320cd402d80068033024440d8f3d0136036402387f3103e0074a88809f01e602f420c8ce50032010456193b9043600a200cc0d9008e1fcc048881f003a02f420c8ce5016e105c40d809b178e4ef479e95110fde1cc40368a7d0e6603cc06880010692) (q (ReplayFast.packedGroup 5 0x2c0478107000e025c44480051b7643cc8b08181031a064c7a68ee9201a046c07e802322c6207400888e10a3a12ec02280af007a00e2008c00b1e9a45841d89147074a01dc0418353191d00164448007012e002c04783b1000a36dc1668d9f0baa0abc197801102fa0f041e18d75216236ac07e820d180e11e412d8917088d0046005808f020e001c01d80971aa20044009851f216254bc282817b01ce0e343c4801e8027002c6d6821700ca17541d8813d1b5e18a4255865b0b0e058c45692cf126a29542b88d29298e36c2008c21700ca0cbc2ea800b07624b642758daf0cb6058c9678a5504e234a42d580f8800b2224002801100320d6418782f5012a0214003818d01020604005808f020e025c009801b0046207401280030c522b0ca638a19074204cc151914b1591009601085ef004a081418f90f1060a439a012c00b011e02a4a1383cd0bda15fc8a5402180ca01a47a0401da1e20b2c872401b801633cc51383c900ce1de40a18e331b2e083c001831f21ca0c248734019800a004400595ad0045004604a8085000e064c0408181272a4c1c00882cf0d66001c0c9818d0102060400582af0046206c00b8019019a4fb47f4401984fe51f2008c6b30016023c008826f11ba0e3413f802703110046005808f144e22141e481e528f5001604280070326063404081811112002c04781070076025c00882f5013a006400180210132021404080070302002c04780048033002c04781070c5200740124011810a2224005808f020e001c01d80970032006c09f80110c521e545c583a10439004600d80070016023c083803b012e000c008802180020312008c795002201842dd401b813202140038193031a02040c0800b011e041c01d8097003600740128005800a237481593f500990016005808f000e00ec04b838d1a4a34541e68005004211742bb850c804b002c047810701aa2b0c96a801f071a34546a98022803f002c04781332905007660993f300a608b43184019800e002c04781070076025c18e8019003718a40018035007d0066444800b00320abc1674019810a001c0c680810302002c0478107012e00645678afd0f0e1df49f6819f0aee52b200cc0070076025c161821c802f2074237400fa002402432d8f2a8017001c005803b002e0fc2005c00b000e01e404b804700360354314800f0f220b5400e805a801f003c003809700f2006c561816f00760f54095879f0c5201bc0aa81a901aa0064014800b02fa05dc672804700020b54169805d022a02943af801f25aa01c402f826b028e07c200dc00f000e025c00c8029008e012200cc00b0116234c007800702ee) (ReplayFast.packedGroup 3 0x1c04b800b011e041c87b921100064f8402880eb275620e4102816b044e37741e693a700420e44007808105820134011881d087e12cc027801d00da0cf2007c00b076236ec6ba8dab1aa235942e480ff06761c9a002c00b000e025c0028009000e0604007803b000222245a7400f8016023c08382c9057a008c13c9335144e221440d85a302910016005808f020e001c04b83b1000a004c0c082c9057a064c0428a27110a33cc0f281490a3e18c422b800305c60e9400785d3067203fc112820d04123d22009c00b000e004604b8008800b002c0038097000a0024005808f000e00ec000818105820f3c0698b4e800b))) (q (ReplayFast.packedGroup 2 0x60028137000e00ec019800300020a8403540098016023c1598081005900160058007012e00140398008800b002c0038097001200140038105007600040c68193001e02840df800c801f001c04b8005181e0604040800b011e041c020800f0bc64f8401d8ddd079a4fb4164914b01a6130c1d0855c801f) (q (ReplayFast.packedGroup 1 0x1bc00581290016001c0088005000e00040c0818d0326002c06d82b315a2005c9d38ee5028a54fa000c007012e00040028137021e18c42ef80dd0011) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38884 : (runProg 6 (evenMask 217) (s38884,get4 s38884 0) p38884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38884 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3048 121),(R Z7446 u28 28),(R u1 Z5 1)⟩,⟨Z703,Z4343,Z703,Z703⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5588 u42 42),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2047,Z6892,Z2047,Z2047⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3353,(R (R Z7595 u28 28) u116 116),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z892 84),(R Z4620 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1633,(R Z5791 u107 107),Z1633,Z1633⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7017,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z3575,Z7706,(R u7 Z344 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5206 u26 26) u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1771,(R u58 (R Z6545 u28 28) 58),Z1771,Z1771⟩,⟨Z2490,Z7153,Z2490,Z2490⟩⟩,⟨⟨(R u76 Z581 76),Z3875,Z7787,(R u76 Z581 76)⟩,⟨Z1228,(R Z5409 u26 26),Z1228,Z1228⟩,⟨(R u117 Z1911 117),Z6802,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7299,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u126 Z3207 126),Z7469,(R u65 Z24 65)⟩,⟨(R u71 Z740 71),(R Z4434 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),(R Z5642 u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2073,Z6927,Z2073,Z2073⟩⟩,⟨⟨Z268,Z3412,Z7619,Z268⟩,⟨(R Z938 u20 20),Z4672,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1655,Z5831,Z1655,Z1655⟩,⟨(R u126 Z2377 126),Z7045,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3620,(R Z7733 u28 28),(R u65 Z415 65)⟩,⟨Z1125,(R (R Z5330 u26 26) u42 42),Z1125,Z1125⟩,⟨(R Z1817 u107 107),Z6713,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2542 121),(R Z7178 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4094,Z7809,(R u76 Z597 76)⟩,⟨Z1326,(R Z5434 u107 107),Z1326,Z1326⟩,⟨Z1954,Z6830,Z1954,Z1954⟩,⟨(R Z2849 u53 53),Z7338,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨Z788,Z4482,Z788,Z788⟩,⟨Z1566,Z5690,Z1566,Z1566⟩,⟨Z2164,Z6964,Z2164,Z2164⟩⟩,⟨⟨(R u7 Z304 7),Z3452,Z7653,(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),Z4952,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1704 65),(R u58 Z6001 58),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2407,Z7076,Z2407,Z2407⟩⟩,⟨⟨Z472,Z3675,(R Z7750 u28 28),Z472⟩,⟨(R u71 Z1163 71),(R (R Z5361 u26 26) u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,⟨Z2623,(R Z7250 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z638,Z4226,(R Z7830 u116 116),Z638⟩,⟨Z1381,(R Z5480 u107 107),Z1381,Z1381⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨Z2868,(R Z7368 u116 116),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3305 126),Z7554,Z88⟩,⟨(R u1 Z814 1),(R Z4571 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,(R Z5750 u60 60),Z1592,Z1592⟩,⟨Z2242,Z6988,Z2242,Z2242⟩⟩,⟨⟨(R u71 Z328 71),Z3505,Z7678,(R u71 Z328 71)⟩,⟨(R Z1049 u53 53),(R Z5018 u42 42),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1754,(R u58 Z6257 58),Z1754,Z1754⟩,⟨(R Z2453 u107 107),(R Z7131 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R Z515 u12 12),Z3762,(R Z7767 u28 28),(R Z515 u12 12)⟩,⟨Z1206,(R (R (R Z5388 u26 26) u60 60) u107 107),Z1206,Z1206⟩,⟨(R Z1865 u116 116),Z6767,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2672,Z7273,Z2672,Z2672⟩⟩,⟨⟨Z680,(R Z4295 u26 26),Z680,Z680⟩,⟨Z1427,(R Z5515 u50 50),Z1427,Z1427⟩,⟨(R u71 Z2016 71),(R Z6867 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2924,(R Z7390 u116 116),Z2924,Z2924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3069 u107 107),(R Z7450 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z4364 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1476,Z5597,Z1476,Z1476⟩,⟨Z2055,(R Z6899 u116 116),Z2055,Z2055⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3372,Z7601,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z901 84),(R Z4626 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1638,(R Z5799 u107 107),Z1638,Z1638⟩,⟨Z2323,Z7021,Z2323,Z2323⟩⟩,⟨⟨(R u71 Z364 71),Z3593,Z7714,(R u71 Z364 71)⟩,⟨Z1105,(R Z5262 u50 50),Z1105,Z1105⟩,⟨Z1779,(R u58 Z6589 58),Z1779,Z1779⟩,⟨Z2498,Z7157,Z2498,Z2498⟩⟩,⟨⟨(R u76 Z585 76),Z3885,(R Z7792 u116 116),(R u76 Z585 76)⟩,⟨(R u121 Z1270 121),Z5419,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1925,Z6811,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7303,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,Z7474,(R u65 Z28 65)⟩,⟨(R u71 Z748 71),Z4443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),(R Z5657 u50 50),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2077,Z6931,Z2077,Z2077⟩⟩,⟨⟨Z286,Z3420,Z7627,Z286⟩,⟨(R u84 Z944 84),(R Z4691 u50 50),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1659,(R (R Z5841 u50 50) u60 60),Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R Z7058 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u65 Z424 65),Z3642,(R Z7737 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R (R Z5342 u26 26) u42 42),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1821,(R Z6721 u28 28),Z1821,Z1821⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7185,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z611,(R Z4116 u60 60),Z7814,Z611⟩,⟨(R Z1337 u122 122),Z5438,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z1962,(R Z6837 u116 116),Z1962,Z1962⟩,⟨(R u117 Z2854 117),Z7350,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3259 u125 125),(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z795 76),Z4495,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1579,(R (R Z5696 u50 50) u60 60),Z1579,Z1579⟩,⟨Z2180,(R Z6972 u28 28),Z2180,Z2180⟩⟩,⟨⟨(R u7 Z310 7),Z3469,(R Z7658 u116 116),(R u7 Z310 7)⟩,⟨(R u84 Z1010 84),Z4965,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1735 u50 50),(R u58 Z6037 58),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2429,Z7089,Z2429,Z2429⟩⟩,⟨⟨(R u76 Z478 76),Z3689,(R Z7754 u28 28),(R u76 Z478 76)⟩,⟨(R u71 Z1171 71),(R (R (R Z5373 u26 26) u42 42) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1837,Z6745,Z1837,Z1837⟩,⟨Z2652,(R Z7254 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z647,Z4251,Z7834,Z647⟩,⟨Z1388,(R Z5494 u50 50),Z1388,Z1388⟩,⟨(R u7 Z1987 7),(R Z6854 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,(R Z7375 u116 116),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R Z7559 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R Z4590 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,(R (R (R Z5759 u42 42) u60 60) u107 107),Z1598,Z1598⟩,⟨(R u76 Z2281 76),(R Z6995 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨(R u71 Z332 71),Z3521,(R Z7691 u28 28),(R u71 Z332 71)⟩,⟨(R u117 Z1056 117),(R (R Z5027 u60 60) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1758,(R u58 Z6281 58),Z1758,Z1758⟩,⟨Z2463,(R Z7136 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u76 Z522 76),Z3800,Z7771,(R u76 Z522 76)⟩,⟨Z1212,(R Z5392 u26 26),Z1212,Z1212⟩,⟨(R Z1869 u116 116),Z6772,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u117 Z2748 117),Z7277,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z684,(R (R Z4308 u26 26) u60 60),Z684,Z684⟩,⟨(R u84 Z1431 84),Z5529,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u71 Z2022 71),Z6871,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2928,Z7405,Z2928,Z2928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3118 u116 116) u122 122),Z7455,(R u1 Z16 1)⟩,⟨(R u7 Z719 7),Z4374,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R (R Z5615 u42 42) u60 60),Z1485,Z1485⟩,⟨Z2061,Z6919,Z2061,Z2061⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3378,Z7608,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z905 84),Z4648,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1642,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1642,Z1642⟩,⟨Z2334,(R Z7025 u116 116),Z2334,Z2334⟩⟩,⟨⟨(R u71 Z368 71),Z3608,Z7719,(R u71 Z368 71)⟩,⟨Z1113,(R (R Z5283 u60 60) u107 107),Z1113,Z1113⟩,⟨Z1791,(R u58 Z6641 58),Z1791,Z1791⟩,⟨Z2502,(R Z7161 u116 116),Z2502,Z2502⟩⟩,⟨⟨(R u76 Z589 76),Z3955,Z7798,(R u76 Z589 76)⟩,⟨(R u121 Z1277 121),Z5423,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6816 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7323,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3234 u59 59) u61 61) u64 64),Z7478,(R u65 Z32 65)⟩,⟨Z758,(R Z4462 u60 60),Z758,Z758⟩,⟨(R u126 Z1545 126),(R Z5671 u42 42),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2081,Z6939,Z2081,Z2081⟩⟩,⟨⟨Z292,Z3427,(R Z7633 u28 28),Z292⟩,⟨(R u84 Z950 84),(R Z4703 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1689 65),Z5851,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z7062,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u65 Z431 65),Z3649,(R Z7742 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R (R Z5350 u26 26) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1825,Z6727,Z1825,Z1825⟩,⟨(R (R Z2607 u116 116) u122 122),Z7209,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z625,Z4199,Z7820,Z625⟩,⟨Z1341,(R Z5448 u50 50),Z1341,Z1341⟩,⟨Z1968,(R Z6842 u28 28),Z1968,Z1968⟩,⟨Z2858,(R Z7356 u28 28),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3291 126),Z7540,(R u65 Z64 65)⟩,⟨Z799,Z4534,Z799,Z799⟩,⟨Z1583,Z5706,Z1583,Z1583⟩,⟨(R Z2187 u122 122),Z6978,(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3473,Z7668,(R u71 Z319 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4989 u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1741,(R u58 Z6065 58),Z1741,Z1741⟩,⟨Z2437,Z7112,Z2437,Z2437⟩⟩,⟨⟨(R u76 Z482 76),Z3735,(R Z7758 u28 28),(R u76 Z482 76)⟩,⟨Z1182,(R (R Z5377 u26 26) u42 42),Z1182,Z1182⟩,⟨Z1848,(R Z6754 u28 28),Z1848,Z1848⟩,⟨Z2658,Z7259,Z2658,Z2658⟩⟩,⟨⟨Z652,(R Z4266 u26 26),Z7839,Z652⟩,⟨Z1392,Z5500,Z1392,Z1392⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7381 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3322,Z7572,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),(R Z4596 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1603,(R Z5769 u42 42),Z1603,Z1603⟩,⟨Z2285,(R Z7000 u28 28),Z2285,Z2285⟩⟩,⟨⟨(R u7 Z336 7),Z3528,(R (R Z7695 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u117 Z1067 117),Z5041,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1762,(R u58 Z6377 58),Z1762,Z1762⟩,⟨(R (R Z2480 u46 46) u64 64),Z7142,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z3825,Z7777,(R u76 Z573 76)⟩,⟨(R u84 Z1219 84),(R (R Z5397 u26 26) u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1894 u53 53),(R Z6777 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),Z7282,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z692,Z4319,Z692,Z692⟩,⟨(R u84 Z1435 84),(R (R Z5549 u42 42) u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2032,Z6875,Z2032,Z2032⟩,⟨(R u121 Z2956 121),Z7428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3123 u116 116) u122 122),(R Z7459 u116 116),(R u65 Z20 65)⟩,⟨(R u7 Z725 7),(R Z4416 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),Z5633,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2068,Z6923,Z2068,Z2068⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3385,Z7615,(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,Z4663,Z910,Z910⟩,⟨Z1650,Z5818,Z1650,Z1650⟩,⟨(R Z2344 u125 125),(R Z7032 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z387,Z3613,Z7723,Z387⟩,⟨Z1119,(R Z5320 u26 26),Z1119,Z1119⟩,⟨(R Z1813 u107 107),(R u58 Z6673 58),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2506,(R Z7168 u116 116),Z2506,Z2506⟩⟩,⟨⟨(R u76 Z593 76),Z4074,Z7802,(R u76 Z593 76)⟩,⟨Z1319,(R Z5429 u60 60),Z1319,Z1319⟩,⟨(R (R Z1950 u46 46) u54 54),Z6823,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,(R Z7333 u28 28),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3244,(R Z7486 u116 116),(R u1 Z36 1)⟩,⟨Z782,Z4471,Z782,Z782⟩,⟨Z1554,Z5680,Z1554,Z1554⟩,⟨(R u121 Z2119 121),(R Z6949 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨Z296,Z3445,(R Z7646 u28 28),Z296⟩,⟨(R u84 Z997 84),Z4727,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1698 65),(R Z5861 u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,(R Z7072 u28 28),Z2402,Z2402⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3666,(R (R Z7746 u28 28) u116 116),(R (R Z462 u12 12) u42 42)⟩,⟨(R u7 Z1148 7),(R Z5356 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1829,Z6733,Z1829,Z1829⟩,⟨(R (R Z2612 u116 116) u122 122),Z7231,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z631,(R Z4218 u107 107),(R Z7825 u116 116),Z631⟩,⟨Z1373,(R Z5468 u42 42),Z1373,Z1373⟩,⟨Z1973,(R (R Z6846 u28 28) u116 116),Z1973,Z1973⟩,⟨(R u117 Z2863 117),(R Z7361 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3301 126),Z7549,(R u65 Z68 65)⟩,⟨(R u76 Z803 76),(R (R Z4554 u42 42) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1588,(R Z5736 u60 60),Z1588,Z1588⟩,⟨Z2198,(R Z6982 u28 28),Z2198,Z2198⟩⟩,⟨⟨(R u71 Z324 71),Z3498,Z7674,(R u71 Z324 71)⟩,⟨Z1023,Z4999,Z1023,Z1023⟩,⟨Z1749,(R u58 Z6089 58),Z1749,Z1749⟩,⟨(R Z2449 u107 107),Z7122,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z486,Z3756,(R Z7762 u28 28),Z486⟩,⟨Z1198,(R (R Z5382 u26 26) u107 107),Z1198,Z1198⟩,⟨Z1855,Z6760,Z1855,Z1855⟩,⟨(R Z2662 u116 116),Z7265,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z663,(R (R Z4279 u26 26) u107 107),(R Z7846 u116 116),Z663⟩,⟨(R u76 Z1423 76),Z5510,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2912,(R Z7386 u116 116),Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3326,(R Z7591 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4611 u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1614,(R (R Z5778 u42 42) u50 50),Z1614,Z1614⟩,⟨(R Z2289 u107 107),(R Z7007 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩⟩,⟨⟨(R u7 Z340 7),Z3545,Z7701,(R u7 Z340 7)⟩,⟨Z1079,(R Z5056 u60 60),Z1079,Z1079⟩,⟨Z1766,(R u58 Z6509 58),Z1766,Z1766⟩,⟨Z2486,Z7147,Z2486,Z2486⟩⟩,⟨⟨(R u76 Z577 76),Z3854,Z7781,(R u76 Z577 76)⟩,⟨Z1224,(R Z5402 u26 26),Z1224,Z1224⟩,⟨Z1902,Z6787,Z1902,Z1902⟩,⟨(R (R u117 Z2766 117) u125 125),Z7289,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z699,(R Z4336 u107 107),Z699,Z699⟩,⟨(R u76 Z1439 76),(R (R Z5575 u50 50) u60 60),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2038,Z6880,Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z7439,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3055 121),(R Z7447 u28 28),(R u1 Z6 1)⟩,⟨Z704,Z4344,Z704,Z704⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5589 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2048,Z6894,Z2048,Z2048⟩⟩,⟨⟨(R u84 Z183 84),Z3355,(R Z7596 u28 28),(R u84 Z183 84)⟩,⟨(R u84 Z894 84),Z4622,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1634,(R Z5793 u107 107),Z1634,Z1634⟩,⟨(R (R Z2319 u46 46) u61 61),Z7018,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3577,Z7708,(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5233 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1773,(R u58 (R Z6557 u28 28) 58),Z1773,Z1773⟩,⟨Z2491,Z7154,Z2491,Z2491⟩⟩,⟨⟨(R u76 Z582 76),Z3880,Z7788,(R u76 Z582 76)⟩,⟨Z1232,(R (R Z5410 u26 26) u60 60),Z1232,Z1232⟩,⟨(R u117 Z1914 117),(R Z6804 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7300,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3208 126),Z7470,(R u65 Z25 65)⟩,⟨(R u71 Z742 71),(R Z4435 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z5644,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2074,Z6928,Z2074,Z2074⟩⟩,⟨⟨Z269,Z3413,Z7620,Z269⟩,⟨(R Z940 u20 20),(R Z4675 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1656,Z5836,Z1656,Z1656⟩,⟨(R u126 Z2380 126),Z7046,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3633,(R Z7734 u28 28),(R u65 Z418 65)⟩,⟨Z1126,(R Z5333 u26 26),Z1126,Z1126⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7179,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4102,(R Z7810 u116 116),(R u76 Z598 76)⟩,⟨Z1328,Z5435,Z1328,Z1328⟩,⟨Z1955,Z6832,Z1955,Z1955⟩,⟨Z2850,Z7340,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3256,Z7506,(R u1 Z41 1)⟩,⟨(R u76 Z790 76),Z4486,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1574,(R Z5691 u60 60),Z1574,Z1574⟩,⟨Z2166,Z6965,Z2166,Z2166⟩⟩,⟨⟨(R u7 Z305 7),Z3455,Z7654,(R u7 Z305 7)⟩,⟨(R u84 Z1004 84),Z4953,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1706,(R u58 Z6005 58),Z1706,Z1706⟩,⟨Z2409,Z7077,Z2409,Z2409⟩⟩,⟨⟨Z473,Z3677,(R Z7751 u28 28),Z473⟩,⟨(R u71 Z1165 71),(R Z5362 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,⟨Z2632,(R Z7251 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z641,Z4227,Z7831,Z641⟩,⟨Z1384,Z5487,Z1384,Z1384⟩,⟨(R u7 Z1981 7),Z6851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z7370,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3306 126),(R Z7555 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z4582 u42 42) u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z5751,Z1594,Z1594⟩,⟨Z2247,(R Z6992 u28 28),Z2247,Z2247⟩⟩,⟨⟨(R u71 Z329 71),Z3506,(R Z7683 u116 116),(R u71 Z329 71)⟩,⟨Z1051,(R (R Z5019 u42 42) u60 60),Z1051,Z1051⟩,⟨Z1755,(R u58 Z6265 58),Z1755,Z1755⟩,⟨Z2454,(R Z7132 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R Z518 u12 12),Z3763,(R (R Z7768 u28 28) u116 116),(R Z518 u12 12)⟩,⟨(R Z1207 u20 20),(R (R Z5389 u26 26) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1866,Z6768,Z1866,Z1866⟩,⟨(R (R Z2689 u20 20) u50 50),Z7274,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z681,(R Z4303 u26 26),Z681,Z681⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5516,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u71 Z2018 71),Z6868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2925 u116 116),Z7392,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3103,(R (R Z7451 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),Z4367,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1478,(R Z5606 u60 60),Z1478,Z1478⟩,⟨Z2057,Z6910,Z2057,Z2057⟩⟩,⟨⟨Z194,Z3373,(R Z7603 u116 116),Z194⟩,⟨(R u84 Z902 84),Z4631,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1639,(R (R Z5800 u60 60) u107 107),Z1639,Z1639⟩,⟨Z2325,Z7022,Z2325,Z2325⟩⟩,⟨⟨(R u71 Z365 71),Z3594,Z7715,(R u71 Z365 71)⟩,⟨Z1107,Z5265,Z1107,Z1107⟩,⟨Z1782,(R (R u58 Z6593 58) u116 116),Z1782,Z1782⟩,⟨Z2499,Z7158,Z2499,Z2499⟩⟩,⟨⟨(R u76 Z586 76),Z3886,(R Z7794 u116 116),(R u76 Z586 76)⟩,⟨(R u121 Z1271 121),Z5420,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1928,Z6812,Z1928,Z1928⟩,⟨(R u126 Z2809 126),Z7313,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3231,Z7475,(R u65 Z29 65)⟩,⟨(R u71 Z749 71),Z4450,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),(R Z5661 u60 60),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2078,(R Z6936 u28 28),Z2078,Z2078⟩⟩,⟨⟨Z288,Z3422,(R Z7628 u116 116),Z288⟩,⟨(R u84 Z945 84),Z4698,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1663 1),Z5844,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z7059,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u65 Z427 65),Z3644,(R Z7738 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),(R (R Z5343 u26 26) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7192 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z620,Z4120,(R Z7815 u116 116),Z620⟩,⟨(R Z1338 u122 122),(R Z5441 u60 60),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1963,(R Z6839 u28 28),Z1963,Z1963⟩,⟨(R u117 Z2855 117),(R Z7353 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3260 u125 125),(R Z7528 u28 28),(R u1 Z45 1)⟩,⟨(R u76 Z796 76),(R Z4506 u60 60),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1580,(R Z5697 u50 50),Z1580,Z1580⟩,⟨(R Z2183 u122 122),Z6973,(R Z2183 u122 122),(R Z2183 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3470,Z7661,(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z4966,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1738 u42 42) u50 50),(R u58 Z6041 58),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2430,Z7100,Z2430,Z2430⟩⟩,⟨⟨(R u76 Z479 76),Z3696,(R Z7755 u28 28),(R u76 Z479 76)⟩,⟨(R u71 Z1172 71),(R (R Z5374 u26 26) u42 42),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1838,(R Z6746 u116 116),Z1838,Z1838⟩,⟨Z2655,(R (R Z7255 u28 28) u116 116),Z2655,Z2655⟩⟩,⟨⟨Z649,(R Z4255 u26 26),(R Z7835 u116 116),Z649⟩,⟨Z1389,(R Z5496 u50 50),Z1389,Z1389⟩,⟨(R u7 Z1990 7),Z6855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7377,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,Z7561,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R Z4592 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1600,(R Z5761 u42 42),Z1600,Z1600⟩,⟨Z2282,(R Z6996 u28 28),Z2282,Z2282⟩⟩,⟨⟨(R u71 Z333 71),Z3522,(R Z7692 u28 28),(R u71 Z333 71)⟩,⟨(R u117 Z1058 117),(R Z5028 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1759,(R u58 Z6305 58),Z1759,Z1759⟩,⟨Z2472,Z7137,Z2472,Z2472⟩⟩,⟨⟨(R u76 Z525 76),Z3821,Z7772,(R u76 Z525 76)⟩,⟨(R u84 Z1213 84),(R Z5394 u26 26),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1870 u116 116),Z6773,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u117 Z2749 117),Z7278,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z686,(R Z4310 u26 26),Z686,Z686⟩,⟨(R u76 Z1432 76),Z5531,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u71 Z2023 71),(R Z6872 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2929 u116 116),Z7417,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3119 u116 116) u122 122),Z7456,(R u1 Z17 1)⟩,⟨(R u7 Z720 7),(R Z4387 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5616 u42 42),Z1487,Z1487⟩,⟨Z2062,Z6920,Z2062,Z2062⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3380,Z7612,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z906 84),(R Z4651 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1643,(R Z5810 u107 107),Z1643,Z1643⟩,⟨Z2336,Z7026,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z369 71),Z3609,Z7720,(R u71 Z369 71)⟩,⟨Z1114,(R (R Z5301 u50 50) u60 60),Z1114,Z1114⟩,⟨Z1792,(R (R u58 Z6645 58) u116 116),Z1792,Z1792⟩,⟨Z2503,Z7162,Z2503,Z2503⟩⟩,⟨⟨(R u76 Z590 76),Z3963,Z7799,(R u76 Z590 76)⟩,⟨(R u121 Z1279 121),Z5424,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1946 u46 46),Z6818,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2816 126),Z7325,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u61 61) u64 64),(R Z7481 u116 116),(R u65 Z33 65)⟩,⟨Z774,Z4466,Z774,Z774⟩,⟨(R u126 Z1546 126),(R Z5672 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2082,Z6940,Z2082,Z2082⟩⟩,⟨⟨Z293,Z3428,Z7636,Z293⟩,⟨(R u84 Z952 84),Z4706,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1692 65),(R Z5852 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z7063,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z436,Z3661,(R Z7743 u28 28),Z436⟩,⟨(R u7 Z1143 7),(R Z5352 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1826,(R Z6729 u116 116),Z1826,Z1826⟩,⟨(R (R Z2608 u116 116) u122 122),Z7220,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z626,Z4203,(R Z7821 u116 116),Z626⟩,⟨Z1358,Z5451,Z1358,Z1358⟩,⟨Z1969,(R Z6843 u28 28),Z1969,Z1969⟩,⟨Z2859,(R Z7357 u28 28),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3292 126),Z7546,(R u65 Z65 65)⟩,⟨Z800,Z4535,Z800,Z800⟩,⟨Z1584,(R (R Z5711 u42 42) u50 50),Z1584,Z1584⟩,⟨(R Z2188 u122 122),Z6979,(R Z2188 u122 122),(R Z2188 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3489,(R Z7671 u116 116),(R u71 Z320 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4990,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1743,(R u58 Z6073 58),Z1743,Z1743⟩,⟨Z2441,(R Z7118 u28 28),Z2441,Z2441⟩⟩,⟨⟨Z483,Z3738,(R Z7759 u28 28),Z483⟩,⟨Z1191,(R (R Z5379 u26 26) u42 42),Z1191,Z1191⟩,⟨Z1849,Z6757,Z1849,Z1849⟩,⟨Z2659,Z7261,Z2659,Z2659⟩⟩,⟨⟨Z653,(R Z4271 u26 26),Z7843,Z653⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R u7 Z1996 7),Z6859,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7383,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3323,Z7582,Z141⟩,⟨(R u65 Z856 65),(R Z4602 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1604,(R (R Z5772 u42 42) u60 60),Z1604,Z1604⟩,⟨(R u76 Z2286 76),Z7002,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨(R u7 Z337 7),Z3531,(R Z7696 u28 28),(R u7 Z337 7)⟩,⟨Z1070,(R Z5042 u50 50),Z1070,Z1070⟩,⟨Z1763,(R u58 (R Z6409 u28 28) 58),Z1763,Z1763⟩,⟨Z2481,(R Z7143 u116 116),Z2481,Z2481⟩⟩,⟨⟨(R u76 Z574 76),Z3826,Z7778,(R u76 Z574 76)⟩,⟨(R u84 Z1220 84),(R Z5398 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1897 u53 53),Z6782,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2758 117),Z7283,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z693,Z4322,Z693,Z693⟩,⟨(R u76 Z1436 76),(R Z5550 u42 42),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2033,(R Z6876 u116 116),Z2033,Z2033⟩,⟨(R u121 Z2957 121),(R Z7434 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3201 126),Z7462,(R u65 Z21 65)⟩,⟨(R u71 Z733 71),Z4419,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),Z5637,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2070,Z6924,Z2070,Z2070⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3386,(R Z7616 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,(R Z4666 u60 60),Z915,Z915⟩,⟨Z1652,Z5820,Z1652,Z1652⟩,⟨(R Z2345 u125 125),Z7033,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z3615,Z7727,(R u1 Z389 1)⟩,⟨Z1121,(R (R Z5321 u26 26) u50 50),Z1121,Z1121⟩,⟨Z1814,(R (R u58 Z6681 58) u116 116),Z1814,Z1814⟩,⟨(R u121 Z2535 121),(R Z7170 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4082 u42 42),Z7803,(R u76 Z594 76)⟩,⟨Z1320,Z5431,Z1320,Z1320⟩,⟨Z1951,Z6825,Z1951,Z1951⟩,⟨Z2831,Z7334,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3245,(R Z7488 u116 116),(R u1 Z37 1)⟩,⟨(R Z783 u12 12),(R Z4474 u42 42),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1557,Z5684,Z1557,Z1557⟩,⟨(R u121 Z2126 121),Z6953,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨Z297,Z3446,(R Z7647 u28 28),Z297⟩,⟨(R u84 Z998 84),(R Z4921 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1700 65),(R (R Z5862 u50 50) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2403,Z7073,Z2403,Z2403⟩⟩,⟨⟨(R u76 Z467 76),Z3670,(R Z7747 u28 28),(R u76 Z467 76)⟩,⟨(R u7 Z1149 7),(R (R Z5357 u26 26) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1830,Z6735,Z1830,Z1830⟩,⟨Z2613,Z7232,Z2613,Z2613⟩⟩,⟨⟨Z632,(R Z4219 u107 107),Z7827,Z632⟩,⟨Z1374,(R (R Z5471 u42 42) u60 60),Z1374,Z1374⟩,⟨Z1974,(R Z6847 u28 28),Z1974,Z1974⟩,⟨(R u117 Z2864 117),Z7363,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3302 126),(R Z7550 u116 116),(R u65 Z69 65)⟩,⟨Z804,(R (R Z4556 u42 42) u107 107),Z804,Z804⟩,⟨Z1589,Z5737,Z1589,Z1589⟩,⟨Z2207,Z6983,Z2207,Z2207⟩⟩,⟨⟨(R u71 Z325 71),Z3500,Z7675,(R u71 Z325 71)⟩,⟨Z1044,(R Z5000 u60 60),Z1044,Z1044⟩,⟨Z1750,(R u58 Z6209 58),Z1750,Z1750⟩,⟨(R Z2450 u107 107),(R Z7126 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z491,Z3758,(R Z7763 u28 28),Z491⟩,⟨(R Z1203 u20 20),(R (R Z5383 u26 26) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1857,Z6761,Z1857,Z1857⟩,⟨(R Z2663 u116 116),Z7266,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4288 u26 26),(R Z7849 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1424,(R Z5511 u42 42),Z1424,Z1424⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2913,Z7387,Z2913,Z2913⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3328,(R Z7592 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4614 u60 60) u107 107),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5781 u42 42) u60 60),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2295,Z7009,Z2295,Z2295⟩⟩,⟨⟨(R u7 Z341 7),Z3546,Z7702,(R u7 Z341 7)⟩,⟨Z1082,(R Z5196 u26 26),Z1082,Z1082⟩,⟨Z1767,(R u58 Z6513 58),Z1767,Z1767⟩,⟨Z2487,Z7148,Z2487,Z2487⟩⟩,⟨⟨(R u76 Z578 76),Z3861,Z7782,(R u76 Z578 76)⟩,⟨(R u84 Z1225 84),(R (R Z5403 u26 26) u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u117 Z1903 117),Z6789,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7295,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z700,Z4339,Z700,Z700⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5576 u50 50),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2041,(R Z6881 u116 116),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7442 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3057 121),(R Z7448 u28 28),(R u1 Z7 1)⟩,⟨Z705,Z4350,Z705,Z705⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z5590,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2053,Z6895,Z2053,Z2053⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3357,Z7598,(R u84 (R u76 Z184 76) 84)⟩,⟨Z897,Z4623,Z897,Z897⟩,⟨Z1635,(R (R Z5794 u60 60) u107 107),Z1635,Z1635⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z7019,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z3589,Z7712,(R u71 Z362 71)⟩,⟨Z1103,(R Z5245 u60 60),Z1103,Z1103⟩,⟨Z1776,(R u58 Z6577 58),Z1776,Z1776⟩,⟨Z2495,Z7155,Z2495,Z2495⟩⟩,⟨⟨(R u76 Z583 76),Z3881,(R Z7789 u116 116),(R u76 Z583 76)⟩,⟨(R u121 Z1265 121),(R (R Z5415 u26 26) u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1919,Z6807,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7301,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3209 126),Z7471,(R u65 Z26 65)⟩,⟨(R u71 Z745 71),Z4439,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z5646,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2075,Z6929,Z2075,Z2075⟩⟩,⟨⟨Z270,Z3415,Z7624,Z270⟩,⟨(R Z942 u20 20),(R (R Z4686 u50 50) u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1657,(R Z5837 u60 60),Z1657,Z1657⟩,⟨(R u126 Z2382 126),Z7047,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u65 Z421 65),Z3635,(R Z7735 u28 28),(R u65 Z421 65)⟩,⟨Z1127,(R (R Z5338 u26 26) u60 60),Z1127,Z1127⟩,⟨Z1819,Z6716,Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z7181,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z599,Z4103,Z7812,Z599⟩,⟨Z1331,Z5436,Z1331,Z1331⟩,⟨Z1957,Z6833,Z1957,Z1957⟩,⟨(R u117 Z2852 117),(R Z7343 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3257,(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨(R u76 Z791 76),(R Z4490 u50 50),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1577,Z5692,Z1577,Z1577⟩,⟨Z2173,(R Z6969 u116 116),Z2173,Z2173⟩⟩,⟨⟨(R u7 Z306 7),Z3456,Z7656,(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),(R Z4960 u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1712,(R u58 Z6009 58),Z1712,Z1712⟩,⟨Z2412,Z7078,Z2412,Z2412⟩⟩,⟨⟨Z476,Z3679,(R (R Z7752 u28 28) u116 116),Z476⟩,⟨(R u71 Z1167 71),(R Z5370 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1835,Z6743,Z1835,Z1835⟩,⟨(R Z2638 u59 59),(R Z7252 u28 28),(R Z2638 u59 59),(R Z2638 u59 59)⟩⟩,⟨⟨Z644,Z4234,(R Z7832 u116 116),Z644⟩,⟨Z1385,Z5489,Z1385,Z1385⟩,⟨(R u7 Z1984 7),Z6852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,Z7372,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3315,Z7556,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z4583 u42 42) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,(R (R Z5753 u42 42) u107 107),Z1595,Z1595⟩,⟨Z2279,(R Z6993 u28 28),Z2279,Z2279⟩⟩,⟨⟨(R u71 Z330 71),Z3517,(R Z7689 u28 28),(R u71 Z330 71)⟩,⟨(R u117 Z1053 117),(R Z5021 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1756,(R u58 Z6269 58),Z1756,Z1756⟩,⟨Z2459,(R Z7133 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z519,Z3787,Z7769,Z519⟩,⟨(R u84 Z1209 84),(R Z5390 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1867 u116 116),(R Z6769 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),Z7275,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z682,(R (R Z4306 u26 26) u60 60),Z682,Z682⟩,⟨(R u84 Z1429 84),(R Z5519 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2926 u116 116),(R Z7393 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3107,(R Z7452 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z4368,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z5607,Z1481,Z1481⟩,⟨Z2058,Z6911,Z2058,Z2058⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3375,Z7604,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z903 84),Z4639,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1640,(R Z5801 u107 107),Z1640,Z1640⟩,⟨Z2330,Z7023,Z2330,Z2330⟩⟩,⟨⟨(R u71 Z366 71),Z3595,(R Z7716 u116 116),(R u71 Z366 71)⟩,⟨Z1110,(R Z5266 u60 60),Z1110,Z1110⟩,⟨Z1787,(R u58 Z6601 58),Z1787,Z1787⟩,⟨Z2500,Z7159,Z2500,Z2500⟩⟩,⟨⟨(R u76 Z587 76),(R Z3939 u107 107),(R Z7796 u116 116),(R u76 Z587 76)⟩,⟨(R u121 Z1274 121),(R Z5421 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1931,Z6813,Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z7314,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3232 u59 59) u61 61) u64 64),Z7476,(R u65 Z30 65)⟩,⟨(R u71 Z751 71),Z4451,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),(R (R Z5666 u42 42) u50 50),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2079,Z6937,Z2079,Z2079⟩⟩,⟨⟨Z289,Z3424,(R Z7630 u116 116),Z289⟩,⟨(R u84 Z947 84),Z4699,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1666 1),Z5846,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z7060,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u65 Z428 65),Z3645,(R (R Z7739 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R Z5345 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1823,Z6724,Z1823,Z1823⟩,⟨Z2596,Z7196,Z2596,Z2596⟩⟩,⟨⟨Z621,(R Z4191 u26 26),Z7818,Z621⟩,⟨(R Z1339 u122 122),(R Z5444 u42 42),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1965,(R Z6840 u28 28),Z1965,Z1965⟩,⟨Z2856,(R Z7354 u28 28),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3261 u125 125),(R (R Z7529 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u76 Z797 76),Z4510,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1581,Z5701,Z1581,Z1581⟩,⟨(R Z2185 u122 122),Z6975,(R Z2185 u122 122),(R Z2185 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3471,Z7663,(R u7 Z317 7)⟩,⟨(R u84 Z1017 84),Z4978,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1739,(R u58 Z6053 58),Z1739,Z1739⟩,⟨Z2431,Z7101,Z2431,Z2431⟩⟩,⟨⟨(R u76 Z480 76),Z3719,(R Z7756 u28 28),(R u76 Z480 76)⟩,⟨(R u71 Z1174 71),(R (R Z5375 u26 26) u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1845,Z6747,Z1845,Z1845⟩,⟨Z2656,(R Z7256 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z650,(R Z4259 u26 26),Z7837,Z650⟩,⟨Z1390,(R (R Z5497 u50 50) u60 60),Z1390,Z1390⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7378,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R Z7562 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R Z4594 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1601,(R (R Z5766 u42 42) u60 60),Z1601,Z1601⟩,⟨(R u76 Z2283 76),(R Z6998 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨Z334,Z3524,(R Z7693 u28 28),Z334⟩,⟨(R u117 Z1062 117),Z5029,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1760,(R u58 Z6321 58),Z1760,Z1760⟩,⟨(R (R Z2475 u46 46) u64 64),Z7138,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z531,Z3823,(R Z7774 u116 116),Z531⟩,⟨(R u84 Z1215 84),(R (R Z5395 u26 26) u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1871,Z6774,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z7280,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z687,(R Z4311 u26 26),Z687,Z687⟩,⟨Z1433,Z5541,Z1433,Z1433⟩,⟨Z2024,Z6873,Z2024,Z2024⟩,⟨(R Z2930 u116 116),(R Z7424 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3120 u122 122),Z7457,(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z4403,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,(R Z5624 u107 107),Z1490,Z1490⟩,⟨Z2064,Z6921,Z2064,Z2064⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3382,Z7613,(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,Z4654,Z908,Z908⟩,⟨Z1646,(R Z5815 u107 107),Z1646,Z1646⟩,⟨Z2339,Z7027,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z370 71),Z3610,(R Z7721 u116 116),(R u71 Z370 71)⟩,⟨Z1116,(R Z5315 u26 26),Z1116,Z1116⟩,⟨Z1794,(R u58 Z6653 58),Z1794,Z1794⟩,⟨Z2504,Z7163,Z2504,Z2504⟩⟩,⟨⟨(R u76 Z591 76),(R Z4059 u26 26),Z7800,(R u76 Z591 76)⟩,⟨(R u121 Z1280 121),(R Z5425 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6820,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7326,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3242,Z7482,(R u65 Z34 65)⟩,⟨(R Z779 u12 12),Z4467,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1547,(R Z5673 u107 107),Z1547,Z1547⟩,⟨(R u121 Z2115 121),Z6941,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨Z294,Z3441,Z7637,Z294⟩,⟨Z961,Z4707,Z961,Z961⟩,⟨(R u65 Z1694 65),(R (R Z5855 u50 50) u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z7064,Z2396,Z2396⟩⟩,⟨⟨Z440,Z3663,(R Z7744 u28 28),Z440⟩,⟨(R u7 Z1145 7),(R (R Z5353 u26 26) u42 42),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1827,Z6731,Z1827,Z1827⟩,⟨(R (R Z2610 u116 116) u122 122),Z7221,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z628,Z4206,Z7823,Z628⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5453,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z1971,(R Z6844 u28 28),Z1971,Z1971⟩,⟨Z2860,(R Z7359 u28 28),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z3293 126),Z7547,(R u65 Z66 65)⟩,⟨(R u76 Z801 76),Z4542,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1585,(R (R Z5715 u42 42) u60 60),Z1585,Z1585⟩,⟨Z2194,(R Z6980 u116 116),Z2194,Z2194⟩⟩,⟨⟨(R u71 Z321 71),Z3491,Z7672,(R u71 Z321 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4992 u42 42),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1744,(R u58 Z6077 58),Z1744,Z1744⟩,⟨Z2443,Z7120,Z2443,Z2443⟩⟩,⟨⟨Z484,Z3739,(R Z7760 u28 28),Z484⟩,⟨Z1196,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1196,Z1196⟩,⟨Z1851,Z6758,Z1851,Z1851⟩,⟨(R Z2660 u116 116),Z7262,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z654,(R (R Z4275 u26 26) u42 42),(R Z7844 u116 116),Z654⟩,⟨Z1421,(R Z5508 u60 60),Z1421,Z1421⟩,⟨(R u7 Z1997 7),Z6860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7384,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3324,(R Z7588 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z859,(R Z4603 u107 107),Z859,Z859⟩,⟨Z1605,(R (R Z5776 u42 42) u50 50),Z1605,Z1605⟩,⟨(R u76 Z2287 76),Z7003,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u7 Z338 7),Z3533,Z7698,(R u7 Z338 7)⟩,⟨Z1076,(R Z5044 u50 50),Z1076,Z1076⟩,⟨Z1764,(R u58 Z6425 58),Z1764,Z1764⟩,⟨Z2482,Z7145,Z2482,Z2482⟩⟩,⟨⟨(R u76 Z575 76),Z3828,Z7779,(R u76 Z575 76)⟩,⟨(R u84 Z1221 84),(R Z5400 u26 26),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1899,(R Z6783 u28 28),Z1899,Z1899⟩,⟨(R u117 Z2761 117),(R Z7285 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z695,(R Z4330 u42 42),Z695,Z695⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5558 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2035,Z6878,Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7437,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3202 126),Z7464,(R u65 Z22 65)⟩,⟨(R u71 Z736 71),Z4422,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),(R Z5640 u50 50),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2071,Z6925,Z2071,Z2071⟩⟩,⟨⟨Z247,Z3388,Z7617,Z247⟩,⟨Z917,Z4670,Z917,Z917⟩,⟨Z1653,(R Z5821 u60 60),Z1653,Z1653⟩,⟨(R Z2346 u125 125),(R Z7036 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z3617,(R Z7728 u116 116),(R u1 Z392 1)⟩,⟨Z1123,(R (R Z5325 u26 26) u60 60),Z1123,Z1123⟩,⟨(R Z1815 u107 107),(R (R u58 Z6701 58) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7172 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4086 u107 107),(R Z7806 u116 116),(R u76 Z595 76)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z1952,(R Z6827 u116 116),Z1952,Z1952⟩,⟨Z2833,Z7336,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3246,Z7494,(R u1 Z38 1)⟩,⟨(R u76 Z785 76),(R Z4476 u42 42),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1560,Z5686,Z1560,Z1560⟩,⟨(R u121 Z2128 121),Z6959,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨Z298,Z3447,(R Z7649 u28 28),Z298⟩,⟨(R u84 Z999 84),(R (R Z4942 u26 26) u42 42),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1701 65),Z5867,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2404,Z7074,Z2404,Z2404⟩⟩,⟨⟨(R u76 Z469 76),Z3671,(R Z7748 u28 28),(R u76 Z469 76)⟩,⟨(R u71 Z1158 71),(R Z5358 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1831,(R Z6738 u28 28),Z1831,Z1831⟩,⟨Z2619,Z7241,Z2619,Z2619⟩⟩,⟨⟨Z635,(R Z4220 u107 107),(R Z7828 u116 116),Z635⟩,⟨Z1375,(R Z5472 u42 42),Z1375,Z1375⟩,⟨Z1975,Z6848,Z1975,Z1975⟩,⟨(R u117 Z2865 117),Z7364,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3303 126),Z7552,(R u65 Z70 65)⟩,⟨Z808,(R Z4558 u42 42),Z808,Z808⟩,⟨Z1590,(R Z5740 u50 50),Z1590,Z1590⟩,⟨(R (R Z2210 u41 41) u59 59),Z6985,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩⟩,⟨⟨(R u71 Z326 71),Z3501,(R Z7676 u116 116),(R u71 Z326 71)⟩,⟨(R Z1046 u53 53),Z5001,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1752,(R u58 Z6213 58),Z1752,Z1752⟩,⟨Z2451,(R Z7128 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z493,Z3759,(R (R Z7764 u28 28) u116 116),Z493⟩,⟨(R Z1204 u20 20),(R (R Z5385 u26 26) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z1859,(R Z6762 u116 116),Z1859,Z1859⟩,⟨(R Z2664 u116 116),Z7268,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4291 u26 26) u50 50),(R Z7851 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5512 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u71 Z2012 71),Z6865,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,Z7388,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3351,(R Z7593 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z4618 u107 107),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5786 u42 42) u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2310,Z7010,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z342 7),Z3547,(R Z7703 u116 116),(R u7 Z342 7)⟩,⟨Z1088,(R Z5197 u26 26),Z1088,Z1088⟩,⟨Z1768,(R u58 (R Z6533 u28 28) 58),Z1768,Z1768⟩,⟨Z2488,(R Z7150 u116 116),Z2488,Z2488⟩⟩,⟨⟨(R u76 Z579 76),Z3866,(R Z7785 u116 116),(R u76 Z579 76)⟩,⟨(R u84 Z1226 84),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u117 Z1905 117),(R Z6791 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7297 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z701,Z4340,Z701,Z701⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨Z2042,(R Z6883 u116 116),Z2042,Z2042⟩,⟨(R u121 Z3045 121),Z7443,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3059 121),(R Z7449 u28 28),(R u1 Z11 1)⟩,⟨(R u7 Z707 7),Z4351,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,(R Z5592 u50 50),Z1475,Z1475⟩,⟨Z2054,Z6897,Z2054,Z2054⟩⟩,⟨⟨(R u84 Z186 84),Z3359,Z7599,(R u84 Z186 84)⟩,⟨Z899,Z4624,Z899,Z899⟩,⟨Z1637,(R Z5797 u107 107),Z1637,Z1637⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7020 u116 116),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3591,Z7713,(R u71 Z363 71)⟩,⟨Z1104,Z5261,Z1104,Z1104⟩,⟨Z1777,(R u58 Z6581 58),Z1777,Z1777⟩,⟨Z2497,(R Z7156 u116 116),Z2497,Z2497⟩⟩,⟨⟨(R u76 Z584 76),Z3882,Z7791,(R u76 Z584 76)⟩,⟨(R u121 Z1268 121),(R (R Z5417 u26 26) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7302,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7472 u116 116),(R u65 Z27 65)⟩,⟨(R u71 Z746 71),Z4442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),(R Z5652 u60 60),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2076,(R Z6930 u116 116),Z2076,Z2076⟩⟩,⟨⟨Z284,Z3417,(R Z7625 u116 116),Z284⟩,⟨Z943,(R (R Z4688 u50 50) u60 60),Z943,Z943⟩,⟨Z1658,(R Z5840 u50 50),Z1658,Z1658⟩,⟨(R u126 Z2384 126),(R Z7051 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u65 Z422 65),Z3641,(R Z7736 u28 28),(R u65 Z422 65)⟩,⟨Z1128,(R Z5340 u26 26),Z1128,Z1128⟩,⟨Z1820,Z6720,Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z7182,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z609,(R Z4114 u60 60),(R Z7813 u116 116),Z609⟩,⟨(R Z1336 u122 122),(R Z5437 u50 50),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1961,Z6835,Z1961,Z1961⟩,⟨(R u117 Z2853 117),Z7347,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3258 u125 125),(R Z7525 u28 28),(R u1 Z43 1)⟩,⟨Z794,Z4494,Z794,Z794⟩,⟨Z1578,(R Z5695 u50 50),Z1578,Z1578⟩,⟨Z2177,Z6970,Z2177,Z2177⟩⟩,⟨⟨(R u7 Z309 7),Z3458,Z7657,(R u7 Z309 7)⟩,⟨(R u84 Z1008 84),(R Z4964 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1713,(R u58 Z6029 58),Z1713,Z1713⟩,⟨Z2413,(R Z7080 u116 116),Z2413,Z2413⟩⟩,⟨⟨(R u76 Z477 76),Z3684,(R Z7753 u28 28),(R u76 Z477 76)⟩,⟨(R u71 Z1169 71),(R (R Z5371 u26 26) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1836,Z6744,Z1836,Z1836⟩,⟨Z2651,(R Z7253 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z646,Z4235,Z7833,Z646⟩,⟨Z1386,Z5493,Z1386,Z1386⟩,⟨(R u7 Z1986 7),Z6853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7373,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,Z7557,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z4584 u42 42) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,(R (R Z5754 u42 42) u107 107),Z1597,Z1597⟩,⟨Z2280,(R Z6994 u28 28),Z2280,Z2280⟩⟩,⟨⟨(R u71 Z331 71),Z3519,(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨Z1054,(R Z5022 u107 107),Z1054,Z1054⟩,⟨Z1757,(R u58 Z6273 58),Z1757,Z1757⟩,⟨Z2461,(R (R Z7135 u28 28) u116 116),Z2461,Z2461⟩⟩,⟨⟨(R u76 Z520 76),Z3799,Z7770,(R u76 Z520 76)⟩,⟨Z1210,(R (R Z5391 u26 26) u50 50),Z1210,Z1210⟩,⟨(R Z1868 u116 116),Z6771,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2746 117),(R Z7276 u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z683,(R (R Z4307 u26 26) u60 60),Z683,Z683⟩,⟨(R u76 Z1430 76),(R Z5522 u42 42),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u71 Z2021 71),Z6870,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2927 u116 116),Z7396,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3116,Z7454,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4371,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5614 u42 42),Z1484,Z1484⟩,⟨Z2059,Z6913,Z2059,Z2059⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3376,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z4647,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1641,(R (R Z5804 u50 50) u107 107),Z1641,Z1641⟩,⟨Z2332,Z7024,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z367 71),Z3596,Z7718,(R u71 Z367 71)⟩,⟨Z1112,(R (R Z5275 u42 42) u60 60),Z1112,Z1112⟩,⟨Z1788,(R u58 Z6633 58),Z1788,Z1788⟩,⟨Z2501,Z7160,Z2501,Z2501⟩⟩,⟨⟨(R u76 Z588 76),Z3947,Z7797,(R u76 Z588 76)⟩,⟨(R u121 Z1276 121),(R Z5422 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1937,Z6814,Z1937,Z1937⟩,⟨(R u126 Z2813 126),Z7320,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7477 u116 116),(R u65 Z31 65)⟩,⟨Z754,Z4459,Z754,Z754⟩,⟨(R u126 Z1544 126),(R (R Z5670 u42 42) u60 60),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2080,Z6938,Z2080,Z2080⟩⟩,⟨⟨Z291,Z3425,Z7631,Z291⟩,⟨(R u84 Z948 84),(R Z4702 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1672 1),(R Z5850 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z7061,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u65 Z430 65),Z3647,(R Z7741 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R (R Z5346 u26 26) u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1824,Z6725,Z1824,Z1824⟩,⟨Z2605,Z7208,Z2605,Z2605⟩⟩,⟨⟨Z623,Z4194,Z7819,Z623⟩,⟨(R Z1340 u122 122),Z5447,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z1966,(R Z6841 u28 28),Z1966,Z1966⟩,⟨Z2857,(R Z7355 u28 28),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3263 u125 125),Z7533,(R u65 Z63 65)⟩,⟨Z798,Z4511,Z798,Z798⟩,⟨Z1582,(R Z5705 u60 60),Z1582,Z1582⟩,⟨(R Z2186 u122 122),Z6976,(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3472,Z7667,(R u71 Z318 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4979,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1740,(R u58 Z6057 58),Z1740,Z1740⟩,⟨Z2435,(R Z7105 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R u76 Z481 76),Z3733,(R (R Z7757 u28 28) u116 116),(R u76 Z481 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1846,Z6753,Z1846,Z1846⟩,⟨Z2657,Z7258,Z2657,Z2657⟩⟩,⟨⟨Z651,(R Z4263 u26 26),(R Z7838 u116 116),Z651⟩,⟨Z1391,(R Z5498 u50 50),Z1391,Z1391⟩,⟨(R u7 Z1993 7),Z6857,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2897,Z7380,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,Z7571,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R Z4595 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1602,(R (R Z5768 u42 42) u50 50),Z1602,Z1602⟩,⟨(R u76 Z2284 76),(R (R Z6999 u28 28) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u7 Z335 7),Z3527,(R Z7694 u28 28),(R u7 Z335 7)⟩,⟨(R u117 Z1064 117),(R Z5034 u60 60),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1761,(R u58 Z6325 58),Z1761,Z1761⟩,⟨(R (R Z2477 u46 46) u64 64),Z7139,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z3824,Z7776,(R Z545 u107 107)⟩,⟨Z1217,(R Z5396 u26 26),Z1217,Z1217⟩,⟨Z1893,Z6775,Z1893,Z1893⟩,⟨(R u117 Z2755 117),(R Z7281 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z689,Z4315,Z689,Z689⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5544 u42 42),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2030,Z6874,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7425,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3121 u116 116) u122 122),Z7458,(R u65 Z19 65)⟩,⟨(R u7 Z723 7),Z4411,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),(R Z5630 u60 60),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2067,(R Z6922 u28 28),Z2067,Z2067⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3384,Z7614,(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,Z4655,Z909,Z909⟩,⟨Z1649,(R (R Z5816 u60 60) u107 107),Z1649,Z1649⟩,⟨(R Z2342 u125 125),Z7031,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z386,Z3611,Z7722,Z386⟩,⟨Z1118,(R (R Z5317 u26 26) u42 42),Z1118,Z1118⟩,⟨Z1803,(R (R u58 Z6665 58) u116 116),Z1803,Z1803⟩,⟨Z2505,(R Z7165 u116 116),Z2505,Z2505⟩⟩,⟨⟨(R u76 Z592 76),Z4064,(R Z7801 u116 116),(R u76 Z592 76)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨(R (R Z1949 u46 46) u54 54),Z6822,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7332,Z2825,Z2825⟩⟩⟩,⟨⟨⟨Z35,Z3243,(R Z7484 u116 116),Z35⟩,⟨(R Z780 u12 12),Z4470,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R Z5679 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2117 121),Z6942,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨Z295,Z3443,(R Z7645 u28 28),Z295⟩,⟨Z969,(R Z4722 u60 60),Z969,Z969⟩,⟨(R u65 Z1695 65),(R (R Z5860 u50 50) u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z7066 u116 116),Z2401,Z2401⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3665,(R Z7745 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u7 Z1146 7),(R (R Z5354 u26 26) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1828,Z6732,Z1828,Z1828⟩,⟨(R Z2611 u122 122),(R Z7225 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z629,Z4211,Z7824,Z629⟩,⟨Z1372,Z5463,Z1372,Z1372⟩,⟨Z1972,(R Z6845 u28 28),Z1972,Z1972⟩,⟨(R u117 Z2862 117),(R (R Z7360 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z3294 126),Z7548,(R u65 Z67 65)⟩,⟨(R u76 Z802 76),(R Z4546 u60 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1586,(R (R Z5723 u60 60) u107 107),Z1586,Z1586⟩,⟨Z2196,Z6981,Z2196,Z2196⟩⟩,⟨⟨(R u71 Z322 71),Z3495,Z7673,(R u71 Z322 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4996 u50 50),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1746,(R u58 Z6081 58),Z1746,Z1746⟩,⟨(R Z2448 u107 107),Z7121,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z485,Z3741,(R (R Z7761 u28 28) u116 116),Z485⟩,⟨Z1197,(R (R Z5381 u26 26) u42 42),Z1197,Z1197⟩,⟨Z1853,Z6759,Z1853,Z1853⟩,⟨(R Z2661 u116 116),(R Z7263 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z657,(R (R Z4278 u26 26) u107 107),Z7845,Z657⟩,⟨(R u84 Z1422 84),Z5509,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z1998,(R Z6861 u116 116),Z1998,Z1998⟩,⟨Z2908,Z7385,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3325,(R Z7590 u28 28),(R Z163 u12 12)⟩,⟨Z864,(R Z4610 u107 107),Z864,Z864⟩,⟨Z1606,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1606,Z1606⟩,⟨(R u76 Z2288 76),Z7006,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨(R u7 Z339 7),Z3534,Z7699,(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5045 u50 50) u60 60),Z1077,Z1077⟩,⟨Z1765,(R u58 Z6469 58),Z1765,Z1765⟩,⟨Z2485,Z7146,Z2485,Z2485⟩⟩,⟨⟨(R u76 Z576 76),Z3830,(R Z7780 u116 116),(R u76 Z576 76)⟩,⟨Z1223,(R (R Z5401 u26 26) u60 60),Z1223,Z1223⟩,⟨(R u117 Z1900 117),Z6786,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R Z7288 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z696,(R Z4332 u42 42),Z696,Z696⟩,⟨(R u84 Z1438 84),Z5571,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2036,(R Z6879 u116 116),Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z7438,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3203 126),Z7468,(R u65 Z23 65)⟩,⟨(R u71 Z739 71),Z4427,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R (R Z5641 u50 50) u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2072,Z6926,Z2072,Z2072⟩⟩,⟨⟨Z267,Z3390,Z7618,Z267⟩,⟨Z928,Z4671,Z928,Z928⟩,⟨Z1654,(R (R Z5826 u50 50) u60 60),Z1654,Z1654⟩,⟨(R Z2347 u125 125),Z7044,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z3619,Z7729,(R u1 Z398 1)⟩,⟨Z1124,(R Z5328 u26 26),Z1124,Z1124⟩,⟨(R Z1816 u107 107),(R (R u58 Z6709 58) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2541 121),Z7176,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4088 u107 107),Z7808,(R u76 Z596 76)⟩,⟨Z1325,(R Z5433 u42 42),Z1325,Z1325⟩,⟨Z1953,(R Z6829 u28 28),Z1953,Z1953⟩,⟨(R Z2848 u53 53),Z7337,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3247,Z7495,(R u1 Z39 1)⟩,⟨Z787,(R Z4478 u107 107),Z787,Z787⟩,⟨Z1565,(R Z5687 u50 50),Z1565,Z1565⟩,⟨(R Z2131 u107 107),Z6962,(R Z2131 u107 107),(R Z2131 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),Z3451,(R (R Z7650 u28 28) u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z1001 84),(R (R Z4950 u26 26) u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1703 65),(R u58 Z5977 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2406,Z7075,Z2406,Z2406⟩⟩,⟨⟨(R u76 Z470 76),Z3672,(R Z7749 u28 28),(R u76 Z470 76)⟩,⟨(R u71 Z1161 71),(R Z5360 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1832,Z6740,Z1832,Z1832⟩,⟨Z2620,Z7242,Z2620,Z2620⟩⟩,⟨⟨Z637,Z4223,Z7829,Z637⟩,⟨Z1379,(R Z5474 u107 107),Z1379,Z1379⟩,⟨Z1976,Z6849,Z1976,Z1976⟩,⟨(R u117 Z2866 117),Z7367,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z3304 126),Z7553,(R u65 Z71 65)⟩,⟨Z811,(R Z4570 u42 42),Z811,Z811⟩,⟨Z1591,(R (R Z5741 u50 50) u60 60),Z1591,Z1591⟩,⟨(R (R Z2212 u41 41) u59 59),Z6986,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩⟩,⟨⟨(R u71 Z327 71),Z3503,Z7677,(R u71 Z327 71)⟩,⟨(R Z1047 u53 53),(R Z5014 u42 42),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1753,(R u58 Z6245 58),Z1753,Z1753⟩,⟨(R Z2452 u107 107),(R Z7130 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R Z514 u12 12),Z3760,(R (R Z7766 u28 28) u116 116),(R Z514 u12 12)⟩,⟨(R Z1205 u20 20),(R (R Z5387 u26 26) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1862,Z6764,Z1862,Z1862⟩,⟨Z2665,Z7272,Z2665,Z2665⟩⟩,⟨⟨Z679,(R Z4294 u26 26),(R Z7852 u116 116),Z679⟩,⟨(R u76 Z1426 76),Z5514,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u71 Z2013 71),Z6866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,Z7389,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3352,(R Z7594 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z891 84),(R Z4619 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5788 u42 42) u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7016,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z3550,Z7705,(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5201 u26 26),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1770,(R u58 (R Z6541 u28 28) 58),Z1770,Z1770⟩,⟨Z2489,Z7152,Z2489,Z2489⟩⟩,⟨⟨(R u76 Z580 76),Z3868,Z7786,(R u76 Z580 76)⟩,⟨(R u84 Z1227 84),(R (R Z5407 u26 26) u50 50),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u117 Z1909 117),Z6799,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7298,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z702,Z4342,Z702,Z702⟩,⟨Z1461,(R Z5586 u60 60),Z1461,Z1461⟩,⟨Z2044,(R Z6891 u28 28),Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R Z7445 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38884 ok38884)
