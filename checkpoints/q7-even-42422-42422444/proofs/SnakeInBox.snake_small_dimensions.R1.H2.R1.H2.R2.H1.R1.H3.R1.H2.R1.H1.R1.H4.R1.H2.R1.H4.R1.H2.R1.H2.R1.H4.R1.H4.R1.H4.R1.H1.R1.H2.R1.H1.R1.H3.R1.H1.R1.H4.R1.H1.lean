import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s15017 : Store4 := (node (node (node (node (node (lf 155653) (lf 135802505322647) (lf 893035) (lf 7969669054559328321544)) (node (lf 117108525703317) (lf 179227241136199) (lf 3514795) (lf 8781587009179482718228)) (node (lf 6375596055) (lf 12544200349672429731908) (lf 3318163) (lf 7231916403891613597738)) (node (lf 58827831877675) (lf 6376071201) (lf 7896161319033439420456) (lf 58827831877675))) (node (node (lf 9887652997286160605188) (lf 34638710399003) (lf 16040911055) (lf 7969660049559096819724)) (node (lf 117659959279767) (lf 1679437) (lf 3162391) (lf 7969786155846221561878)) (node (lf 88521223381137) (lf 9076798002144061571270) (lf 3482023) (lf 8781541988576371720240)) (node (lf 1433647) (lf 1876069) (lf 116560312827956) (lf 1433647))) (node (node (lf 1433745) (lf 1564735) (lf 1859795) (lf 7010555458514021908492)) (node (lf 119307817394327) (lf 6375989323) (lf 3178801) (lf 8781623039076013375510)) (node (lf 10847144907794660253730) (lf 52232909840411) (lf 92369177608216) (lf 8191291226307494019142)) (node (lf 12819226795) (lf 135805324288167) (lf 8634058113476532584506) (lf 12819226795))) (node (node (lf 9731940489) (lf 1728711) (lf 1007723) (lf 7674566191972782178324)) (node (lf 18143888236557) (lf 663629) (lf 3260743) (lf 7674701306558673305632)) (node (lf 57727112241161) (lf 761941) (lf 94568469331996) (lf 57727112241161)) (node (lf 12550840499) (lf 860201) (lf 125358956118106) (lf 12550840499)))) (node (node (node (lf 1409392645) (lf 1107989974220161174) (lf 893029) (lf 8560081958509419560968)) (node (lf 1237015) (lf 15503909063) (lf 3293449) (lf 7305631311597431685142)) (node (lf 12819112095) (lf 972894631594852500) (lf 3514795) (lf 7969885246033140170794)) (node (lf 102266259734699) (lf 1585318752055656480) (lf 1409068) (lf 102266259734699))) (node (node (lf 112710479126669) (lf 105015911211163) (lf 7449747505) (lf 5903633720499123699724)) (node (lf 2214797335) (lf 44535388872717) (lf 3326231) (lf 8781505945485701529622)) (node (lf 2886000675) (lf 1777753) (lf 3449251) (lf 8560172060188781084734)) (node (lf 7449485359) (lf 1603340847951945796) (lf 1490998) (lf 7449485359))) (node (node (lf 1695919) (lf 11732412989545260630046) (lf 974951) (lf 8560172032700990390284)) (node (lf 720660063086346376) (lf 7449862223) (lf 3277113) (lf 6494019610548032061466)) (node (lf 100617059377319) (lf 122610245066955) (lf 98966247473176) (lf 8781623067663315697738)) (node (lf 16040583343) (lf 131407143297191) (lf 1785946) (lf 16040583343))) (node (node (lf 11879456905) (lf 1017928978064261316) (lf 1711434935858593852) (lf 7231916391796985692180)) (node (lf 87971467575444) (lf 14027440272) (lf 3195211) (lf 7674737335355692335136)) (node (lf 7046766601) (lf 6241820701) (lf 8043699236229295472668) (lf 7046766601)) (node (lf 1387141674136125460) (lf 15638249640) (lf 8634031101774372962380) (lf 1387141674136125460)))) (node (node (node (lf 1188963496839159812) (lf 450613) (lf 7315693613) (lf 6124985642184786214924)) (node (lf 10256777031044749778962) (lf 1486237360290627659) (lf 3244301) (lf 6494019608349008805910)) (node (lf 14966579355) (lf 48934106488855) (lf 3457381) (lf 8560262121186212380714)) (node (lf 1417261) (lf 7181475939) (lf 128654404042796) (lf 1417261))) (node (node (lf 112161730035853) (lf 104466155389082) (lf 1007735) (lf 7453160222693544607756)) (node (lf 5972893719) (lf 112713499443340) (lf 3277089) (lf 7674737329858134196246)) (node (lf 15369412781) (lf 729173) (lf 3219847) (lf 8781541999571487998020)) (node (lf 4228243495) (lf 61029942616135) (lf 119858981978166) (lf 4228243495))) (node (node (lf 3288473613) (lf 12819292335) (lf 2023655) (lf 7969930265536739541004)) (node (lf 50031738724379) (lf 16040730831) (lf 3277119) (lf 6494019613846566944800)) (node (lf 126456052383911) (lf 122060489244826) (lf 112160387203096) (lf 8781650096957661364312)) (node (lf 97318457409704) (lf 9076843046387410583718) (lf 117661971955796) (lf 97318457409704))) (node (node (lf 14027202705) (lf 14295867589) (lf 1827007) (lf 8781442893991406600212)) (node (lf 1302559) (lf 6107603027) (lf 3424597) (lf 7969930276531855818784)) (node (lf 97318121824393) (lf 12913148743045081579550) (lf 8486484144393913319452) (lf 97318121824393)) (node (lf 4228309015) (lf 109412288176133265261609034) (lf 972868787232243750) (lf 4228309015)))) (node (node (node (lf 10201727113) (lf 434201) (lf 7449927727) (lf 7231790286609372577804)) (node (lf 118208171548823) (lf 15772262603) (lf 3244303) (lf 7010555464011580047382)) (node (lf 1318945) (lf 122610110881943) (lf 3244399) (lf 7969849220534656024624)) (node (lf 11879686315) (lf 1876195) (lf 100067638165556) (lf 11879686315))) (node (node (lf 647199) (lf 4094124061) (lf 811091) (lf 7674566187574735667212)) (node (lf 5972893705) (lf 5436465223) (lf 3260711) (lf 8781559988681230073878)) (node (lf 1368103) (lf 119311374647448) (lf 3441021) (lf 8781623064364780814404)) (node (lf 11879702695) (lf 108203214755541699262988326) (lf 128655343566906) (lf 11879702695))) (node (node (lf 5435957257) (lf 1663173) (lf 16577781943) (lf 7674521155976508391444)) (node (lf 102265185861787) (lf 14966972615) (lf 3227973) (lf 7969786161343779700768)) (node (lf 3288670247) (lf 761947) (lf 125354526933016) (lf 3288670247)) (node (lf 97318323159184) (lf 7047274597) (lf 128657491050586) (lf 97318323159184))) (node (node (lf 1812127763) (lf 125358554316997) (lf 3187075) (lf 7969885233938512265236)) (node (lf 6375612447) (lf 1745107) (lf 3391835) (lf 8781623044573571514400)) (node (lf 15637815465) (lf 14967038159) (lf 112161460944936) (lf 15637815465)) (node (lf 105015642841239) (lf 130857656139946) (lf 1044953869060997208) (lf 105015642841239))))) (node (node (node (node (lf 286725) (lf 135801968320663) (lf 7315742821) (lf 7969714090555602108424)) (node (lf 117110136316053) (lf 1468229559387799623) (lf 3178761) (lf 8781623037976501747732)) (node (lf 6375858207) (lf 12544200349672429731860) (lf 3408225) (lf 7305703380186586021930)) (node (lf 10994736874783114616866) (lf 6376005665) (lf 98967589650476) (lf 10994736874783114616866))) (node (node (lf 9887797112474236461060) (lf 34638576050203) (lf 1076488969238724782) (lf 8191020978444014092300)) (node (lf 1253401) (lf 44535388921925) (lf 3227927) (lf 8781442895090918227990)) (node (lf 88521290514584) (lf 9076798002144061571222) (lf 3252619) (lf 7969930285327948841008)) (node (lf 3288719403) (lf 13134568226422340206660) (lf 119858847760436) (lf 3288719403))) (node (node (lf 1695889) (lf 11732412989545260630046) (lf 1859763) (lf 7305703363693911605260)) (node (lf 119307280507017) (lf 7449731147) (lf 3244337) (lf 7231844337501482516506)) (node (lf 10847144912192706764834) (lf 104576584825608357357961290) (lf 92369177608216) (lf 8781587036667273412678)) (node (lf 16040452267) (lf 128108608413863) (lf 1671244) (lf 16040452267))) (node (node (lf 10805715085) (lf 1859783) (lf 1007707) (lf 8781370836397368541204)) (node (lf 15944730714125) (lf 14027440332) (lf 3293511) (lf 7969876233336327274528)) (node (lf 3288670217) (lf 761933) (lf 102265050841116) (lf 3288670217)) (node (lf 12550856883) (lf 128108608659625) (lf 126458467762266) (lf 12550856883)))) (node (node (node (lf 4630618117) (lf 1107986125593821334) (lf 893005) (lf 5534689831825006821388)) (node (lf 30238650343447) (lf 126458200178887) (lf 3326217) (lf 7674566193072293806102)) (node (lf 14966595743) (lf 117112082825364) (lf 3375461) (lf 8781541985277836836906)) (node (lf 128654538801323) (lf 1585318752055590944) (lf 116559775957036) (lf 128654538801323))) (node (node (lf 112711552966797) (lf 102816351084699) (lf 7047094321) (lf 6493929530858903093260)) (node (lf 48930482233367) (lf 112713566560397) (lf 3162395) (lf 7453367393773962166294)) (node (lf 12148121769) (lf 5973401685) (lf 3473785) (lf 7969885257028256448574)) (node (lf 3154468903) (lf 15638241477) (lf 112162400469046) (lf 3154468903))) (node (node (lf 113261375897744) (lf 105015911309471) (lf 974935) (lf 7674737324360576057356)) (node (lf 972865490711134356) (lf 14027448523) (lf 3359035) (lf 8560172040397571784730)) (node (lf 127005875314855) (lf 122610245066907) (lf 100065759117336) (lf 8191327260602071187536)) (node (lf 1450033) (lf 9076870068535266394310) (lf 1867876) (lf 1450033))) (node (node (lf 14026940553) (lf 1613893) (lf 2023647) (lf 7305703368091958116372)) (node (lf 87971467575436) (lf 14027423888) (lf 3244363) (lf 7969885240535582031904)) (node (lf 11879653543) (lf 6241755165) (lf 8633995046589074866204) (lf 11879653543)) (node (lf 12148162708) (lf 15638233256) (lf 8634058127770183745620) (lf 12148162708)))) (node (node (node (lf 1188972292932182020) (lf 450601) (lf 1957999) (lf 6272559594774731063308)) (node (lf 10256777044239291973655) (lf 1486246156383649867) (lf 3260685) (lf 7305676347593705472022)) (node (lf 12819095703) (lf 52232641372183) (lf 3506533) (lf 8781623050071129653290)) (node (lf 33538393350187) (lf 7181492323) (lf 128654404042796) (lf 33538393350187))) (node (node (lf 385041) (lf 102816283967642) (lf 974947) (lf 7674521151578461880332)) (node (lf 2214797321) (lf 114362968211596) (lf 3162407) (lf 7969885235038023893014)) (node (lf 12081004712) (lf 729113) (lf 3375485) (lf 8560199085085080240196)) (node (lf 7449468967) (lf 61029942616103) (lf 125356540198966) (lf 7449468967))) (node (node (lf 5435957261) (lf 12819292319) (lf 2023639) (lf 8781587004781436207116)) (node (lf 10404224882845128286226) (lf 13893198023) (lf 3309887) (lf 7010555469509138186272)) (node (lf 1035927981531660455) (lf 122060489179290) (lf 116558433779736) (lf 1035927981531660455)) (node (lf 797232803100295312) (lf 9076870068535266164902) (lf 119860995244116) (lf 797232803100295312))) (node (node (lf 7674638256168252833928) (lf 15369609413) (lf 16577716415) (lf 7305793440084505690132)) (node (lf 2214846491) (lf 6107619411) (lf 3490133) (lf 8191291205416773091360)) (node (lf 128104984289447) (lf 14967070935) (lf 8634058096983858167836) (lf 128104984289447)) (node (lf 3691307031) (lf 109412288176133265261609002) (lf 972881981371777086) (lf 3691307031)))) (node (node (node (lf 11275468937) (lf 335897) (lf 13503516619794991923246) (lf 7305577262904345001996)) (node (lf 118209782161559) (lf 129207314784459) (lf 3260687) (lf 7231916392896497319958)) (node (lf 2214830105) (lf 119311441649815) (lf 3285391) (lf 8560172052492199690288)) (node (lf 97318390292621) (lf 15772475619) (lf 7896026217641687826484) (lf 97318390292621))) (node (node (lf 647215) (lf 4094074925) (lf 2023651) (lf 8191075021639542636556)) (node (lf 84122774184073) (lf 6376005711) (lf 3309863) (lf 7969930271034297679894)) (node (lf 56628003282983) (lf 14564376728) (lf 3473789) (lf 8560289157077627813956)) (node (lf 12819243183) (lf 128108608643239) (lf 116560715481146) (lf 12819243183))) (node (node (lf 3288604689) (lf 1728709) (lf 16577650871) (lf 8781325800401094754324)) (node (lf 119857371906203) (lf 16040714439) (lf 3162439) (lf 8781442900588476366880)) (node (lf 26940786663433) (lf 6241869909) (lf 126454038577176) (lf 26940786663433)) (node (lf 1466419) (lf 7047274597) (lf 119860458373196) (lf 1466419))) (node (node (lf 1220629) (lf 1630279) (lf 3252619) (lf 8781541973183208931348)) (node (lf 2080595991) (lf 14698602707) (lf 3440987) (lf 8560081975002093977638)) (node (lf 15637749897) (lf 14967038111) (lf 116559507521576) (lf 15637749897)) (node (lf 100617327796375) (lf 130857655943338) (lf 1071975466825269336) (lf 100617327796375))))) (node (node (node (node (lf 286739) (lf 855784546461073558) (lf 7315742797) (lf 6494001586253917896712)) (node (lf 117110136348821) (lf 1468229559387799623) (lf 3227913) (lf 6493974572352735019030)) (node (lf 10805829787) (lf 118761551708356) (lf 3440993) (lf 7674638261661448142890)) (node (lf 129205167038635) (lf 5973352481) (lf 100067101294636) (lf 129205167038635))) (node (node (lf 9887797121270329483268) (lf 94905178124558541550665754) (lf 7449944145) (lf 8559955859918876213260)) (node (lf 18143619768341) (lf 44535388921869) (lf 3277079) (lf 7305766419586253045782)) (node (lf 88521290481808) (lf 9076770979996205891734) (lf 3408249) (lf 8781587024572645507120)) (node (lf 3288719399) (lf 1603340847951945826) (lf 125356405981236) (lf 3288719399))) (node (node (lf 1433759) (lf 1432179320012849182) (lf 1728691) (lf 7969786150348663422988)) (node (lf 119307280490633) (lf 6375989319) (lf 3309873) (lf 7305631313796454940698)) (node (lf 10847144912193109426215) (lf 104576584825608357357961242) (lf 94568200896536) (lf 8781623065464292442182)) (node (lf 12819226791) (lf 131407143526567) (lf 1736788) (lf 12819226791))) (node (node (lf 14026940557) (lf 1728715) (lf 1007675) (lf 7305676346494193844244)) (node (lf 18143888187405) (lf 114912791199888) (lf 3342663) (lf 8191237162221244547104)) (node (lf 7046832169) (lf 761885) (lf 1277980) (lf 7046832169)) (node (lf 1482805) (lf 15638249700) (lf 126459138850916) (lf 1482805)))) (node (node (node (lf 1122313) (lf 1107989974220062870) (lf 892973) (lf 5682263784414951669772)) (node (lf 47832447000599) (lf 1663051) (lf 3178765) (lf 7969714098252183502870)) (node (lf 10671579287) (lf 1761367) (lf 3391845) (lf 8781587021274110623786)) (node (lf 128655344107691) (lf 1585317652275527712) (lf 119858310889516) (lf 128655344107691))) (node (node (lf 94568470151309) (lf 104466155454634) (lf 1657385143260479568) (lf 7231799293808627335180)) (node (lf 1677910025) (lf 114362968260804) (lf 3178785) (lf 7674728322658879438870)) (node (lf 15369347241) (lf 729175) (lf 3506553) (lf 7969930293024530235454)) (node (lf 4228243499) (lf 127558718603460) (lf 116560447045686) (lf 4228243499))) (node (node (lf 1187857) (lf 12819325111) (lf 974903) (lf 7969885229540465754124)) (node (lf 972865490711117960) (lf 14027448519) (lf 3162431) (lf 7969885237237047148570)) (node (lf 100067236446375) (lf 122610245001371) (lf 102264782405656) (lf 8781623070961850581072)) (node (lf 11215841098488869093392) (lf 9076870068535266394278) (lf 1884262) (lf 11215841098488869093392))) (node (node (lf 11879587985) (lf 55531042086981) (lf 1958111) (lf 7674638249566820237332)) (node (lf 86321998758028) (lf 1728595) (lf 3375445) (lf 8191246169420499304480)) (node (lf 11342766217) (lf 1826911) (lf 8043735265026314502172) (lf 11342766217)) (node (lf 1499191) (lf 1925227) (lf 666609718919331852) (lf 1499191)))) (node (node (node (lf 1188972293469052932) (lf 450585) (lf 7449960551) (lf 6493920523659648335884)) (node (lf 10256777044239291965458) (lf 129206509478091) (lf 3162383) (lf 7969759134248457289750)) (node (lf 14966579351) (lf 103367511432038939215151126) (lf 3408231) (lf 7305766433879904206896)) (node (lf 26941055131661) (lf 15504023779) (lf 8633995055385167888428) (lf 26941055131661))) (node (node (lf 647185) (lf 4094124085) (lf 974931) (lf 8781325796003048243212)) (node (lf 48930482233353) (lf 1695823) (lf 3211559) (lf 8781541974282720559126)) (node (lf 15302230184) (lf 119311441764505) (lf 3391869) (lf 8560226106682844512324)) (node (lf 7449600047) (lf 57731273252903) (lf 128655075131446) (lf 7449600047))) (node (node (lf 2214731785) (lf 860289795624386718) (lf 2023607) (lf 8781623033578455236620)) (node (lf 102815008792731) (lf 14966972619) (lf 3350935) (lf 7231916398394055458848)) (node (lf 126456052433063) (lf 120410617757850) (lf 117657945423896) (lf 126456052433063)) (node (lf 97318457409680) (lf 9076870067985174806694) (lf 128657088397396) (lf 97318457409680))) (node (node (lf 1543675923) (lf 15369674949) (lf 16040845503) (lf 8781532965983954173972)) (node (lf 2214846487) (lf 14430150867) (lf 3424599) (lf 8781587015776552484896)) (node (lf 128104447402121) (lf 14967070927) (lf 98967321215016) (lf 128104447402121)) (node (lf 34638307581975) (lf 131407411765419) (lf 972886379418288198) (lf 34638307581975)))) (node (node (node (lf 11275534473) (lf 1405152774043533336) (lf 16040943847) (lf 7453151215494289850380)) (node (lf 100066162573463) (lf 15772377291) (lf 3293455) (lf 7305703369191469744150)) (node (lf 10625473221738958618640) (lf 122609976631447) (lf 3408241) (lf 7674737344151785357360)) (node (lf 11879686285) (lf 1892579) (lf 102266661453876) (lf 11879686285))) (node (node (lf 1216014783430770704) (lf 4094074909) (lf 2023635) (lf 8781370831999322030092)) (node (lf 119307280507029) (lf 7449747535) (lf 3326247) (lf 8191291199919214952470)) (node (lf 56628540203047) (lf 14564360344) (lf 3506557) (lf 8781695121958818873412)) (node (lf 16040468655) (lf 131407277777095) (lf 119859250413626) (lf 16040468655))) (node (node (lf 5436088337) (lf 1859781) (lf 860249) (lf 7231844334202947633172)) (node (lf 119859250970779) (lf 16040845519) (lf 3211591) (lf 7231979448788838760480)) (node (lf 2751782921) (lf 6241869901) (lf 128653061865496) (lf 2751782921)) (node (lf 3959857203) (lf 860263) (lf 117661971955796) (lf 3959857203))) (node (node (lf 83417800140907063963435012) (lf 179226167328839) (lf 3318163) (lf 7674755343157132083220)) (node (lf 4228112411) (lf 1761491) (lf 3490139) (lf 8560262118987189125158)) (node (lf 128104984289417) (lf 1004422578034032798) (lf 119858042454056) (lf 128104984289417)) (node (lf 105015642742935) (lf 129207784521898) (lf 5460866824533992112136) (lf 105015642742935))))) (node (node (node (node (lf 4630585349) (lf 1107989974220161190) (lf 7315742765) (lf 8560036922513145774088)) (node (lf 116558702772373) (lf 15503843527) (lf 3260681) (lf 7231844335302459260950)) (node (lf 10805829783) (lf 118761551708308) (lf 3490145) (lf 7674737340853250474026)) (node (lf 129205167055019) (lf 1585318752055656528) (lf 102266124582956) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 105015911276715) (lf 7449944113) (lf 8781316788803793485836)) (node (lf 18143619768329) (lf 42336231399437) (lf 3293463) (lf 7674701301061115166742)) (node (lf 88521156264080) (lf 9076798001593970114710) (lf 3424633) (lf 8781623053369664536624)) (node (lf 4228259887) (lf 1603340847750594628) (lf 128654940913716) (lf 4228259887))) (node (node (lf 1695903) (lf 1432179319744348190) (lf 135255098540210) (lf 8781442889593360089100)) (node (lf 119307817394313) (lf 7449731143) (lf 3424565) (lf 7674566195271317061658)) (node (lf 10847144912193109418018) (lf 104576584816600607743361050) (lf 8633850929201975492632) (lf 8781650087062056714310)) (node (lf 16040452263) (lf 135805726941351) (lf 1753174) (lf 16040452263))) (node (node (lf 10805715081) (lf 1859787) (lf 761917) (lf 7010555462912068419604)) (node (lf 86322065875085) (lf 114912791199888) (lf 3162443) (lf 8560172043696106668064)) (node (lf 57727649128457) (lf 6241820749) (lf 7822338307344378200092) (lf 57727649128457)) (node (lf 4094074901) (lf 128108541542568) (lf 8043735291414593568844) (lf 4094074901)))) (node (node (node (lf 9740061028098951421956) (lf 9076653868811560468630) (lf 7315693645) (lf 5903624713299868942348)) (node (lf 10256632915856673923090) (lf 58829979623499) (lf 3195149) (lf 8781370837496880168982)) (node (lf 12819095707) (lf 52232775721031) (lf 3424613) (lf 8191327239711350259754)) (node (lf 128655344124075) (lf 6913040483) (lf 125355869110316) (lf 128655344124075))) (node (node (lf 112161729937549) (lf 104466155454618) (lf 1657385143260479536) (lf 7305586270103599759372)) (node (lf 48929945346057) (lf 936861435992506508) (lf 3244321) (lf 8781532967083465801750)) (node (lf 15369412777) (lf 5973401625) (lf 3187075) (lf 8781623061066245931070)) (node (lf 7449468971) (lf 1892455) (lf 117659958689846) (lf 7449468971))) (node (node (lf 2214731789) (lf 12819325087) (lf 7986667575) (lf 8781541968785162420236)) (node (lf 1269787) (lf 14966989007) (lf 3244351) (lf 7969930273233320935450)) (node (lf 126455515512999) (lf 122060489244874) (lf 1245208) (lf 8781650092559614853200)) (node (lf 797232803100295312) (lf 8781695141208057757862) (lf 1917034) (lf 797232803100295312))) (node (node (lf 14027071633) (lf 1459221259950268420) (lf 1958079) (lf 7969786154746709934100)) (node (lf 87971467526284) (lf 5839167571) (lf 3391829) (lf 8781541979780278698016)) (node (lf 15637749927) (lf 6376087639) (lf 8634031075386093895708) (lf 15637749927)) (node (lf 4228309031) (lf 61030076604459) (lf 972862190162477082) (lf 4228309031)))) (node (node (node (lf 1188972293469110281) (lf 434217) (lf 7449927759) (lf 7010429357724455305228)) (node (lf 100615985504407) (lf 14698520779) (lf 3211535) (lf 8781415873493153955862)) (node (lf 14966841503) (lf 122610110881991) (lf 3441003) (lf 7674701315354766327856)) (node (lf 59926672416811) (lf 15772459235) (lf 8043735273822407524396) (lf 59926672416811))) (node (node (lf 385055) (lf 4094124077) (lf 1007715) (lf 6493974566855176880140)) (node (lf 5972959257) (lf 5436465227) (lf 3227943) (lf 7674755344256643710998)) (node (lf 15302295720) (lf 14564376788) (lf 3416479) (lf 8191327254005001420868)) (node (lf 11879702699) (lf 61029808136231) (lf 1523770) (lf 11879702699))) (node (node (lf 3288473609) (lf 1630405) (lf 16577781975) (lf 6493929535256949604372)) (node (lf 120409073885339) (lf 16040714443) (lf 3178821) (lf 7305703374689027883040)) (node (lf 1384489) (lf 999919527894007962) (lf 119856968712216) (lf 1384489)) (node (lf 97318457376912) (lf 1908841) (lf 126458199326806) (lf 97318457376912))) (node (node (lf 1812111379) (lf 125908377247941) (lf 135255903944894) (lf 7674737328758622568468)) (node (lf 4228128799) (lf 14698586323) (lf 3359067) (lf 8560262115688654241824)) (node (lf 11879653513) (lf 14967070879) (lf 1376296) (lf 11879653513)) (node (lf 105015642841255) (lf 130857656139978) (lf 972891876976427088) (lf 105015642841255)))) (node (node (node (lf 92369178460297) (lf 1531963) (lf 16040943823) (lf 7674512144379207122956)) (node (lf 117658348617879) (lf 1053962173398221003) (lf 3227925) (lf 7674638250666331865110)) (node (lf 88521357631641) (lf 122609976533143) (lf 3457393) (lf 7969885249331675054128)) (node (lf 96768634470540) (lf 1925347) (lf 1474612) (lf 96768634470540))) (node (node (lf 1302673) (lf 4094009373) (lf 2023603) (lf 6494019602851450667020)) (node (lf 88520954929289) (lf 5302214727) (lf 3195179) (lf 8781587010278994346006)) (node (lf 10846928735012546469922) (lf 1794139) (lf 3383707) (lf 7969930297422576746566)) (node (lf 11745452199) (lf 131407277777063) (lf 8043735281518988918842) (lf 11745452199))) (node (node (lf 5436219409) (lf 1663175) (lf 206716105719896) (lf 7305631310497920057364)) (node (lf 1286173) (lf 1712209) (lf 3227975) (lf 7305766425083811184672)) (node (lf 7046766631) (lf 6241869853) (lf 117657945423896) (lf 7046766631)) (node (lf 12282405043) (lf 860261) (lf 119860995244116) (lf 12282405043))) (node (node (lf 99516339658901) (lf 179227241070663) (lf 3482023) (lf 7969930269934786052116)) (node (lf 4228112407) (lf 1794259) (lf 3277151) (lf 7010555475006696325162)) (node (lf 1400875) (lf 6376071249) (lf 128654135607336) (lf 1400875)) (node (lf 135802505322663) (lf 1071985919098699946) (lf 5903633718300100444168) (lf 135802505322663))))))
set_option maxRecDepth 524288 in
private def p15017 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe1437246e38e6e0e0c3714841821e08a406c483f85b60a2a37dc1b703320622304c83305f2021a303c6070c12057437d460782ca05640b18606904f1024413483d85f60e3241dc2a5054618623fcc7f904f902be31080af0c1520e603780630c3d20de1e4815483830704025483580ea01e43064833873a20c622c8446905f0b1c1d8827e905b0434050482b862e20a616c828a8f3f03d43cf809284ab043c11481c104a90766114876c83a3076402081d0904f0e3c1d2407f80fe07aa412c2f70609145e287851690470bdc183482189de14341d184390601207e01580d701d9207604d845b064d206e0ef88149033116c104481785ea0c1a40ac45b01360822409c185046520461cb83f6901f116c04d833506450e3606b835085670cc4181830100f609ac07782b302320b7c1c6480d85ee0d3a1a3c35b068d202e0c283f88f7b1ef422f480983c208b2403c5270a2d0d1e1788346900b114c23b48038f561eba400c48f09b9190613f87e1002514d60d481b50c81025618985350ec60252010c009009e0084246c0a509421232010c0e500411ffe003805702ce004a3fec39b07ed134e0d384d2804b0144153800b00491fee003827f0ff31f8400847f78696036a3fac17903a51fce0f8808e82fb01a40be47f1813a028418c80cc8fdf014c00582a90049098e1318261088d1fb60ae87dc8fd701c40eb47e98226012a3c2c7950f091f9e26782468f0b07bc3ee44938042124c258811c824f045c093449f82261e12093c1c9024d01f6010807d093e12423e2c7c50fb91f4e0f987968f970aa401142e5859a0b923e4c4d504f91f1625c84c904391e4e16d804a893712843cb406180c2006a069c07901e61244246879d0936023c06981ed043e095212ec25d04b6111a3abc00f0f1a1e5a106c0a70f2d0816102843f041914f602d879286e30b241b8453783621f4a29ac2c10f49029607a80a48a5f03d43e5452981ea1f12291c2b904fd0fce23083f287e311841f8434388c60d0a1a3c463068d0d1623183448a43118c3ab422588ca089227ac52909e9143e294850e8a3714dc29a449f8a46127a284c52f0f91139e29784e68a0f142428344fd8a1213f2279c50909e51446290851089ff146c27f44c98a361322258c51b096111a629e84688a6b14d423445338a6611a229dc53b08d114e629c8468895f01542574223844603f40d682428f2f01e43cb47bf88c61efa3e3c06f0ebd1f06035875a8f0b07243dc44af895e003a280c39707f9134e3e082488977056c25d44cf8a02134a25dc0570f8d12ae0d884aa896f07cc25d44ab81fa088c3c28249096e148c267449b8a5e12aa052c075014a023a01ec49b00791f9603887e3859a012a3d8c07109470b3c02544998f6200920bec17d0035125601e8495093214bc29184830946003c047815703da05323f0c4db09051f7e001813e8f331e6401e47dd83561e12298c0710fb513a629884e88fb706dc02547d982ba00f424a852f0906004c00187868f3700f43cd809089bf00f424c852309be09f23ebc1b900951f4e07e87d28fab07d425d47d380f207d429f47d180ae0afc3d647cf856e09fa3e6c03d0932121400947cb814e02423e4c49500791e1e3c381408f8f02b425d47c18f8200f23e2c0a700aa056c0d284ba8f87001c008478f807e01140eb44bb8f46140425d813f000a000c3c747a38912129c3d147998f3205123e0c49b09a3146c26841cf8322073a272c1150632027a26cc52309b1135626a84e48f631ec401e4497892e00f2257c4af02391efe1ac82f306de0d123dec4690a4a14dc29a4481890213ca3ddc1b9029913e629b84f88a4f14a4293449d893a00f2277c53709dd1ee6168804a8f6f148c25b44af895e121629184848f6b029c08e453f807a1e6c04a44cb8a7e132a3d9c06f0249123e298848e897f14c425f47998f3212da3d8c4950a5e123223ec4bb08fa138c13f47af893200f23d6c03d04fe12643d5c52309bd1ea625d850109c51e9e09481408f4b0c4c142447b80f21e2a23cc05702c602b401e8495093211e423d848309461e8e0078001011d1e86165804a8f3f1e6c01e478b8f1600f23cec52309451e6e25187998a4612623c5c49b094a023a262c47d0989128629784a08f07003c01e8783090512ce3c584b28f2f03ec04747958a5e12ca26dc52f09b51e4e0ac813f023a12cc29784ac8f23047401e878309591e3e047800f0f1b12843c5c52f09051e2623e84ba8f0f12ec01e847d09391e16094813e8983073401e84c10f0714bc24a4781838a053228fc1c5029d11fe23f851e8eff0b7c1564481890214b23bec09b04151dee03f850383be07aa1c5c4690716140c29a477989e20c0a3bbc1e103d5140e29b85028eeb048404080e88ee70bd419a877181020c1a3b7c1e1010607aa278c52909e113de27684c78a7e13da227c18b04610cbe29484c6862b113c197808d06291db60e081888ed706fc0c5476988be0e1c175c5270a521412171c2e300860baa3b3c22f046607040c5476585b2045418f837c899b14bc266476389c2129628d84a48ec311a428785290a71049e16e804a818f031c00c4123824e00fc091475f859e0ba23aec06902ee006a3adc17b0035143629b850c851f118c1ae828f068d1d661e487548eaf0d641a24755837e05523a9c32d0b8d) (q (ReplayFast.packedGroup 6 0xfcc209880506da101c463850f09f5101e41e85c8851f0a3c1ef8409049a0cc42e784070b090b561b682d4851f09342e783df08220cc4147844d0b51101e226828e87e710441f9880685e7083c179840687e70fcc116851c880f101c22988ab0b41101e12685a085e7083c22982f303c216b410a855085e70934455420f81ce083c20884070b21083e2aa820f0bd60bcc28388ac85e70cc42d3859b05e5141e1b0823b07be21fc2c785068aab17442c585d5065a112c2a9c41105e70f7c147c45f0a4a08b62868850841f078403f82f3045a078410788bf019e0cc42a985b1051e16ba2a9c331042a155c147855485e7078403f820f045a22fc06782f28a2f035c17b88b2885f033c07443f3872210bc0c9851707e514861b0859687e70e441f9450f8a1e2142179c2f30ba50b5616a85208a77033c3df431581ae14ea179c5ad0aa61744179836f062a1efa276c26d0d590c0e0e3814c81cf2334073822d81ae22fa073c0e7045a1712073c0e70b910a3e1ad82f105aa1efa073c331051e233413981e10ece0d6c17881e1019e07ac1d5807b01ce0c0c15884ed051a226a147c8cd051e07842ae812f0afd157610d807f0ab90a3e14781e1025e15f410d807f0aad0a3e14781e1045a04bc2bd821b0aa301fc2a9428f851e04bc2bc82130b561dec10d8550851f0cc417881e1045a23143b380cf051d1dfe146877e851f0a3c16ac4f109f50a7e16a829e919f0bf422344f189e2233c18148bf83c21d9a139c273117d233e03d81ea918b0d8446248cd8b3e232e2f588c9842216a2463c2f10a41018e07480ed00c600ba147c2f1051d23161b183590bcd20c61ca8830907b0dcc41e48c3881a1ef2460c2170a8122ce14b835489ef0cc427b477581021dd401780ec845b157c116459b889a112c2cd422d845a167a445c30511660c2a2afc1e1089f02140f5422d84ea08b2197c333065a157a107c8bb041e035404f422d845a0bdc06b830b010222ec1974125889a112c2d740eb889e08c4020888b024a03aa116c2f906160204116832e874f03a40768063024908b60f1824d117608b406a818b049a078c116820f0092070c27783a706fa0c6418243a785ea2302107c1e3049a11541d3820e918311143b3822d0222062c024837c8b2b10042ca43cd88b2052c1ca83e3079922fe1cc83ac917b0b4417448ab83c622aa45dc1e3049a08ba45cc1e3049a08b22f5c1e3049a115445544f586c20d642f5431589f613d418a4595881610342ca48b787ae0eb20f4c23b03d122ce040833a915722ac11643a78ed608b2197c2110432152a0f4c539065e143c0f488b3074d22d622b8446880f100c20348b384d601ec185459786b2165a458c35906ca15b2457c4110a350c061ad83008d5b1ab4429c8530a250c0613683008b6b052c2da458f8476201a203c4070b1d22b6108858486470bec22d809b064522ae3b5864084cf099413345b588b219022d0c5b50b4122a61138446914308b408780da900f11841c884030ec31d841d2439388a6111a1c4c393100e2282175c38905d6117a453c59f046a16da2dac2110b5914b610885b08a0f11342da44ef849a229a159c5250a5a13bc28382b2914f115423b48a588a20e541ea48a389e6144a450c3dd10b1227e104889d821a036a426c38f07b2102442645dd836212da27bc32d0bb90c06178834709ee0c0244dc4c7068d145e28b83a49133149422f4897842216ca0c7c1bf031d211e10885b48fe304543f844b782ba12da421c335108d025608080948977069425d47cb858e210a029c0530f95225603882e48feb01c43fa47f381fe1fca1b8c10306e1224e0b6813290fb0adc43e44938222124a011c00900450e4e2008392904f0f644134837838e20da1a5c11106951fde08887f6912306fc0c4488b911600ba447c29f05ee0964185488d876e0502445c041031522260e1804a8c83078c10341438c82050a259c1450966003a443c445041522160f0822e8f7705ac3dd43f585ae070c1fa8422828319040a0485b8252216a190c45305f60dcc190456986b60da41b38568846708cc0cc87669107167c10c854e8bcb0f742f2488182f206641d5813486a30bdc1a8487f86c20cc421b487d85460a4243dc0b300aa003a43cc39f05320fda43bc06d024921d620783a290c70edc431487386b60bc41804493869a036a027c04f092521c6080809186260242011c0e5009e008a437c1f50a511e9e0d587a6908f116c423484f86b6213a436c39108060e921e9c44108760c921e7c3d308760f3a435c29b07ed21a60fa81b10f3d1e6e07d879a8c83000c32045ff85de0c02058c0b10bfd219e1ca83d090cb138413e44b7815a12da0a0c47d0281218e0d9814086130be418444d989b213aa430c3c310891e4607b879086970d2c06e485f820606d4124485d85fa099e133844690b706ac0a348598892117a42bc45b088d1ab61c883a287e309641d64393882a0e4c1f8462d8d5a18cc151862c8d5b0a9415386ac90ab114c191485389e60c02428c3910749213e17883028a770bdc1aa447f8a7611fc216484d8a7614441d1448189020c0a3bcc7790a7110de22f85250a1a146c21b83a4909706fc0a74849837205ac0a7484781360bd41828257064921160b7814e90870edc141479b80f21e6a39bc1b102061eba371c6e306fe) (ReplayFast.packedGroup 6 0x6a063c067028e031c31048cb884e18520bbc1770c29051e0a3845d0c49231e0de81d68fcf095c30c453f8fce1e8a123c1a7048d051e033875a800b03fc0fa87af0a7e1edc002814686130b1c1618308918303d407b88bf8c1607f430b48b583fa0282459c07110c922c605180a7115b02743054809861a0c4c404489b89b6128444d81ed03fa182c056809291371d643aa861b11330ebc141489788ba1882446c31f0c4521f625b8610848b07b410f824d048a185a2bdc62310fa0c3c31080c10c1e03e401a804d0af6185c0fe86110a12010c01f8159111915ee01a804d0af61854038888d8706187a442c21f10ff037c06c487d8136171a431c00d00da032401a809b014601c430f804d0b32095c30d87cf0a621354312848b002e055c3f0c3ab0ab11666038861f00da183c0268043007e18643e1848309ce21f419f838306fa188a2bdc0f7034e1422298c16904fe1f8400b422381ee06b401e879109a2037c11182430c1a087c06c40bf835a1eba01ac865017e17f401a803b0136028c100861b09670b14163862308da189a100c1ed04ae166430c83af08b2098c00381fb0c22057425940bf818602fa0fcc2c505820c220acc1a5035618542988612817f02fc431861f02b2185c0fc820104c6186c163857b0392189a432c61f10c70ae429ec2b706131d9c30d415982b201ac06641598c1e026c04b80a303da00e415a86210612186c15f82c5058e187431186270096071c0e181bd0c22184c30a812902b214f425580df09261832184c257061213da42bc00f000e214612e8618908f028c05c84e50c410a4602e82b702fa18542cb82910f5e03dc07c861710672064311482d8c42030c27248198852125a148c291101f0e0c3114291856e1eac13f848d061a0a4407b80f501e6185c305860d105a07f430884e9876e125e23a86268523165c15b87ab091a0c3402e849709d21d6c01f804306fa0cfc17082908b2f06840d281a90c22189c0ba859690130284305480782da053a2bdc2c50af6188a3fcc3bf10891fb602c80128fab0dfc31147bf82d200523dac09704111ea607c80f701ea03cc31186170c16183418c882d08e607e412e47878a121e1c241800310f51df621386248edb10a43e0861e8bb30edc16385d880bf017c0d9815b0b3515ee15c857b0c3d1da612f861a8ecf097c30e44bb8976182a3b0c3bd0c4a1f1c215861e8d5b182c05787d48d1b05b409a467d88521852303c1fd0eaa16b40c74603804e03ba2e0c4610b81167611a82370b3902c60588603015a1a32058c0b901610ee61c783b8847701543da4235847608d42c345c188c611942e042a78c0e19f4153861e8c0f0aa4151861c8c0b03d418880928c0301d43c545eb887e110c1e545d98f5609fa2d6c451073616b21eac2fb06ad06fe1ca83cb07aa0f8c0df45d588c210141b5851a8ba70f5412f83f68b770f541f244d789b6135a1fcc39b083a0fe22dac3d50f0207dc22345b3849a16d22d8c821113116be209847e8b5b10741e545ab85ea116c04d83248b4f112c1b7876889b30a4c26c826e8b4b0bd440745a38f520a0221bc457086d16860b681fd0f01166e163888c8b330b34145416782ce005a05bc0a9016602dc3004597877e053a173c03f008e0b9a2c7c3ad026d06fe0df814c8b1b06e40eb40e9874e041c07443b987b60ee221bc39d05120f4216ac1df05a910c61ef8409086e10cc21887608b170a741a745858472146a099c1330eee1db22bfc16d029915f60f987ec8af701ac08b84a2891b0afc13e4023891a008a2bcc39707f115d602b801288470a341fb422581a21efa0eec1dd046a08921f6c3ed08451206240845e8abb0f2415545598a0604da25dc1f30975155e01582b08aab0d8445844d381ee134a29ec1a50a7911f61db847d10c514be0538865094a14bc00087f886bb0d7429c4553801203dc0274551820a03722a4c45b119d14b62cf82170aed145e0ef883286170be4185450f821a027a029c00b00a5141e086809c889f0cc42dd418387de060a17ec11305fa0282217c085061611140f543918416081c089809e871b0bf417942d581360b5428f8818843308642a4821b0ae90c16189879a85e7077c42b42ab838e053a138c271074d047e07780ed023e0372147c09b0409059619885c482bf181c0b4816502be1812138c10b01d1086610c88c083d309c418241db847616220c5c0d706a9035612780d5045d03ae13685da81cf0bcc07380eb03c6078444b85a481d70bcc075818b03c6211a0c5c0eb05e607842d340eb831603ac1c8840308c20bcc0f181e103b61114155828f06b207a445642ab85e607842cf40eb85e6062c22280d7071a0dd41aa82ab01020ddc28b847101d50aae18580ed0556223a208c39d088d101e138830a85e7232c17943f3885e1efa179c59f089e062a16ac45b0ef9083e17e839d1169062e073818b041e169410885eb0b65083e07385eb03c216cc10a807f0ab1062e10782f303160b541f9858308a622ac45643f3849a22b42c142d585e6083c16a845307e622ac208850687e7114c455818b0b4e0cc42cc844d0aa50b5612688c905e6083c0c5859e851f14b42d1418b851e0b5441e818b0b190b56147818b107a0fcc2ec418b910a033c404833103c20d84178818b03860b5440243f387be104444280cf06c2))) (q (q (ReplayFast.packedGroup 6 0x9860b08798849706843e6424782ba17f20d6c8770c1d060e114860c812b0254305417d857a0b1c30f87e50c3505c6307804d0c2a029c07a81ed000a058c3d184cf048a04f40b8808e827b029c07a8001106a21fc257413b81fe011c24184db0a1206c40d386110c2a21241d783c90a46186a08bc0ff008e029c08b8483090a136c08786270aba186c15c8523017e0ebc4258612822f011c3e18850822b03fc0238001011e12a43ce884909aa0ebc291861b0792189c087c2bd036a1eba084c04702ba07bc3ee87b70e6e02fc31180ff0c16211c00b4107836e06b2082c15b0ae903c60de87b8812f02fc309409181821eca02cc1af030500660be8615018e183c30f801910560ef400fc4290c4d00661c28620800b051c30f8019056e187400287688033051c30f80590c1e025c0a3861f008e006404885fd00b2183c00f81050c15007e00f8611028e187c02380f1036207d43aa87988133005c24184a10fa5024602c860f028e187c00f8611012206c404bc617022e203a048c1470c3e011c00c801f0c2203c43ec4059828e187c023801f0c2203c40638107021217f430585dd0c2d011e02c805d048d00661d780910bfa031c30780050c36051c30f801f0c22011c01f828b04be095c130830d0c3a0abc00c883b0146026430588690c2e043c08b860d06ae188c1a085da8123001430d801f0c2203c404882570c32001c0ae87cc8123007c30881b1027a04ec30b809102e2025a085c15d028100160a3861f000a182c083860f020b04544074005828e187c15c801f0c2203c4082860f00ba00141898623022e044430b8835036207d43c580a3014e17f401f8018800b051c30f81050c1e017415c80050c2e043c306810b01521e6a085c01f0c22069430a81470c3e041430782b900ba14bc1254005828e187c082860f0572017429785fd003e184401f81b1000a0ed43ad8624820b051c30f82b9003e18440638105021604242fe860d0c46185c02c83130a6d092e3ae85fc835b06643fa41718f1a005a048c1090226183c053860a80f31bec309405b85821d9a00fc05b003e183c063810710c217f200fc01f078a02cc02dc01f0782128402d861502e605c43128091035a185c31180790c1e0e0c30f8147808e00fc1744079820e051c125405b80f2015e02d8057048f183c06385fc81230f042508247003e044c048860b0c360c1441b862680f3091c00f80790c3605bc41b8625092b109c313407980f217f4123801f008a05bc0aa8625075e06b431182c50a6102460788113021e045c30588350122188a1e0c01f09060f041e2c16d0bf90f0600f8495003e0f040b586148783015c0b34247803e01e42fe816b02de18543128057048e120c0b3424780f2007c2fe816b0c2a07b407884cd0942025c12386168497041c082860b0f2e183204bc1090226043c30786070c1501e60b6801f803e232c2fe401f80f2041c30780b3008a053403c801f012e150203cc8cb00f1074e1e1814e80f3182c2fe88a903a6183c08486170216188c082860d003e129c31382c9036a01e402b83c483a717f400f80a703a6129c31341d38bfa029c02a80f106121f841e080010f1606a40d781d30c2a092c30943c19152007c07880550fc21d5c3c1860d036a043c30b401f808a055c3c783c10afe055c3c783c1119e182c01f8097003d1e3e0ab803f01461e3c00f85fc8f1f1e3c467c1570eaa17f405683c08eab055c465453f808a053a1e0c045119e189442288cf0c4a17f402283af077e0f0c1e086270c360b1c29f860b020e183c02a87fb0c3223340a6453f919e18941df86270786186c163875511ae188c08b810b0a7e183a46bc61b06260ebc07881ed11ab024c468c4a909aa0a12467c1690bf9129e022814f077e157430d84a70a851d8e3b18092835b045408b810b0c1606b430744a78c4a01140a681ed01e2025c30588d10626188c08b81110216185c306860f0f2e06b425388cf099e091c30a48d1808a053404b860b03da053c1d780f1012612a426a8280919700fc00d48a98166183c0838861815a182a3c7c60b020e02cc30743c58f1e1852182c8610212183c18280a7078a17f2430c3c50bfa02b42fe8617036a218430781050216183431182c902d601e402b861490c306b424ac16f0c490c1618283c582ea05c44658624860b045c31182c9021e183441a80f1008a17f402a8495060a0f1430d47e183da1d56022814c83e307c430b453f82ae074e0d686250bfa0154022854b10c2211430d83af077e189c16387fb0fc218620d6c5fd02d2185c0f8853f0c4e17f402a861703a6186c0d680170c46120c08884a10c0f0834306453f8bfa12540b4861703e2185c02a80f10a7d074e08c8089079203241ee855a835b0154078803f008a0c4c16284df034e06b430a861302d606640e9454b8232022430b80c903e2152a03cc07901e207c43c54495835e06d40d486130c2e1854125c7bb04961bea1e2c4950343001c3f34033834200cc17ec3af02a900ce01987bb0c2900ce01d827f09aa122c13d803307ae068c0b386130eaa0f1c1e280ad0c16181c17e88a88763234430b803b0066068403887d70fca0b4430d86270762233c2fe87bb11a707f430580ad0a6123460d381b50c2a189c03882d10fad233e0348171003523360fd825c828f07c4305406780ce) (ReplayFast.packedGroup 6 0x1d9a078c01901e217f2083c1730372074a023c0130c4a011c30881730b19011e30d80130c4a011c0c9862702c20b1c23e8129020d03c60ae87a6808f186c30f82b9003217f402380f1002a00143eb861102d2042c3094169836e06640ea410b8356042a05fc0bf0f6e216a0b0c019048d03c600980950092075a04ac1790c490056009862502f2005202ac2df054e1fb420a848309ce0a4a00ac0150c22231c31383b70c36097c02a861f112a095c158405580aa02460db81d680d322c43074055802618944638627002a18441db861b075e097c30e80190bfa184c3f383ef05be0b0c00382a709b20e841f34015875e2122009c013075e0254009800507660ed4313861b037a1e4a009c0190bfa05a40b0862707ae00642fe80050026005430883cf036602443ed804b0c260dc40dd87a70c2e12e43ca84d109fe120c00b80a3067e182c07f81f50612098200ac01302c2189c1eb80050fae0ad4143861b0bd603c430f82cb059e0ec430e86230f7600642fe882f09aa122c002845902fe01a43d6801500aa028c0d640f1803217f43dd845904ba1864291800709aa122c3f64013812a058431380190bfa00140d980910fb6012c30983710f4e1e5424180130c360b1c0a04013803217f40d08012812306cc00c85fd000a012415a80910282186c3f284250c3d024600c85fd012203c20b0c005078a06f430f804b008e0ad416d82d705ba186c30e86230f9e138c3d587890842058442486110e6e1e9c30b8613083e1bec11482270465058600c85fd02c20256424861080d300642fe8001000e18643dd825d03da07ec04a401980d20062063c8b50c2d01a6035861f00d2031c30a4177911a182a0a9c8070082006a00cc01b02ee031c30f806b0032189421388bd0c4d031e00c80a98856189200cc17b0f82187c063860f0152186c00c880e8153031c307821d0c1602a43ae86150b2e087430580c70c1e03d43e0861f008e0ae43d7879d02a60c4c311830d0446189c148861d05ae00141be834d08ea20d43f9861682a7031c307821d0c161f0430f80470eba18542cb82b901ea200c3cf81ed050a006c1d7804102a60ba20e5c2b90395088e3ae876d0c2908763e0861f018e183c1c18385105a188a0f9c0d90c19072e07a831109bd065e30d8611034a011c15a8043000a10a431382d705ba187431181970f5a127428487af076a1e2424187ab0c4a09f440481ed05161d6c2fe4197800a03e4080860f0c16031c18785fd091a138c26a87890916005c14580a303e505fe0808103117d032642486150192055c155801e8193095c30c800704be187416c8047002610a431381c7032d0036059805503da0014006861504460324432413d82d218941df8848819301c400282b50fad00360bf80b3039600340ab821c801b184c30a813d0c2e02cc08c81ed00ae0034002821d0446052c0a480c9048a156a09ec0b31182015c0fe81ff03ee182c42b81ed000a120c250808f049a04f2122c3af07ba2114312421d8c2a058c08c81ed00ae003400282230a82032601a80c883f31fc431140af82b6069402b8005090a1edc00b8105014602bc0f9c1ed0139073630580ff0d59065e24184e7056e095c41d842905260fb43134193894e185431282df117a010441c806b0c1e17f429886110a6e064c3098197039a03e407b862308ea185a0e6c1ed034a058c0598057082617b40f98619000e21ec257848709121324262821d039a0d9411e840d08fd07ce0d2805702c6096430e82570c360afc260849d0322133c1228188832f185430785fd0c2207cc30581a500ae00143f880a10c460c3418d81f901f2137c30d4193894e185416f8625117a20e4307806b0bfa14c430881f30c1614dc0d281630166015c0c981ed0fe2188c0fc80f90f061e1c00383af0c320eac1f24193894e18540d281630166015c20982df0bda1f7425c87b70f2a12c42618483039a003c0cb8193000e11fc30c87a906ca04720f9c1f30a5114de16f88bd107201ac06685fd0c1e02cc2a7453180821fe205cc0b9002d12ee25d85fc895722243094107820e184a253c00507890c3e002830d061e027c060862081e3015c30a80470c3e0014006837101e21ec431140f190c2182c02b8615008e187c002800d06e21f9430d80f109c21354252848b10e200043df43718bfa015c30a81bd037206dc31386110c260ecc0b087a7097a135429885fd00ae18540dc861102c206f431383b3036e184c3d384b909fe13440dd861700aa183c29b833f0182225a19fc005013e0274186831f03da188c42f83710956087c19f84a68a6f182c02b8615037218440b081bd0c4e0ecc0db86130f4e1e5424184b9094a06ec30b80ad0fe6000400a409180aa183c023861f000a024444b40f1800a0134023861f00ae185407886270fca14c6417861a82fb06e40a681fd0c1602b4298861b029e0ebc00285370c4e05f43fd80470fd6187a29bc3af000a0efc3128537078a187a29bc0470572234a298c1b9029a07dc0a7845904c514be16181c5108a136c1d783c304fe186a253c0dd0c190f1603880f082e300140b881bd0f6105c630785fd0c2a0f1415a8005009611d40b885fd014e152a1e2c1c7039218444378616878302b400b43bd876e0d5e4018284860b057430842e983e61842145c7df002504160ad87df0209)) (q (ReplayFast.packedGroup 6 0x54308815b00260c34001804d03da00d43118319017100d60d280190bfa0b1408287c90979005630a8013061a000c02680190bfa001400a809d08b607f40fd8617034e058c02a861b006a120c42b88470c460b140bf84de806b015430d801500260c3426d80350c4a117431084e50c460b1413e4035800a02740fd801308b60c3402b83af077600d4223831d0c45015e0018041108901560028015013a07ec009845b04c5005600980030082026c00a861b0512055200ac0130136028c001804d008200642fe8015090605340ab8016802b136c009809b061a0054311800300820bf401ac2c509b60a1200ac013061a000c02080190fe220e40aa82b91131004e001804d008200642fe80050142027c05180350026186c00a8611040607ec12e8619048a1fea00ac0150c2a004c30d80050142027c01a80a30006013400c85fd0272056c0d28055076e025431380730152048400b80af090615ec23a84550f5e185c32080fd03e5015600a8615034a00642fe815b0026186c00280a1013e00d4001804d02810056009861b000a028404f8035014607b4001804d003217f400a861703fa18440ae801709061e542bd84e902850056001806d0c1e004c30d80050142027c01a80a303da013400c85fd01ee00543088055075e0edc1da86270c4a05e402b86190b321f0c30e848507ea025a02bc3ab07cd0156001804d003217f40d8806d0c1e03dc3fd82610c32189444080bf0c25005600180130c3600642fe80050142027c01a80a3009a21241d787fb10c6030430c4013800a027c0518003003217f400980a904ae005403985990ecd0056002809f01460284001804d008600642fe8071040218540ac81a7018e1842009c005013e000c00c801310720332009c62106fe188c3b2882309ed000e00280590c36015c30f80f100060b6431180f90202183c305808d01520dfc3104003803217f400a861101e2000c30580ff0c2e00140e086130116120c3ca857c8007023402b861f00b6016430d8013002a18440d280190bfa056c00280a103da022c24187950fba04fc0a286130006097c12b804b0c3a18640e180550c4d022e02b861f00b2186c00c85fd00260054308815b011502e605c8620811b023430b80f100ae187c00981030c160404419410380ae187c02c861b06360c7c3ea8620811b03c402c861b01fe040c0bb408b8fce017e00387ec80af016c02c861b0026005430881a5003217f402b805f0326022c3d784850ffe1f9a045c05f00b2186c166800500960724046405f80b2186c16680190bfa004c00a861102b6015c00280f1011a070430982570c32001c02f84eb090a1edc007808b0fb9017e02c861b059a017c30e8627000a03c404681c10c260fbc02d829305420b92083c0f50c1d03c600980150c22069402b80190bfa016c02c861b02b6092a046c617020603dc31187c70c1d017e02c876880b7016430d805b0c4e0b0c3b3405b811a188c00980150c22069402b80190bfa056c02f805b039a049c30b408d8026005430881a500ae00642fe815b00be016c0e68617000a0aec16482c10c3e189c30e81c90f41016e02c861b00b60c24313805f0c16016430d801300320c5c046861f02e21d8441f408d80b214f202fc0590c36001402f809f063e016e02d862280bf016430d80190bfa004c00a861102b6015c00280a3006a028418f862305760b24160861f0c4e18740c987a102ce127c0e184830c2e1e143094059800a016401c805f011a0c3404f80350141016600a861100b2187c04a8013034a00642fe815b00ae0502045c1ed000a028c04588ac8183096430e40a98182027a04ac3b70129023605482bf011a1872054c0590c3e004c00a8611034a015c1ab83bd012b0ed40c98626811b016430f80050f42016430f8013002a18440d280190bfa056c02b859b0c4e064c0e183b50c26168c3d3405f8026005430880190975016613d8013002a184400c85fd02b6001402f81970c4e12ac00a8611003217f4009815b00be189c13d819700b2185c0e4808d012a1fa430540958202024623a8622811b00543088129057200642fe8013034a056c02b80050a121ebc26f84830f6e0c3400b813f014602340484059802a184409482b9003217f400981a502b6015c00280590a121ebc26f84830f6e0c3400b813f014607d4048c09f0c15016615c80190bfa004c00a8611034a056c02b800501fe182c02c813f097a1e5424180170146027c18687c880b300540f78610803f1eac2914015802600540e386270efa05bc00c85fd0026058c2bb4015802600642fe8005002a187c3d0861d00b2186c0b1801e80b3005430f80050fc5007e00a861f000a007c2518622803f0afc00a861f0026015c00f86250326189c0d480590f5a0ebc4224059803217f4002817f0206040430b860b0a5e027424180478146005a00fc013000a012c1688494802b004c0548013108a0efc00f40138c2a004c3128047002a041c3084015803217f40ae80f10c3e185400a80190bfa001404886130f4e12d43ca84bf0906016402581bd0376189c30b82bd0211016609480950c2a011c02482d305b6187431381cf00b1024604a80910c29025630a8013012903c630a80130c4a05e400280130c4a011c16681070c221f6c30981290326189c00a81d1032203c425a84bf00b2) (ReplayFast.packedGroup 6 0xf4c222854881b31cfc214871e819b0b1c3d640c988b2077c10440c78d3e1a141c286a08183063c0cf40bf85fe111a05cc137072a163a05bc2650a2d011e31680470c620aa435b40b589221eac13f86b3070a1a22059c0210cd502c622c839d079502be16388d08143028418888d0815b03943c840ab82ea0f0c0a9407d90021fba03bc01b00820532028c00900a2065403b80e300f902a60ef825c8073102401c408d8662213a00ac015038a0232053c2c50f49017602e81ca814302ac302409d88920ee204cc1910b39025e19a85aa812b043406e4091880613b2046c43d110d01be1c783db065601ba045c36304da0cc42d840118106004203cc3870efe0d0a037c06f0bfd01ce26a85228033102c00c407188aa22ec0f1824d113d01be45183a280db0a6c034c3fd07f61104236834e80cb0d4c1a780d9087a1104277847704aa0ffa02fc41d0ff9016e22a839080b3082428f820a80af0dcc19140558ac208dc2b140478c5a1aaa01cc4650b0900d611e87bc806706240c681c310f100b6114834a80330b842164017863a005621e84450411004e05b80b080230cd440b400f830a0ff2006c2f9080d001e15682b100ca00b2002c4430876081a001c3df0bc90006006860b000a07c400281ed002a18443dd800503da005430880190bfa001c00080030c2a01cc0d480110c4e186c0198192800b003430580190bfa001c30780a70002000c02680050c2a01cc0d481a3034e189c30986170326059c00b848309361832002c0150c22000400c85fd1092001430b800f0c2606bc31387bb02d60f1c0fb8012801f001430b80150c2205ac0cc8132800b000c038861f002a1844002800d0c1600642fe80070c1e029c000803b009a06d408a86270276003a00bc8410c06076200ac007000206c40d586170c26005430680ef10810056006860b0006001400c85fd000e183c053804d0131001600c85fd060a000400c85fd000a185c0d381b50c2a04f431340078002000c0368615034a069c3088617002a00160028006802b0004001806d0c2a069c30b81a30c2606a431381a50c2200ec01b800d0c1600642fe80110c360054241889b0626024200ac003003217f4006860b009a0f02008c001034e185c0d186130352189c0d286110eb207dc0ff8262800300343058003009a00642fe80010072004400a88388023000400c8017000601cc008861d09661da2008c00d0c16006416182c10021005e0008039001a182c001804d003217f4038861f002b21f4259861b003217f415d82bd0c46189c1e480c88023189c0b88622800b000c0208157029e116400c85fd03ee0052000c0190bfa00040088611000a055c00381f703fe00560b18615002709740be8618800f055c3c04005801a182c00c85fd015a00343058005020e0014006860b0202188c0008007000620e433e8496802300642fe800d0c1602b400886150026000c006860b01ea183c41c81010c462064000401382c200160028002802300343058003009a00642fe806d0c1e03d425b4007801a182c001806d0c1e03d4002c04d003217f42848483002d0006006860b0006013400c85fd0c2e03fc002861500da183c05380070c2207d40004007800a185400887ba800b00440098003009a00642fe800d0c16185c07f87af0f6e142424180050c2207d4082400580220034305861701fe000c02685090906001430c8003008200642fe8155075e096412b861d0fa2186a002c0190bfa001c00240138006010400c85fd02ae056c0a68610800b000c02680190bfa001402f800f107201a2008c617002618440f6800d0c1603fc001804d0a121ebc256879d0022003430580ff0006013400c85fd000a187c41c80710c1e185410684d30c1a221411d4011801a182c07f80190bfa07b400884790c290046001804d003217f4006860b01fe1ebc3ce81ed000a01b4424860f08b2052c053820d022e18340f1887f0f210006284878b090600040084013801a04e4102400d800600642fe801500da183c0598047001a184402b815700aa004c0d8824d0c2d004e0068611006a1e5402381ed00ae055c3ee86130006005402a801308b60164036860f009a142432080f30305015e0068611003217f40ae805680b3000c459801480af011c02a801301361ddc10c4055801a184401a8795008e07b43ee86130df60052006c013008e026c0f68035099a000c00a806d0c1e00642fe884903fa23040a58617001a087c12181b50c4e04f42a1400d803217f4001801500da183c02381fd0c2e003403c4047808e01543084047800a0274001801500da004c00c8047006a136c001801500da183c038861f00260c34026801905721f2c24682830c4e18741d783f50c2606ac26f80f903f101563dd8014808f033418d861a806b000c00a80710c3e01b43078013006a188418c880e806b004c00180190bfa005401a86111092115c241806d0c1e013405a87c30c3223343dd4035890600642fe815d00060054036860f009a00642fe80b3002d005600980150c360c7c311831b0c4200d41bf861e806b004c00a861b063e188c18d8621000601bc1c0860e802b00543088013061a00d424184db008e0254140404780260c3401a848309b6187c15c827c806b00642fe8615002a18440ad8003009a001401a8047013900d600c85fd0c2a)))) (q (q (ReplayFast.packedGroup 6 0x1dc05883bb03da01ac3ae806700c21c74325873f0dd2031433b8021032206540128706800305b400d8041100e007403b80b100c2019c026806b03da11641dd800900a200dc01d8053014601cc31c8653000203d403e407382da006c0208807003a01dc0588067009a01ac0f684590776002402880370076014c05180730cc21bd403a82c70f1603ec08080f90d8e00b4379407382da0074051807703da006c035804d0eba03d403987250cda01f6163860080e702240b6801d00ce032c051807703da006c035804d00c201cc16380b503220654012870c80e71e7c186830b066d014e05180c50e9a1bc416380f50a1211ec3cf84ad0d9e0c4c08e874b01be124c3fb826880a30eac0548136807700dc004816d00360104403801d00ee0ebc026875d00ce018401d80510a4613842528053018a023a029c1ed00020294214863c80a305b40308077003a019c3ae801b009a010440383af001200dc01d82b901620eec22c80a303da013c02880c500a6197403a878b01f603fc08086c30dba1b94016c5b5005a22e41a54053857203d43c58075085219d2028c4290e71013e291807309ba0e84247813503221fba01dc03b018a1c9c36c80f5019900ee05181ed0ab20e8401d8001018e18da01dc2b900e61b5433480f50c0100de004816d00360104403801d00ee02c41d7806b0eba019c03080370076013c342862b0d3e1a8406285590cae0eac072869b00a62004291404f82da006c0208807003a01dc0588009006e00ec1d7806b00c20144062855907420eac02786bf0c6a1abc039c2a90016148c26b826e809f05b400d8041100e007403b80b1001200dc02880c500760eec22c80a300d601340338061058e10a434586330cb203943c8804f0d4d014601d816d003601ac36084290d7500ee0b6801b0082201c1dd807708b20074051806b009a010c01f875d00ce01842d080bb018607ec04d80bf06fa00ec039807d00a21944047c4290ca901f634184290cfd01ce37884290df1014607280510ea21cbc3a682bb0f21014616384290f221cb201dc7270db2191439187190cde0af405640378eba05b400e80370d3a030c38f403782da006c0208807003a01dc05883bb08b2028c03080370322224c01281e503be1dec05f803b0176030c44e86790c9a1c2402886cc807718bc0ca8692806f05b400d806b006e1ad421486b0806f05b400e80a300ce01842d080bb018619e4326872b0dd603942a9400982da006c0208807003a01dc05883bb03da1d740338061001202bc0128191006e00ec03e85a101861cac0d3871e807700ec0d4864f0e8a1bbc01080c50cf500ee38f86d70c86031405940378eba0024057816d00360104403807701620eec012845900d6010c01f8061065200dc04480e30076063c0608073053a0df404781b503521c52047c74306fe1d1a03ec6b503521a7201bc75d001202bc0b6801b0082201c03b80b10776009422c806100760304039803703f61ad40da86a480e705b403b801b0082201c22c81f701ed00ee0f18037888e1524084400982da006c020880700ee02c41dd800900760094082875d02da00740838117018600da01dc16d00360104403801d00ee02c41dd84590012224c0ef80bf0ef61a341d580a300d600fc3ae806700c2022406480db004a041401d81af03521b2431f87050da21c0407080d300a500ee01b80c50a0500de39381a30e2500960b6801b00ee224c0ef868d0082201c22c876b01ee2042004c03b006e05b400d8041100e007403b80b1075e028c0f6806b0eba019c03081910012009404981a7014202d403e86f9018a198c03a8073011d01f60b68061003a019c00d806b00ee07b40c880b50082201c1dd8459075e01f4062872f03ee03dc12e82af01e2170a03ec1ed0ab20eac03e80c7814a01ce03984a880fb000433a807d0a4502d63a686f50ca603140108680814300ec01b80a30205024e36d80a102410096004816d00360104403801d00ee00dc1d780a303da00941888092804b00240b6801b0082201c00e8077016206441dd845903da1d740338061004a07dc07b824d018100960d481b50a6a1b4c38c8021018a199a004c16d003a1d7400481b50352009405a85a101861c6205ac16d00360104403807701620eec22c875d0d421a64027c1f70b6a152417c8336804b00240d4816d003601ac3ae80670652031c0d481b502da006c035875d00ce168438b83850da500260b6801b0082201c00e807701620eec22c875d00121a8c06181fb0136042c393400982da006c0208807003a01dc0588191007600dc1dd845900ce01840d38009024e04340b6801b0082201c03b80b1077611641d7806b00ce018435f86350d5207dc2da80f704b61ae405a80250d5d002605180c3018a1a3c31a865b0012039402741278d82168439741218e4e191c36d80c5004219c208bc75d020e045a082c16d003601044038077075e0074051875d020a041c08a81178d2e068c351411582da006c0208807077601dc22c801d021b07ec04d810b888e042617c84f6820f1d740da81af03521a442d086fe820b00ec01b810383da0c4446a40af815e1c840d78702815f068c0d4870a812702bc04940a782020c4c3b180a681f303d407f86e081ef099422340f38e620aa432740f18e720a8c3a440c187ee0302071c45b064a) (q (ReplayFast.packedGroup 6 0xca43b984070039007e22f844b0b8d007600785c70b86112c1b187bc803700ac08f400d80060214217850303d6111421f8257060e0964406801f023e0034001808503d6140c0958027033a0fac00d801d02a2057c2bb401f803e0c9c19d4017807a16da006c08504b2003400b880d007e00bc08f401f8a0e03a200bc085001a09643ba880d01b9000e00185c48017143c104400386c2172c0b28431002e15940b285cb07be002c0018053047a167c00f85a9049a04ac40d83eb067a048c2a7811b0ded007e00180170b9605941ef8023089a117c292850d003e21b42e7401f8aca08f42cf801f00a5005e1b0800b000620f401185cb07be05942e480170b3e10c40ed803b0b9e079c43688a3011900ee0c288b91191005e00184530082078401d8449089a17342d4841d073609342778017072500ee0f080d5107a1724178840908be13c429282b309f614142868821005209ac03c882706da00ec2e6405f83c6093440a404181ce078412e885d0aad00ee20e805f07f2201414a81c08017172c2e384090006002c2e5802306c213dc007844b00820784030853900a6007c1ef845f0a4a00ec2e7401f83c20614409806d1141002e2e383610046000c2e584f705de112c00f83df0862117c2cf800b03b5007e22582ef07be007c240406185de0cac27840538aca08fc2c44041865615942cf823d086100de11c8564801700ac159400382ca171400185b70b9600dc1ef840900160d84218400b88ce00f445382390aca01040058859089a112c2e685a90b8e0bec1ce82f2808300ac29282b30a1a10e41d240378b8a008e2e585c302ca0f7c1b3826d008210cc21a885310e9000e2e285c90b960f7c00185b70046014c2e54023806e008a029c16506b610c201bc239007a229c2b2812b0ef615dc10d854e80470d6c1788239007a16a42b2844d00560acc005c16508bd000e2e185c50b92000c2e582f106ce173c1ef81650121000e2e185c50816002c001802307d6014c2e48367019e003c01b88a7025600f2029c00b0006172c20e839b019e16f42278423060100de20e839b0a66131c21183468007170c2e2800b08160f9400182790b9602541368367019e00dc1a5873b01ba154417386e707061cd201bc5cd006e142c28985c9098e13cc03782f1068a21cc2e3832906da2152011c5ad04be017a005c5c30046097c029839b083a16b41f584510015014e2e283e5000609e42e5826d05c60b8439a403d846e1622011c02300be0fec2e185c907ca000c13c85cb0b8a09b4236803c8047008c029805d873e0022029c5c300be0f940018279001e014c2de85e10bbe178c07583670e521b2c110884c80a7017c1f2800304f2172c2e2826d0e6600f423682e30e7a1cd41528649033610a438d403d8e761ccc1a086ca804711bc1cf83f6803f01ec3bb400f88c2173c01e8329003e0e5c033805d00a613dc17d845306e60c8412f850107aa003c011403d803e0e5c02e8053007a114420e88110af201d41a4825f088e078c0df403d80e611b4030805300ba007c03984710be60dcc41485f506ee0dd41cb8465102215e42fd886b069a061c0da82c705c617bc02585f701fa0134087803d0bb213442f8824903da0552030c06700ba0cdc1b98068803f019c02e807306e613dc033833700ba118403583af0736107443585fb05c617dc15e80610be606d43fe841b04be146400f85f480eb114420e806108ed01ce034805c80d7000c1f285f880d30bfc2c54023830e008a033c05d05ee019c035835500ba019c1cf805305ee01ac0398447045601a2039c05d00d611ac406406b853a0172033c4610b9d01862378053049e093402e84610b9e16a410882150b3e153c0f0807f00ca0a740304065873e02fa030c47300c9017623185c880a711942db40518aa203ba027c3650861010e231835c8083103c045403b880608b201bc38f07b20e8a016c2ff053a062a012c185102608c4221846f1015008e223822b031100861ba8350803b110c21f83d1060617aa005c16f0b7500261fb83fd03860622000c16d003601dc0208807000202ac12b84590172077c131400182da01dc00d8041100e0004005800908de0322004c16d00ee002c004801c801705b429640098176140a000c16d00ee006c020880708b20ebc00e80a300d6010c01f806700c202c4004805100020ca408a80e30016008c0108025070a1a1a012c04f070a18a2010c1ed00ba029c19480210c76013c37140238652038c1d780a303da010c01f80230d16029c01086f280470ca407180a3009a010c01f81ed0702008435e874f06220b1c3cf402186520082005c16d00ee006c00083290082201c058811501c61164028806b008600fc033800b0dd20e043a0802186fa209427b400b82da1d74033800b0dde10a436b400b870a00060b6801b003a01ac3ae80010016031406c874480170084000816d00c21d74005864f0852190a005c021000200dc004816d00360104403801d00ee02c41dd8459014607b402680670016197c3778075057a1e2c07d80ff02021b1436f802d0dd9002e0108001006e05b40308077003a1d7400d8041100e116405883bb00a2002405181ed009a03d4011867b0ce619ac15e82a9001612640c88195004a1992011c0f500ea008c3c582bd01e50086000803702da006c0208807003a) (ReplayFast.packedGroup 5 0xe4400a814e80a7140c00f40438736174a01fc06507d1006e00d8062805f1154021402b8f7a117c02985690a4a149c0154009873e099c004401b803600bc01f80dc80bb0a6402e406f85ea01b622383990269015620685468057119c01580550acd01ae224844b0bad01a6098800280571014015402586f60092033c591046e16e2032c12f0005018638887c50df90166290836109ea06041ac85be80ab0d7c2f3405380a615bc1b3856a80a70da41b585e8809f08d404c85828047021c0f5401d803a008a00fc01f0005007600e8041003f04bc00f404b880210342c9402380460106020804a8087094c3da4041808200741eb84550296013c021405188ca11842dc404f84ae219a025c3dd0b9901160a58436800b10ec2218059013e01140898004806b0cc401a4043803a0e5445b404187c215da002c14f000900f61cc838c8077015411c823f0b0d00e617c8446806b0cb42c0400b83c6002c117402b8baa010c2b6402785fe145a00fc5a9042615da008c1db0b3d003617c81e88007003400183650ac9000e2e583df081200342b28011001e000c2cf823d0422146c2d4852503c6093401d8815003d000e00880030ede003401d8011806a172c20485b7001a1594013802b0006003c1ef8365007211a429985150a4a13f426580110b3e08442d482170aee00f42e48057003f1d4c00f403d81a208940ee85c70482025c147827b0272052c04e85cc8023003c204836508d213f404188230b92089400885c6806b153c2e5800d0aca009c1b28333086100ae00680030056172c20485650652003c1ef803b066a1dbc2e3859f08960d9401a403b8a9e220c10a821b03c216a42bb8455049a01c40958065115500de2288410805b020c281402b801a009c194802b009e172a015c00d0ac9009e01b85b6804b0de40254021873e0ffa00dc05101d90036001800d004a008400d80e7004e1dcc04085cb07be171c3a985c908960d641b7845f05d6149408c84f907e5009600680210006006c07387730b960f7c2e387530b860d8c17085a7005a1722010c003001a006c3b980810ea6172c1ef85c70896117c29284f9004200ac40f80ed0a761722010c5c300420d8c17085a70b91008606b831500420094447402785360c5200dc00d0006157c441400d803a003400d40238b5208442cf400d801a00761ef85ca801b000c042800d085e140c0f5826b088a0c1c194801d0022172c20483a90a2214ac092845e803b09c419d811106e60372006c5cb07be003400dc5cb0812000c44187730102229c01182f70ea6229c2048883003a006c007801f0b9216242928359115d008e44180810ee2))) (q (q (ReplayFast.packedGroup 4 0xf5c0a38029013e004c3af801b003a016401080670a8a06042a6401d8e121a54053870e8037100402a4017800a007c004801508aa1dec0ef802304ba051c05b82ac801301a40044013813e1ecc0094009803e002400a8065005604d2004c01f002a077c107801f03be1154002801b0ef60cbc00a805300f600dc17680090b2a17044628017003a008200dc0850035005600a8002804703741d34015803e00143bd813108aa077c032803d00da016c29f809f0029001600f845500ca0014126807111721904013884a800b007c0ef8023041e008c00f8027000900ae0ef82ff10610016034800480431de403187bc800b007c0ef802308aa0194002802f0269001601a801f0046224400281df08aa0f5c1dd83bf088e0bb4016850300f6096c05b8021000e13dc2aa85c1007616543bc802a806b008c00f81df08aa081c0328263026a11bc452402f872a09741d6402b80c600aa011c01f000a019416a80030046007c0ef8005005e1154032851f029e0aac0248477073202fc1be40238006007c22a81df000a082c02980bb017a020c1038251014607b403281e5026207440c4803f02be00d400e8060800b01a4002801f08aa077c032806f004500160298087003e014c0ef8609003e11540ef8039003e019400240638896174200ac1df00ca) (ReplayFast.packedGroup 3 0x2a003c00300360d641b2836106c61d4c2e180070b89006e0358041001e1d4c00888c30b11005e1b088831086171200ac05f000a06241cb85010af2097c13283f1103a05bc23a828e80270f8c022400784ee0be4445800704e60a3414c829707c615cc1c48570801716cc1e6804f0b5d002622a841d0296010a002c25102920a3a000c01f03be001400a8001041e1154126877b001500060028009002a007c22a800103be097405b85568003007c00a81df041e005400f8027000a002400f8015075e1dec22a81df03da019400b807b010a0ce4197803704ba0bb402e80b704c600cc2e0813500b609cc00082ad0562)) (q (ReplayFast.packedGroup 2 0x14b4002812d000500162968005002e001a002c0070006004c2e684490b12103444180050136028c00a8011001e0c3402081ed0a361ef428e832902ca015c00685a50ee609d414f82e30b8600c41b6802505c20064023804d0716105c20c879e800f010400180070b660f8c0048051009609cc2e1836305c2) (ReplayFast.packedGroup 0 0x42cf88c90002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15017 : (runProg 6 (evenMask 217) (s15017,get4 s15017 0) p15017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u127 := (R (R (R (R (R Z5597 u32 32) u36 36) u63 63) u96 96) u100 100)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u48 := (R (R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100) u112 112)
  have u56 := (R (R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100) u120 120)
  have u60 := (R (R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100) u124 124)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s15017 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1386,(R u62 (R u56 Z2774 56) 62),Z6760⟩,⟨Z479,(R (R (R Z1789 u3 3) u33 33) u36 36),Z3337,Z7166⟩,⟨(R u7 Z723 7),(R Z2157 u58 58),Z3756,Z7635⟩,⟨Z1032,(R u48 Z2461 48),Z5148,Z1032⟩⟩,⟨⟨(R Z268 u5 5),Z1450,(R u127 Z2868 127),Z6897⟩,⟨(R (R Z545 u67 67) u73 73),Z1924,Z3422,Z7244⟩,⟨Z795,Z2236,Z3830,Z7717⟩,⟨Z1129,Z2560,(R (R Z5342 u32 32) u96 96),Z1129⟩⟩,⟨⟨(R u71 Z321 71),Z1553,(R u121 Z2961 121),Z6983⟩,⟨Z579,(R u7 Z1992 7),Z3545,Z7289⟩,⟨(R Z940 u3 3),Z2310,(R (R Z4755 u32 32) u96 96),Z7824⟩,⟨(R u71 Z1169 71),Z2648,Z5562,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u97 (R u65 Z1700 65) 97),(R u62 (R u57 Z3129 57) 62),Z7077⟩,⟨Z654,(R u56 (R u48 Z2044 48) 56),Z3647,Z7456⟩,⟨Z980,(R u62 (R u48 Z2360 48) 62),(R (R Z4924 u32 32) u96 96),Z980⟩,⟨(R u121 Z1268 121),(R u60 (R u56 Z2684 56) 60),(R (R Z5681 u36 36) u100 100),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1390 u92 92),(R u62 (R u56 Z2783 56) 62),Z6837⟩,⟨Z493,(R u97 Z1805 97),Z3357,Z7195⟩,⟨(R u71 Z739 71),(R Z2186 u122 122),Z3763,Z7669⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R u48 Z2477 48) u64 64),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z288,Z1487,(R u56 Z2888 56),Z6902⟩,⟨(R u28 Z552 28),Z1937,Z3430,Z7264⟩,⟨(R u1 Z823 1),Z2242,Z3861,Z7774⟩,⟨(R u7 Z1139 7),(R (R Z2586 u18 18) u58 58),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1579 u63 63),(R u60 (R u57 Z3020 57) 60),Z7014⟩,⟨(R Z593 u92 92),(R u7 Z1997 7),Z3585,Z7332⟩,⟨Z948,Z2332,(R (R Z4786 u32 32) u96 96),Z7839⟩,⟨(R u71 Z1175 71),Z2658,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u97 Z1706 97),(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7120⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3663,Z7469⟩,⟨(R u28 Z990 28),(R u62 Z2367 62),Z5004,(R u28 Z990 28)⟩,⟨(R (R Z1313 u18 18) u58 58),(R (R (R Z2717 u100 100) u120 120) u124 124),Z5713,(R (R Z1313 u18 18) u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R u60 (R u28 Z1398 28) 60),(R u62 Z2790 62),Z6888⟩,⟨(R Z515 u3 3),(R (R Z1893 u5 5) u33 33),Z3375,Z7227⟩,⟨(R u71 Z746 71),Z2198,Z3780,Z7683⟩,⟨Z1076,(R u57 Z2512 57),(R (R Z5243 u32 32) u96 96),Z1076⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1497 u94 94) u125 125),(R u57 Z2938 57),Z6911⟩,⟨(R u28 Z556 28),(R (R Z1975 u110 110) u118 118),Z3472,Z7273⟩,⟨(R u82 Z908 82),(R u60 (R u48 Z2254 48) 60),Z3868,Z7802⟩,⟨(R u7 Z1146 7),Z2619,(R (R Z5435 u32 32) u96 96),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z337 7),(R u127 Z1597 127),(R u127 (R u121 Z3055 121) 127),Z7027⟩,⟨Z609,(R u71 Z2013 71),Z3610,Z7423⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2344 u110 110) u125 125),(R (R Z4827 u32 32) u96 96),Z7850⟩,⟨(R (R Z1230 u96 96) u120 120),Z2663,(R (R Z5608 u32 32) u96 96),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R u97 Z1743 97),(R u128 (R u127 Z3247 127) 128),Z7127⟩,⟨Z705,(R u57 Z2089 57),Z3710,Z7479⟩,⟨Z1002,(R Z2427 u63 63),Z5031,Z1002⟩,⟨(R u28 Z1347 28),Z2740,Z6435,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u60 (R u28 Z1410 28) 60),(R u56 Z2832 56),Z6893⟩,⟨Z526,(R u97 Z1903 97),Z3385,Z7239⟩,⟨Z758,Z2222,Z3821,Z7701⟩,⟨(R u82 Z1103 82),(R u121 (R u97 Z2541 97) 121),(R (R Z5314 u32 32) u96 96),(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z315 7),(R u62 Z1510 62),(R u57 Z2945 57),Z6941⟩,⟨(R u28 Z566 28),(R u7 Z1984 7),Z3503,Z7282⟩,⟨Z917,(R (R Z2291 u112 112) u124 124),Z3876,Z7814⟩,⟨(R u71 Z1161 71),Z2637,(R (R Z5517 u32 32) u96 96),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u97 (R u65 Z1692 65) 97),(R u121 Z3059 121),Z7048⟩,⟨(R (R Z646 u69 69) u73 73),(R u71 Z2021 71),Z3635,Z7440⟩,⟨(R u28 Z975 28),(R u62 (R u48 Z2351 48) 62),(R (R Z4832 u32 32) u96 96),(R u28 Z975 28)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u56 Z2667 56),(R (R Z5628 u32 32) u96 96),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1764 u66 66) u100 100),Z3318,Z7154⟩,⟨(R u7 Z714 7),(R u121 (R u97 Z2117 97) 121),Z3735,Z7485⟩,⟨(R u82 Z1009 82),(R u127 Z2444 127),(R (R Z5116 u32 32) u96 96),(R u82 Z1009 82)⟩,⟨Z1379,(R (R Z2767 u118 118) u125 125),Z6695,Z1379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1387,(R u62 Z2777 62),Z6789⟩,⟨Z482,(R (R Z1790 u3 3) u36 36),Z3351,Z7169⟩,⟨(R u7 Z725 7),(R Z2159 u58 58),Z3759,Z7636⟩,⟨(R Z1046 u5 5),(R u48 Z2463 48),(R (R Z5195 u32 32) u96 96),(R Z1046 u5 5)⟩⟩,⟨⟨(R Z269 u5 5),Z1461,(R Z2874 u120 120),Z6898⟩,⟨Z546,Z1925,Z3425,Z7247⟩,⟨(R (R Z807 u96 96) u112 112),Z2238,Z3854,Z7723⟩,⟨(R u7 Z1132 7),(R Z2581 u58 58),(R (R Z5344 u32 32) u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1574 u32 32),(R u121 Z2962 121),Z6985⟩,⟨Z581,(R u7 Z1993 7),Z3547,Z7299⟩,⟨(R Z941 u3 3),Z2316,(R (R Z4756 u36 36) u100 100),Z7826⟩,⟨(R u71 Z1171 71),Z2649,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u97 (R u65 Z1701 65) 97),(R u62 (R u57 Z3130 57) 62),Z7081⟩,⟨Z657,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3649,Z7464⟩,⟨(R u28 Z987 28),(R u62 (R u48 Z2362 48) 62),(R (R Z4966 u32 32) u96 96),(R u28 Z987 28)⟩,⟨(R u121 Z1274 121),Z2696,(R (R Z5682 u36 36) u100 100),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1391 u92 92),(R u62 (R u56 Z2786 56) 62),Z6884⟩,⟨Z499,(R (R Z1816 u67 67) u100 100),Z3359,Z7197⟩,⟨(R u71 Z740 71),(R (R Z2187 u110 110) u122 122),Z3775,Z7672⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R u48 Z2478 48) u64 64),(R (R Z5237 u32 32) u96 96),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z293,Z1490,(R u56 Z2897 56),Z6906⟩,⟨Z553,Z1957,Z3441,Z7266⟩,⟨(R u82 Z901 82),(R u60 Z2245 60),Z3862,Z7778⟩,⟨(R u7 Z1141 7),(R u82 Z2602 82),(R (R Z5432 u32 32) u96 96),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1591,(R u60 (R u57 Z3021 57) 60),Z7017⟩,⟨(R Z595 u92 92),(R u71 Z2007 71),Z3589,Z7375⟩,⟨Z952,Z2334,(R (R Z4800 u32 32) u96 96),Z7843⟩,⟨Z1182,Z2660,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1712,(R u128 (R u127 Z3243 127) 128),Z7121⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3665,Z7470⟩,⟨(R u82 Z997 82),(R u62 Z2368 62),Z5008,(R u82 Z997 82)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2718 u100 100) u120 120) u124 124),Z5764,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R u60 (R u28 Z1403 28) 60),Z2825,Z6889⟩,⟨(R Z518 u3 3),(R (R Z1894 u5 5) u33 33),Z3376,Z7231⟩,⟨(R u71 Z748 71),Z2207,Z3782,Z7684⟩,⟨Z1078,(R u57 Z2518 57),(R (R Z5254 u36 36) u100 100),Z1078⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1498 u94 94) u125 125),(R u57 Z2939 57),Z6912⟩,⟨(R u28 Z563 28),(R (R Z1976 u110 110) u118 118),Z3498,Z7274⟩,⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R u60 (R u48 Z2261 48) 60),Z3873,Z7806⟩,⟨(R u7 Z1148 7),Z2620,(R (R Z5437 u32 32) u96 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z338 7),(R u127 Z1598 127),(R u127 (R u121 Z3056 121) 127),Z7030⟩,⟨(R Z620 u5 5),(R u71 Z2016 71),Z3611,Z7435⟩,⟨(R Z968 u67 67),(R (R Z2345 u110 110) u125 125),(R (R Z4828 u32 32) u96 96),(R Z968 u67 67)⟩,⟨(R Z1231 u120 120),Z2664,(R (R Z5609 u32 32) u96 96),(R Z1231 u120 120)⟩⟩,⟨⟨Z386,(R u97 Z1744 97),(R u127 Z3256 127),Z7145⟩,⟨(R u7 Z707 7),(R u57 Z2095 57),Z3713,Z7480⟩,⟨Z1003,(R u127 Z2439 127),Z5032,Z1003⟩,⟨(R u28 Z1349 28),Z2741,Z6587,(R u28 Z1349 28)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u60 (R u28 Z1414 28) 60),(R Z2851 u63 63),Z6894⟩,⟨Z529,Z1905,Z3386,Z7240⟩,⟨(R u48 Z771 48),Z2224,Z3823,Z7710⟩,⟨Z1105,(R u121 Z2544 121),Z5318,Z1105⟩⟩,⟨⟨(R u7 Z316 7),(R u62 Z1518 62),(R u121 Z2955 121),Z6943⟩,⟨Z574,(R u7 Z1986 7),Z3505,Z7283⟩,⟨Z924,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3877,Z7815⟩,⟨(R u71 Z1163 71),Z2643,(R (R Z5522 u36 36) u100 100),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u97 (R u65 Z1694 65) 97),(R u121 Z3060 121),Z7052⟩,⟨(R (R Z647 u69 69) u73 73),(R u71 Z2022 71),Z3642,Z7443⟩,⟨Z976,(R u62 Z2354 62),(R (R Z4833 u32 32) u96 96),Z976⟩,⟨Z1235,(R u60 Z2668 60),(R (R Z5655 u36 36) u100 100),Z1235⟩⟩,⟨⟨Z440,Z1765,Z3322,Z7157⟩,⟨(R u7 Z716 7),(R u121 Z2121 121),Z3737,Z7586⟩,⟨(R u82 Z1012 82),(R u127 Z2446 127),(R (R Z5117 u32 32) u96 96),(R u82 Z1012 82)⟩,⟨Z1381,(R (R Z2769 u118 118) u125 125),Z6699,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1388 u92 92),(R u62 Z2780 62),Z6807⟩,⟨Z485,(R (R Z1791 u3 3) u33 33),Z3353,Z7191⟩,⟨(R u71 Z733 71),(R (R Z2183 u110 110) u122 122),Z3760,Z7638⟩,⟨Z1058,(R u48 Z2472 48),(R (R Z5209 u32 32) u96 96),Z1058⟩⟩,⟨⟨(R Z270 u5 5),Z1470,(R u56 Z2884 56),Z6899⟩,⟨Z547,Z1928,Z3427,Z7258⟩,⟨(R (R Z809 u96 96) u112 112),Z2239,Z3859,Z7726⟩,⟨(R u7 Z1135 7),(R (R Z2582 u18 18) u58 58),(R (R Z5346 u32 32) u96 96),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1576 u32 32) u63 63),(R u121 Z2963 121),Z6988⟩,⟨Z587,(R u7 Z1995 7),Z3550,Z7300⟩,⟨(R Z942 u3 3),Z2318,(R (R Z4771 u32 32) u96 96),Z7829⟩,⟨(R u71 Z1172 71),Z2652,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z364 71),(R u97 (R u65 Z1703 65) 97),(R u62 (R u57 Z3131 57) 62),Z7111⟩,⟨Z663,(R (R Z2078 u100 100) u112 112),Z3651,Z7465⟩,⟨(R u28 Z988 28),(R u62 (R u48 Z2364 48) 62),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R u28 Z988 28)⟩,⟨Z1288,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z5693 u36 36) u100 100),Z1288⟩⟩⟩,⟨⟨⟨Z141,(R Z1392 u92 92),(R u62 (R u56 Z2787 56) 62),Z6885⟩,⟨Z503,Z1871,Z3372,Z7198⟩,⟨(R u71 Z742 71),Z2189,Z3776,Z7681⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R u48 Z2480 48) u64 64),(R (R Z5239 u32 32) u96 96),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1495 u94 94) u125 125),(R (R u56 Z2899 56) u64 64),Z6909⟩,⟨(R u28 Z554 28),(R (R Z1971 u110 110) u118 118),Z3469,Z7267⟩,⟨(R u82 Z903 82),(R u60 (R u48 Z2248 48) 60),Z3863,Z7787⟩,⟨(R u7 Z1143 7),(R (R Z2607 u118 118) u122 122),(R (R Z5433 u32 32) u96 96),(R u7 Z1143 7)⟩⟩,⟨⟨Z334,(R u127 Z1592 127),(R u60 (R u57 Z3022 57) 60),Z7018⟩,⟨(R Z598 u92 92),(R u71 Z2010 71),Z3606,Z7379⟩,⟨(R (R Z964 u67 67) u81 81),Z2336,(R (R Z4813 u32 32) u96 96),Z7845⟩,⟨(R Z1203 u32 32),Z2661,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 Z368 71),Z1729,(R u128 (R u127 Z3245 127) 128),Z7123⟩,⟨(R (R Z703 u94 94) u110 110),Z2083,Z3707,Z7471⟩,⟨(R u82 Z999 82),Z2401,Z5013,(R u82 Z999 82)⟩,⟨Z1341,Z2719,Z6031,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R u60 (R u28 Z1404 28) 60),(R u56 Z2826 56),Z6890⟩,⟨(R Z519 u3 3),Z1900,Z3382,Z7234⟩,⟨(R u71 Z749 71),Z2212,Z3786,Z7698⟩,⟨Z1079,(R u121 Z2535 121),Z5264,Z1079⟩⟩,⟨⟨(R u7 Z306 7),(R u62 Z1507 62),(R u57 Z2940 57),Z6916⟩,⟨Z564,Z1977,Z3500,Z7277⟩,⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z2272,Z3874,Z7810⟩,⟨(R u7 Z1149 7),Z2623,(R (R Z5439 u32 32) u96 96),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1600 u96 96),(R u127 (R u121 Z3057 121) 127),Z7033⟩,⟨Z628,(R u71 Z2018 71),Z3613,Z7436⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2346 u110 110) u125 125),(R (R Z4829 u32 32) u96 96),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2665,(R (R Z5613 u32 32) u96 96),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R u97 Z1746 97),(R u127 Z3257 127),Z7151⟩,⟨(R u7 Z710 7),(R u121 Z2112 121),Z3719,Z7482⟩,⟨Z1006,(R u127 Z2441 127),(R (R Z5075 u32 32) u96 96),Z1006⟩,⟨Z1358,Z2761,Z6639,Z1358⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R u28 Z1415 28) u32 32),(R u127 Z2862 127),Z6895⟩,⟨(R (R Z540 u67 67) u73 73),(R u97 Z1914 97),Z3388,Z7241⟩,⟨(R Z779 u32 32),Z2228,Z3827,Z7713⟩,⟨(R u82 Z1114 82),(R u121 (R u97 Z2547 97) 121),(R (R Z5327 u32 32) u96 96),(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u62 Z1519 62),(R u121 Z2956 121),Z6945⟩,⟨Z576,(R u7 Z1987 7),Z3506,Z7284⟩,⟨Z935,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3878,Z7817⟩,⟨(R u71 Z1165 71),Z2645,(R (R Z5524 u36 36) u100 100),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u97 (R u65 Z1695 65) 97),(R u60 (R u28 Z3091 28) 60),Z7074⟩,⟨(R (R Z651 u69 69) u73 73),(R u71 Z2023 71),Z3644,Z7453⟩,⟨(R u28 Z978 28),(R u62 Z2356 62),(R (R Z4834 u32 32) u96 96),(R u28 Z978 28)⟩,⟨(R u57 Z1242 57),(R u60 (R u56 Z2671 56) 60),(R (R Z5663 u36 36) u100 100),(R u57 Z1242 57)⟩⟩,⟨⟨Z461,(R (R (R Z1787 u3 3) u33 33) u36 36),Z3326,Z7158⟩,⟨(R u7 Z719 7),(R u121 (R u97 Z2123 97) 121),Z3739,Z7628⟩,⟨Z1015,(R Z2449 u112 112),(R (R Z5119 u32 32) u96 96),Z1015⟩,⟨Z1384,(R (R Z2770 u118 118) u125 125),Z6713,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z1389 u92 92),(R u62 Z2781 62),Z6816⟩,⟨(R (R Z488 u66 66) u73 73),(R u97 Z1803 97),Z3355,Z7194⟩,⟨(R u71 Z736 71),(R (R Z2185 u110 110) u122 122),Z3762,Z7668⟩,⟨Z1064,(R (R u48 Z2475 48) u64 64),(R (R Z5222 u32 32) u96 96),Z1064⟩⟩,⟨⟨Z287,Z1484,(R u56 Z2885 56),Z6900⟩,⟨Z551,Z1931,Z3428,Z7260⟩,⟨(R (R Z810 u96 96) u112 112),Z2241,Z3860,Z7729⟩,⟨(R u7 Z1137 7),(R (R Z2585 u18 18) u58 58),(R (R Z5348 u32 32) u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1578 u32 32) u63 63),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6991⟩,⟨Z590,(R u7 Z1996 7),Z3566,Z7302⟩,⟨(R Z943 u3 3),Z2320,Z4780,Z7831⟩,⟨(R u71 Z1174 71),Z2657,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u97 (R u65 Z1704 65) 97),(R u62 Z3193 62),Z7119⟩,⟨Z683,(R (R Z2079 u100 100) u120 120),Z3661,Z7466⟩,⟨Z989,(R u62 Z2365 62),Z5002,Z989⟩,⟨(R u28 Z1300 28),(R (R Z2715 u100 100) u120 120),Z5709,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z1393,(R u62 Z2789 62),Z6886⟩,⟨(R Z514 u3 3),Z1879,Z3373,Z7201⟩,⟨(R u71 Z745 71),Z2194,Z3778,Z7682⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2509 57),(R (R Z5241 u32 32) u96 96),(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1496 u94 94) u125 125),(R (R u56 Z2900 56) u64 64),Z6910⟩,⟨Z555,(R Z1973 u118 118),Z3471,Z7271⟩,⟨(R u82 Z905 82),(R u48 Z2249 48),Z3866,Z7793⟩,⟨(R u7 Z1145 7),Z2613,(R (R Z5434 u32 32) u96 96),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z336 7),(R u127 Z1595 127),(R u57 Z3034 57),Z7021⟩,⟨Z599,(R u71 Z2012 71),Z3609,Z7388⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2342 u110 110) u125 125),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),Z7847⟩,⟨(R Z1229 u96 96),Z2662,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R Z1229 u96 96)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1735 u33 33) u36 36),(R u128 (R u127 Z3246 127) 128),Z7124⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2086 57),Z3708,Z7473⟩,⟨(R u82 Z1000 82),(R u48 Z2402 48),Z5017,(R u82 Z1000 82)⟩,⟨(R u28 Z1346 28),Z2735,Z6279,(R u28 Z1346 28)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R u60 (R u28 Z1409 28) 60),(R u56 Z2831 56),Z6892⟩,⟨Z525,(R u97 Z1902 97),Z3384,Z7237⟩,⟨(R u71 Z751 71),Z2220,Z3805,Z7700⟩,⟨Z1080,(R u121 Z2538 121),Z5269,Z1080⟩⟩,⟨⟨(R u7 Z314 7),(R u62 Z1509 62),(R u57 Z2942 57),Z6935⟩,⟨(R u28 Z565 28),(R u7 Z1981 7),Z3501,Z7278⟩,⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R (R (R Z2289 u100 100) u112 112) u124 124),Z3875,Z7812⟩,⟨(R u71 Z1158 71),Z2632,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u97 (R u65 Z1689 65) 97),(R u121 Z3058 121),Z7042⟩,⟨Z635,(R u71 Z2019 71),Z3632,Z7437⟩,⟨Z970,(R Z2347 u125 125),(R (R Z4830 u32 32) u96 96),Z970⟩,⟨(R (R Z1233 u96 96) u120 120),Z2666,(R (R Z5620 u32 32) u96 96),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z1755,(R u127 (R Z3263 u125 125) 127),Z7153⟩,⟨(R u7 Z713 7),(R u121 Z2115 121),Z3733,Z7484⟩,⟨(R u82 Z1008 82),(R u127 Z2443 127),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R u82 Z1008 82)⟩,⟨Z1378,(R (R Z2766 u118 118) u125 125),Z6675,Z1378⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z1447,(R u127 Z2865 127),Z6896⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1921 u69 69),Z3415,Z7243⟩,⟨Z785,Z2233,Z3829,Z7714⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 (R u97 Z2550 97) 121),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 Z1520 62),(R u121 Z2957 121),Z6971⟩,⟨Z577,(R u7 Z1990 7),Z3519,Z7286⟩,⟨(R Z938 u3 3),Z2295,Z3881,Z7823⟩,⟨(R u71 Z1167 71),Z2646,Z5543,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u97 (R u65 Z1698 65) 97),(R (R u60 (R Z3092 u58 58) 60) u64 64),Z7075⟩,⟨Z652,Z2030,Z3645,Z7454⟩,⟨(R u28 Z979 28),(R u62 Z2358 62),(R (R Z4840 u36 36) u100 100),(R u28 Z979 28)⟩,⟨(R u121 Z1265 121),(R u60 (R u56 Z2677 56) 60),(R (R Z5664 u36 36) u100 100),(R u121 Z1265 121)⟩⟩,⟨⟨Z478,(R (R (R Z1788 u3 3) u33 33) u36 36),Z3335,Z7163⟩,⟨(R u7 Z722 7),(R u121 (R u97 Z2126 97) 121),Z3754,Z7634⟩,⟨Z1023,(R u48 Z2459 48),(R (R Z5123 u32 32) u96 96),Z1023⟩,⟨Z1385,(R Z2771 u125 125),Z6749,Z1385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15017 ok15017)
