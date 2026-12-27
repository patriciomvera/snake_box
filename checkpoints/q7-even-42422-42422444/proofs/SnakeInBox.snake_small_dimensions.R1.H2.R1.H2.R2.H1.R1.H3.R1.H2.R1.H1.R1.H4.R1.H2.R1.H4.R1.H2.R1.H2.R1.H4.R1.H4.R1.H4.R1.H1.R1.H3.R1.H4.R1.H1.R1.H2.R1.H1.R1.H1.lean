import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 12885491776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 1026937269984690260) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 7453151215494289850380) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 864785694508711980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495239061920104516) (lf 1103466580496564236) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 6789122479731647971354) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801187861) (lf 9329115208) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7527136373262611120182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1103490771094913056) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 8560262128882793775160) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 864776896805077020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575607) (lf 8634031095177303195712) (lf 12953575607) (lf 12953575607)) (node (lf 12691900403601495457864) (lf 1103500669920936016) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3162395))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 116561923440716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 117655798022230) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 6789149493632830849036) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774704907278172292) (lf 1106016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450159) (lf 6863008549512073887796) (lf 1450159) (lf 1450159)) (node (lf 130305886822541) (lf 1103466581033435156) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974447) (lf 7969786163542802956324) (lf 1974447) (lf 1974447))) (node (node (lf 117110136348821) (lf 125351037239307) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 954863184614424630) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531270608053633044) (lf 1103509463061299236) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 7969930297422576746566) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 954848890963263516) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 8634103152771341254720) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253867210) (lf 936823494652641288) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 14630715482) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259986953) (lf 125352379449440) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 7305604288900155785236) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 963869285364187188) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 864790092555223092) (lf 131953275027628) (lf 131953275027628)) (node (lf 14966989007) (lf 134700912082966) (lf 14966989007) (lf 14966989007)) (node (lf 16175145137) (lf 7969849215037097885734) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563942537) (lf 100066027552796) (lf 14563942537) (lf 14563942537)) (node (lf 1414162721943142426) (lf 7822284280641524072506) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232775720983) (lf 1103483075587145776) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 117654187327560) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393488019486) (lf 7305739390291907379208) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309873))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 810742497369554988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 1103469878763061256) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 8191327227616722354196) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288604689) (lf 1053944574500093963) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 981883681256456244) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1103473178505953306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 7305766438277950718008) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 6863008536317934354460) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058221) (lf 1026922977675739194) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568621101266) (lf 1103496270666399806) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162383)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 981896877006602316) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 8560181037701221892104) (lf 6510223393) (lf 6510223393)) (lf 3309887)))) (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 125357211287616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 8634103163766457532500) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139018789) (lf 8559955859918876213260) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 837755296490422283) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 954857685445673004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301387) (lf 1103475376589717516) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 8560054946807259938842) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537312403) (lf 116557561462868) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 8486367065097252634678) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 1103509462792863776) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 7674737351848366751806) (lf 2023607) (lf 2023607))) (node (node (lf 86322065875085) (lf 918820090991411228) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 8634040102376557953088) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1103509466953613406) (lf 1794139) (lf 1794139)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 1080981566367072342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 15436144742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 7084387492795500675124) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1103475377126588436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925327) (lf 8560262117887677497380) (lf 1925327) (lf 1925327))) (node (node (lf 10256632915856606773254) (lf 128649974775819) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732695606) (lf 963870383869182006) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510330785989) (lf 1103489671985922086) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023615) (lf 8191291228506517274698) (lf 2023615) (lf 2023615))) (node (node (lf 6375612447) (lf 981870488727535644) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 8855491103254022799424) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 7305631303900850290696) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 16107044960) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745221) (lf 1080992560946430048) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243941) (lf 7674566191972782178324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 1026919677798285323) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 1053941275965325364) (lf 3691421747) (lf 3691421747)) (node (lf 1695947) (lf 134701985955862) (lf 1695947) (lf 1695947)) (node (lf 132507057660081) (lf 7969876236634862157862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118757994430600) (lf 126454307012636) (lf 118757994430600) (lf 118757994430600)) (node (lf 855787295844221098) (lf 102261024423994) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 65427317907479) (lf 1103500667773452336) (lf 65427317907479) (lf 65427317907479)) (lf 3318163)) (node (node (lf 53328528777233) (lf 11543511084) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 126450683084872) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 7231979435594699227144) (lf 14967070879) (lf 14967070879)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 7896026213243641315372) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416439491) (lf 1103478674856214536) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 1044926379994693654) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 105562176749632) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1053941275965521972) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595533) (lf 1103489671180615706) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7453367412465659838520) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 7822239228152575868956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1053947873035092032) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 1103496271069052996) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 12013838499) (lf 12214403126) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1080976068271931468) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 8560262102494514708488) (lf 7181492323) (lf 7181492323)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 14227767368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 1053958869091172436) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727093284) (lf 6272586616372495335436) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 80999653353768227677749252) (lf 85771235885084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 963864886311043116) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1103489670241091596) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161575) (lf 6789149504627947126816) (lf 16175161575) (lf 16175161575))) (node (node (lf 10537312389) (lf 116557561659476) (lf 10537312389) (lf 10537312389)) (node (lf 855785096552530086) (lf 100062001168438) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698569875) (lf 1103483074781839396) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 8191246189211708604484) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914654638221) (lf 85769960620060) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292319) (lf 8855419045659984740416) (lf 12819292319) (lf 12819292319)) (node (lf 1558295504352788506) (lf 7674476113383164837896) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 14227865684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 119854821277786) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257891) (lf 7231952416195958210572) (lf 15638257891) (lf 15638257891))) (node (node (lf 385041) (lf 1106040) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 837768494790950964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 1080992568866095278) (lf 7231952430489609371686) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 84023517546408279781031942) (lf 9060679776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 1035927976699232310) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 1103509463195516966) (lf 121510330671253) (lf 121510330671253)) (lf 991345)) (node (node (lf 4228112407) (lf 1080949679992864796) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 981896874993221704) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 7305658325498614562824) (lf 14832804045) (lf 14832804045)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 15301804132) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 1053967665184194660) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 7969786154746709934100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837191354269830) (lf 98964099989515) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3691405347) (lf 918833288083767348) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 134703462531094) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7969786166841337839658) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8855392020763685584954) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103367511405016791359471638) (lf 1103489673193881656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260681)) (node (node (lf 10625756967207516225552) (lf 11543707692) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 125352379449416) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 7305793433487435923464) (lf 53332690018385) (lf 53332690018385)) (lf 3277113))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460059277) (lf 8855274919476792344620) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058124478226456714) (lf 1103490769484300296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 972881979022753814) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570224147) (lf 105562445381696) (lf 5570224147) (lf 5570224147)) (node (lf 1387139475112755220) (lf 1026919679140855860) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16107839694) (lf 1103509462390210586) (lf 16107839694) (lf 16107839694)) (node (lf 2007269) (lf 7453376419664914595896) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 819740902141902876) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935570974) (lf 8412634137495366893632) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332287348809) (lf 1103492972668338246) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943859833552900) (lf 1053954471044661324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 15301640264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1026938369496318038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909316706469) (lf 6789122472035066576908) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 11543863340) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1080958476085887020) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 1103500665357533196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974503) (lf 7674737335355692335136) (lf 1974503) (lf 1974503))) (node (node (lf 14295408773) (lf 119855827910746) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974287311014) (lf 8412634131997808754742) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 1103492970386636836) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007277) (lf 8560226106682844512324) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939732) (lf 954848889352650780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356228129) (lf 1053947873035288640) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 126458199326806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 1080983765390327898) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 8560117989505461846028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 94567328907308) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 864790090944610356) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989323) (lf 1103500665894404116) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 7969822193439333613606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416360585) (lf 128651921129578) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 1026920778652483638) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 1103490771766001706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 925761)) (node (node (lf 12819112095) (lf 1080949680529866780) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 116554675683400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (lf 3522861))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 131957099724906) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1103458883646619656) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7674728321559367811092) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957261) (lf 102263910105146) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 963869282746941492) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 134705073340438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 7305793455477668479024) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008792731) (lf 7084360458003596869660) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 1026922976333529146) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631495) (lf 1103500668310323256) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 12953329821) (lf 116560312827956) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 131949449314376) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8560172030501967134728) (lf 53332689952801) (lf 53332689952801)) (lf 3473723))) (node (node (node (lf 1188989885118226438) (lf 3506553) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130304007577765) (lf 7896071249239915102252) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1103503963624030216) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 936856480001851414) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 9328918600) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1080962874669400116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 1103478676466827296) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7674755362948341383224) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 837755300651417628) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 7896161332227578953792) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769429) (lf 1103509465343000646) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 1351717) (lf 12482838586) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 6789068428839538032652) (lf 15504007363) (lf 15504007363)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 116561118134336) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839618) (lf 1053958868151566420) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 94566053642284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495239061920104460) (lf 1103469879031496716) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 7305631313796454940698) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182836931262867980292) (lf 112159515148364) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1103492970118201376) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 8560289150480558047288) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 8412580074508629049372) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (node (lf 12691900407449987498056) (lf 1103509466014089296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195163))) (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 117661435084876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 1026938370838528086) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 7231889365801174908940) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918820095354028164) (lf 786443) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452199) (lf 7084369478396991160372) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 1103469879568367636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925351) (lf 7453313358275015016484) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957683957892) (lf 125353654517856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 963870382258569270) (lf 66524816023607) (lf 66524816023607)) (node (lf 1531272257522401300) (lf 1103478676869480486) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1810621) (lf 8191291226307494019142) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 8043744272225569259548) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421873) (lf 1026926276210622528) (lf 106115691421873) (lf 106115691421873)) (node (lf 999920078253867162) (lf 972852292208476168) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 15301640288) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 1053968763756265568) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 7674539170375017906196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 98965106982964) (lf 1695883) (lf 1695883)) (node (lf 131954281685166) (lf 954862082686779444) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712335) (lf 134701180551190) (lf 1712335) (lf 1712335)) (node (lf 16174948529) (lf 8560145025396877279270) (lf 16174948529) (lf 16174948529))) (node (node (lf 14564139169) (lf 10469572636) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 7896071256936496496698) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106488855) (lf 1103489672657010736) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 999903581619609754) (lf 11543314476) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5033746499) (lf 117655797940296) (lf 5033746499) (lf 5033746499)) (node (lf 14967070935) (lf 7674674271766769500168) (lf 14967070935) (lf 14967070935)) (lf 3375413))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 8633886968994110799916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410282221763) (lf 1103472077786349576) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638249700) (lf 1044923081459761174) (lf 15638249700) (lf 15638249700))) (node (node (lf 5436088337) (lf 1053944576715079738) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 981883682867068980) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 1103475377529241626) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 7969849224932702535736) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 7084369465202851627036) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058205) (lf 963875879145504832) (lf 12685058205) (lf 12685058205)) (node (lf 1108004270019068102) (lf 1103500668712976446) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211535)) (node (node (lf 2886000675) (lf 12080578612) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1026932871938179148) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1026937271326900308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 882782497342144524) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1663115) (lf 864776899690758172) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 8634031084182186917932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1103478675124649996) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 8560117997202043240474) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925139) (lf 1026937269984591883) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1103473179177041956) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 8560262132181328658494) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 954848888547246108) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325103) (lf 8855401031261475225664) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (lf 3440925))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 131955086458956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575865442438) (lf 1026940568519573594) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273252903) (lf 7969759128750899150860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 15435874315) (lf 139275) (lf 139275)) (node (lf 1433767) (lf 837768493180338228) (lf 1433767) (lf 1433767)) (node (lf 8707854107422429315212) (lf 1103478675661520916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925295) (lf 6789167522324991524902) (lf 1925295) (lf 1925295))) (node (node (lf 10256777031044682629126) (lf 128652189450336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 981884780768084022) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 1103490771497566246) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577716415) (lf 8560262142076933308496) (lf 16577716415) (lf 16577716415))) (node (node (lf 2080595991) (lf 1026906483659112476) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 1053947873974894656) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 7674566185375712411656) (lf 14832853205) (lf 14832853205)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 983136) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 128650914381920) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 1053941275965161483) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 98964100153396) (lf 3959857203) (lf 3959857203)) (node (lf 14966972615) (lf 134702522892310) (lf 14966972615) (lf 14966972615)) (node (lf 132506789224625) (lf 7674737338654227218470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118759605141652) (lf 10469965852) (lf 118759605141652) (lf 118759605141652)) (node (lf 855787295844221082) (lf 102262635036730) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 65426780905495) (lf 1103503966308384816) (lf 65426780905495) (lf 65426780905495)) (lf 3178761)) (node (node (lf 53330676293661) (lf 126455380754476) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 128649974775880) (lf 15235326147) (lf 15235326147)) (node (lf 14967038159) (lf 7305766411889671651336) (lf 14967038159) (lf 14967038159)) (lf 3506485))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 819749696624312364) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 1103483072902791176) (lf 129207314800843) (lf 129207314800843)) (node (lf 199018786078794) (lf 891813885987192854) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1812111379) (lf 105562445185088) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869924) (lf 1080962874132398132) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027440332) (lf 1103490770692259866) (lf 14027440332) (lf 14027440332)) (node (lf 1859763) (lf 7674728341350577111096) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 819740900531290140) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1080969471201968192) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348821) (lf 1103500669115629636) (lf 53332287348821) (lf 53332287348821)) (lf 3178773)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 112158239883340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 666609712141336588) (lf 6913024035) (lf 6913024035)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 14362001480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687883331) (lf 1080980466855444564) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474425541) (lf 6789095450437302304780) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81000833945388945089052676) (lf 1053928081825431563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 981879283209945132) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 1103490769752735756) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974507) (lf 8560118000500578123808) (lf 1974507) (lf 1974507))) (node (node (lf 12147990677) (lf 117656804655190) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 1026920777310076982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8043744303020015894674) (lf 1103486373316771876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8120901689) (lf 8560181070686570725444) (lf 8120901689) (lf 8120901689))) (node (node (lf 121506840682637) (lf 8633995046589074866204) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 981890279936835648) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610379350219) (lf 5682263782215928414216) (lf 122610379350219) (lf 122610379350219)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 125358553464916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1026940569861783642) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7453313345080875483148) (lf 16577798375) (lf 16577798375))) (node (node (lf 647185) (lf 983051) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 7527136372163099492404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 7305739406784581795878) (lf 1974385) (lf 1974385))) (node (node (lf 10805747849) (lf 9329115232) (lf 10805747849) (lf 10805747849)) (node (lf 105565532897460) (lf 1053942375477149750) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834406084) (lf 1103478677137915946) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991329)) (node (node (lf 6375596055) (lf 85769960816668) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118384) (lf 112156629106760) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 128658296356966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 1080989262948466788) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 8560117993903508357140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 98965375615028) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 7896161325630509187124) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 134703730999318) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 8560118005998136262698) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 774704904257503260) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 954865383637680186) (lf 12953559227) (lf 12953559227)) (node (lf 119311441748167) (lf 1103490772705525816) (lf 119311441748167) (lf 119311441748167)) (lf 3293449)) (node (node (lf 10805829789) (lf 100067638165556) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 1080990361923141704) (lf 14161633475) (lf 14161633475)) (node (lf 6510338137) (lf 7674728314962298044424) (lf 6510338137) (lf 6510338137)) (lf 3309881))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 837764096744439852) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058123378647646346) (lf 1103492968507588616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 1044939574134423574) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403094675) (lf 112159514787912) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8634112153373526245428) (lf 99517816152213) (lf 99517816152213)) (node (lf 16107839692) (lf 1103472079396962336) (lf 16107839692) (lf 16107839692)) (node (lf 2007253) (lf 7674737348549831868472) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 7084387479601361141788) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 8633995066380284166208) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769431) (lf 1103496271203270726) (lf 66526963769431) (lf 66526963769431)) (lf 3326229)) (node (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 1080976068808933452) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 15435874376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768226848774) (lf 1035945568885276758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 7305631306099873546252) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479093893) (lf 12080734260) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 94566053838892) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 1103503963892465676) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175128783) (lf 8560262115688654241824) (lf 16175128783) (lf 16175128783))) (node (node (lf 14295670933) (lf 119855828107354) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161190) (lf 918834387595395126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972254741) (lf 1103496268921569316) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 8560262135479863541828) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939724) (lf 8412670146501176623132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 1080969471202164800) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 7674512142180183867400) (lf 122610245066907) (lf 122610245066907)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 14362280022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 1035953265466703968) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 7674737324360576057356) (lf 15504007367) (lf 15504007367))) (node (node (lf 647215) (lf 94567329103916) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 8412580087702768582708) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 1103503964429336596) (lf 6375989319) (lf 6375989319)) (node (lf 7583965233) (lf 8191183122324250886182) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563844233) (lf 128652189565034) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371814629418) (lf 1035927977907241014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002018649834291348) (lf 1103496269324222506) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 794689)) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 1026937269984591944) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 15704457322) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1103463281693196296) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196222757368004680) (lf 7969876226739257507860) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2214731785) (lf 954865381221548043) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8412679166894570913844) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 134705744510998) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7674728336952530599984) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 7822230220953321111580) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 1053944574500405306) (lf 12953559221) (lf 12953559221)) (node (lf 135804653068487) (lf 1103503966845255736) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 105563922088092) (lf 117659824472116) (lf 105563922088092) (lf 105563922088092)) (node (lf 55530236715075) (lf 954875277631717452) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338081) (lf 7674737322161552801800) (lf 6510338081) (lf 6510338081)) (lf 3522875))) (node (node (node (lf 9195012228) (lf 3539321) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577741) (lf 864785692898099244) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 1103509461182251016) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 936857579513495574) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161240211) (lf 126452897726536) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 7822257256844736544822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1103483074513403936) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8560199078488010473528) (lf 8121147479) (lf 8121147479))) (node (node (lf 10477894764999764770828) (lf 7527136358968959959068) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405471) (lf 954868680561950784) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426865737) (lf 1103496271471706186) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 55528894275619) (lf 12483035194) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 963886876543598676) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 117660629778496) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 1080980466318442580) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139264581) (lf 7969660049559096819724) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1155211) (lf 1105931) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495237412451287052) (lf 1103472078054785036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 7674566195271317061658) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981046450943836164) (lf 963886877550231636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638441930791) (lf 7896071254737473241142) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 1103496268653133856) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 7305793463174249873470) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 8633941003393546321948) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 954868682172563520) (lf 12953575583) (lf 12953575583)) (node (lf 14564384981) (lf 1103503968992739416) (lf 14564384981) (lf 14564384981)) (lf 3244315))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 13690994764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 963883583311200390) (lf 1035945570093285462) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074083391570215076) (lf 7305676342096147333132) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 1138784) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226795) (lf 819754094670823476) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 1103472078591655956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772475599) (lf 8560118002699601379364) (lf 15772475599) (lf 15772475599))) (node (node (lf 47832446984211) (lf 126452897726560) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524816023605) (lf 8412679167994082541622) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530437) (lf 1103483074916057126) (lf 119311307530437) (lf 119311307530437)) (node (lf 134156258083004) (lf 8560226107782356140102) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214846487) (lf 963856088607408156) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 8634112159970596012096) (lf 106115691421857) (lf 106115691421857)) (node (lf 999920078253801626) (lf 5903651732698609958920) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 15435874400) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874309) (lf 1080990361923141728) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 6789122476433113088020) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302663) (lf 98962489376779) (lf 1302663) (lf 1302663)) (node (lf 131954281685164) (lf 98962489540660) (lf 131954281685164) (lf 131954281685164)) (node (lf 13893198023) (lf 134701314785302) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856721) (lf 7305793449980110340134) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139145) (lf 117658213859356) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276715) (lf 864793389479493690) (lf 105015911276715) (lf 105015911276715)) (node (lf 47834326425623) (lf 1103490772168654896) (lf 47834326425623) (lf 47834326425623)) (lf 3260675)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 119854821228616) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 7969822176946659196936) (lf 122610245099679) (lf 122610245099679)) (lf 3391797))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 8855247897879028072492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206375243971) (lf 1103473177297993736) (lf 129206375243971) (lf 129206375243971)) (node (lf 16108036326) (lf 828753594659684374) (lf 16108036326) (lf 16108036326))) (node (node (lf 5436219409) (lf 102263910498362) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 1026919677798645812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1103483074110750746) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 8560145035292481929272) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 819740898920677404) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 105559559307328) (lf 12684992669) (lf 12684992669)) (node (lf 1108007568621101254) (lf 1103509464806129726) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3244303)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1035940071327137868) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 12885884992) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 8634112170965712289876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339044) (lf 909804095509020684) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155085) (lf 85771235688476) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 954857687056285740) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1103483073171226636) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 8560262112390119358490) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 1053958868151468043) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 864791192066850870) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1103475378200330276) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7674737355146901635140) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 85768350007324) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 963875881427320896) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224275530) (lf 5682227753418909384712) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473693))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 13691191372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 1053962166686449754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238713586335814) (lf 7674638245168773726220) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 139271) (lf 15436177510) (lf 139271) (lf 139271)) (node (lf 1564847) (lf 8486340042399976734772) (lf 1564847) (lf 1564847)) (node (lf 8707854109071898083468) (lf 1103483073708097556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892559) (lf 6789194543922755797030) (lf 1892559) (lf 1892559))) (node (node (lf 10256777044238822162438) (lf 131950455947360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 981884782378696758) (lf 12416639157) (lf 12416639157)) (node (lf 121510599237829) (lf 1103496269055787046) (lf 121510599237829) (lf 121510599237829)) (node (lf 1827007) (lf 8560289168072744091736) (lf 1827007) (lf 1827007))) (node (node (lf 4228112411) (lf 1035913683048071196) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 1080969471739166784) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853197) (lf 6789149491433807593480) (lf 14832853197) (lf 14832853197)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 126459138850916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 131949449314400) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 6789149498030877360148) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 98964099989511) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 918833286473154612) (lf 3557187619) (lf 3557187619)) (node (lf 1695943) (lf 134702925594646) (lf 1695943) (lf 1695943)) (node (lf 1085497268139327664) (lf 7969930279830390702118) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118759605043336) (lf 7084324429206577840156) (lf 118759605043336) (lf 118759605043336)) (node (lf 855787295844155546) (lf 918836586618650682) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103367511432038939215151174) (lf 1103509463866605616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 10625612834976808796176) (lf 128654404042796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 131948912312392) (lf 13624729795) (lf 13624729795)) (node (lf 14967038111) (lf 7674701293364533772296) (lf 14967038111) (lf 14967038111)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 8412535047308448284716) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1103486371437723656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 199018786078762) (lf 972878680487821334) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1812127763) (lf 105562176946240) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869908) (lf 98964100350004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 131955422773452) (lf 1103496268250480666) (lf 131955422773452) (lf 131955422773452)) (node (lf 1728691) (lf 7969876246530466807864) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 8486322014807327686684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 105561169920064) (lf 34638576148527) (lf 34638576148527)) (node (lf 48934106603593) (lf 1103503967650562116) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1026932873280389196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459491) (lf 5682263784414951669772) (lf 7181459491) (lf 7181459491)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 14630469704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 981902372954128470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425509) (lf 7305604284502109274124) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 81000834017446539126980612) (lf 85770967646236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 981879284820557868) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1103492968776024076) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175161551) (lf 7305793446681575456800) (lf 16175161551) (lf 16175161551))) (node (node (lf 14295474325) (lf 117657073090646) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311026) (lf 100063611781174) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 7969930296323065118788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6936696433977169445004) (lf 7896161312436369653788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 1026926274868412480) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 5903624711100845686792) (lf 122610379350171) (lf 122610379350171)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 14228062292) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1035947769116541018) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 7674674273965792755724) (lf 15638257863) (lf 15638257863))) (node (node (lf 385035) (lf 1138808) (lf 385035) (lf 385035)) (node (lf 11216124835161333678096) (lf 7822284277342989189172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 1103492969312894996) (lf 6376005711) (lf 6376005711)) (node (lf 7584161873) (lf 7453313359374526644262) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416458901) (lf 125353386246244) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 1080963973644025910) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 1103483075184492586) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991297)) (node (node (lf 6375858207) (lf 8634103132980131954716) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118368) (lf 112158239719496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14832738461) (lf 7969741112153366380552) (lf 14832738461) (lf 14832738461)) (lf 3440941))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 131956831289446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745161) (lf 1053968764695822438) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 7969849205141493235732) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 100064618610742) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 954862083492184116) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395977) (lf 134704133701654) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 8560262121186212380714) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107381) (lf 963872581281824826) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881991) (lf 1103492971728814136) (lf 122610110881991) (lf 122610110881991)) (lf 3326217)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 126451891093576) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7969876220142187741192) (lf 53332690018337) (lf 53332690018337)) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 7527136367765052981292) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478159274122) (lf 1103496267042521096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772442827) (lf 891820483057057814) (lf 15772442827) (lf 15772442827))) (node (node (lf 12013707411) (lf 119856096297032) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1035926878395613236) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 1103473178908606496) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 8191246182614638837816) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 837755299040804892) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 8855355995265201438784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882121) (lf 1103500669249847366) (lf 66526426882121) (lf 66526426882121)) (lf 3162391)) (node (node (lf 15235113123) (lf 12214796342) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 963886874932985940) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 16107044936) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1053959967663194198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 7674566187574735667212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 12214919222) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1026915281094344748) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301325) (lf 1103509461450686476) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175128751) (lf 6789149506826970382372) (lf 16175128751) (lf 16175128751))) (node (node (lf 99516339626117) (lf 119856096542810) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 954863183003811894) (lf 1515577) (lf 1515577)) (node (lf 1531272257522516036) (lf 1103500666968145956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 7674755370644922777670) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 8486457122796149047324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592289) (lf 105561170116672) (lf 4362592289) (lf 4362592289)) (node (lf 122610245001371) (lf 882780298318888968) (lf 122610245001371) (lf 122610245001371)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 14630518874) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745223) (lf 1053967664244621408) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 8560262104693537964044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 837768490630152203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 8633941016587685855284) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448523) (lf 1103509461987557396) (lf 14027448523) (lf 14027448523)) (node (lf 16175177905) (lf 8560118003799113007142) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139157) (lf 94568469331996) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629402) (lf 1053942376416755766) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 1103500667370799146) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1035944469373550664) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 7674638242969750470664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3506539) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 16107110512) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 134699301388296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404901) (lf 7674737328758622568468) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473609) (lf 102261024309259) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8855401024664405458996) (lf 12282388643) (lf 12282388643)) (node (lf 53331750363153) (lf 1103469879971020826) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 7674737344151785357360) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 810733701276532764) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 1080966172667281466) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061571270) (lf 1103509464403476536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685)) (node (node (lf 1335331) (lf 12080382004) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 8634031101774372962380) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510288977) (lf 7969885227341442498568) (lf 6510288977) (lf 6510288977)) (lf 3244351))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 8412580083304722071596) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 936859778536783894) (lf 16175177963) (lf 16175177963))) (node (node (lf 945853788618653843) (lf 128652189450312) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002839869819446395028) (lf 837769592691966006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586627) (lf 1103486373048336416) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 7969930289725995352120) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279039888305635348) (lf 7822284264148849655836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575611) (lf 8412670166292385923136) (lf 12953575611) (lf 12953575611)) (node (lf 66526963769417) (lf 1103500669518282826) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 981901273442500692) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 7231790286609372577804) (lf 15772442819) (lf 15772442819)) (lf 3408201))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 12885688384) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 116556286394452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139264549) (lf 8191020978444014092300) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1269899) (lf 810733698323546123) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 918828890037256236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 1103473177566429196) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 6789149501329412243482) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981059645083369476) (lf 116557293027412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638441930775) (lf 864791190456238134) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 1103500666699710496) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 7674728344649111994430) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682651) (lf 864776898415689756) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911309471) (lf 963875879816708160) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564376788) (lf 1103509466550960216) (lf 14564376788) (lf 14564376788)) (lf 3277083))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1053959968602800214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041038983332) (lf 7453250294686092181516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453707914) (lf 15301959780) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433771) (lf 819754096281436212) (lf 1433771) (lf 1433771)) (node (lf 8707800064226900869260) (lf 1103473178103300116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772475567) (lf 8560226089090658467876) (lf 15772475567) (lf 15772475567))) (node (node (lf 47832447049751) (lf 128651921014880) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331252) (lf 8486466144289054965814) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311307530389) (lf 1103486373450989606) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023647) (lf 8560262136579375169606) (lf 2023647) (lf 2023647))) (node (node (lf 4228128799) (lf 963856090218020892) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 1035933475465379904) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 7231844327605877866504) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 15704342624) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 126451891093600) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7305631310497920057364) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 98965375418420) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1035926877187407924) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 134701583253526) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856689) (lf 7674728331454972461094) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101165808386184) (lf 10469769244) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015911211163) (lf 864793391090106426) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 1103496269726875696) (lf 52232641372183) (lf 52232641372183)) (lf 3285391)) (node (node (lf 53328528793629) (lf 117659287601196) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 125351037239368) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 8560117987306438590472) (lf 14967070927) (lf 14967070927)) (lf 3424565))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 810742498980167724) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 1103475376321282056) (lf 129207314784459) (lf 129207314784459)) (node (lf 16108036324) (lf 972868784883023894) (lf 16108036324) (lf 16108036324))) (node (node (lf 1204243) (lf 963875882433953856) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1035926877187604532) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1103486372645683226) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023603) (lf 7305793459875714990136) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 7527091322972686172188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084401006900703232156) (lf 1026926274868215872) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108007568553951430) (lf 1103490773510832196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260687)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1053954470105055308) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8560226073697495678984) (lf 7181475939) (lf 7181475939)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 13690830920) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1035944470581657684) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 936825693675896844) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217805837) (lf 963856091224653852) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 963864884700430380) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871749) (lf 1103486371706159116) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 8560027928508030550048) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 116557293224020) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 954863182198407222) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 7969885260326791331908) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 1035913683047874588) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 981890278326222912) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275482) (lf 5903588682303826657288) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 117661971955796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1080983764853325914) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238713586335782) (lf 7969786150348663422988) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 253969) (lf 16107266160) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8855274923874838855732) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1103486372243030036) (lf 1695823) (lf 1695823)) (node (lf 1892527) (lf 7010591501604692099110) (lf 1892527) (lf 1892527))) (node (node (lf 10256777044239291965446) (lf 131950724382816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1026920777310273590) (lf 12953526455) (lf 12953526455)) (node (lf 119311307415701) (lf 1103500667102363686) (lf 119311307415701) (lf 119311307415701)) (lf 16510599358)) (node (node (lf 6375596059) (lf 1053928081825988636) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 954875276826345544) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832853149) (lf 7231871349203642138632) (lf 14832853149) (lf 14832853149)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 131956697071716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1035953266674679908) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 7969741118750436147220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 98965107179572) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8633995059783214399540) (lf 3959873587) (lf 3959873587)) (node (lf 1827023) (lf 134703328296982) (lf 1827023) (lf 1827023)) (node (lf 974947) (lf 8560262118987189125158) (lf 974947) (lf 974947))) (node (node (lf 118759605141640) (lf 7527046286976412385308) (lf 118759605141640) (lf 118759605141640)) (node (lf 846779546229620890) (lf 954865382027067450) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103367511432038939215151126) (lf 1103486374658949176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 10625756950164884652048) (lf 131952938975276) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 8053850184) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 7969849198544423469064) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227961))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 819749698234925100) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 1103489669972656136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 199018785882154) (lf 1044936275599491094) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 3422740499) (lf 105561169854475) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 8634103146174271488052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 131955422773452) (lf 1103500666297057306) (lf 131955422773452) (lf 131955422773452)) (node (lf 1108019663920054450) (lf 8560172056890246201400) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 8633895967397272535068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 918839883542921280) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426882133) (lf 1103509465208782916) (lf 66526426882133) (lf 66526426882133)) (lf 3227925)) (node (node (lf 12013854883) (lf 12214599734) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 1035940072535146572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 786504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 981902374564741206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 7674539165976971395084) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 81000834017453136196747268) (lf 85771236081692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 1053936877919010860) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301381) (lf 1103496267310956556) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175161519) (lf 7674728328156437577760) (lf 16175161519) (lf 16175161519))) (node (node (lf 12147925125) (lf 117656804851798) (lf 12147925125) (lf 12147925125)) (node (lf 1107986675685277862) (lf 918834385984782390) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48933972369477) (lf 1103490771363348516) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543862660726840) (lf 8191291225207982391364) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8117288054694580748428) (lf 8043735265026314502172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356228145) (lf 1035933474257371200) (lf 35738356228145) (lf 35738356228145)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 14362083414) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 1053962167626055770) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 8191183108030599725068) (lf 15638257831) (lf 15638257831))) (node (node (lf 385055) (lf 94567328710700) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 7896071253637961613364) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302214727) (lf 1103496267847827476) (lf 5302214727) (lf 5302214727)) (node (lf 7584161841) (lf 7674674288259443916838) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563942549) (lf 125353654681700) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115755) (lf 100063611977782) (lf 34638576115755) (lf 34638576115755)) (node (lf 9002984002601856041108) (lf 1103489672254357546) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 925793)) (node (node (lf 10805829787) (lf 8634112140179386712092) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305052832) (lf 963886874261880904) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 995415378645057692) (lf 7969759126551875895304) (lf 995415378645057692) (lf 995415378645057692)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3359083) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 15436021862) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 1080992561483350122) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 7305793440084505690132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 100064618807350) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 954862085102796852) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 134704670638102) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8560118009296671146032) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 774704905868115996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 963872582892437562) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415303) (lf 1103496270263746616) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 12953329823) (lf 12080185396) (lf 12953329823) (lf 12953329823)) (node (lf 8338874188302428700867) (lf 128650914381896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 8191237149027105013768) (lf 6510338129) (lf 6510338129)) (lf 3440955))) (node (node (node (lf 1188989884648439812) (lf 3473785) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1103500665089097736) (lf 1679437) (lf 1679437)) (node (lf 15772442795) (lf 909834881834975254) (lf 15772442795) (lf 15772442795))) (node (node (lf 14161191059) (lf 9060483144) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1053941276905127988) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1103475377931894816) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8560181064089500958776) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 8855274910680699322396) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 918839885153534016) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287332425) (lf 1103503967784779846) (lf 53332287332425) (lf 53332287332425)) (lf 3211543)) (node (node (lf 8338730055520019054755) (lf 105565599039546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8412679184486756958292) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 983112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486173379) (lf 1080981565830070358) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 7969732107153134878732) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552966797) (lf 12886040640) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1053936878858616876) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323533) (lf 134700106694676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974479) (lf 7969759141945038684196) (lf 1974479) (lf 1974479))) (node (node (lf 117108525670533) (lf 125353386082400) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 8634031089679745056822) (lf 35737953558581) (lf 35737953558581)) (node (lf 1531272257522515988) (lf 1103503965503078436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 8191264204709729747014) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615890572) (lf 8634031075386093895708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737953509409) (lf 8486529200181396406336) (lf 35737953509409) (lf 35737953509409)) (node (lf 120410684874907) (lf 891787497707847688) (lf 120410684874907) (lf 120410684874907)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 1080989262411497568) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 6789095454835348815892) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302667) (lf 864790088797028363) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 8855301945472603127860) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027448519) (lf 134700509380630) (lf 14027448519) (lf 14027448519)) (node (lf 16175145169) (lf 7305766428382346068006) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416458889) (lf 98966515908636) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814563866) (lf 1080963974181027894) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232775721031) (lf 1103509463463952426) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 116556286296136) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 7231952413996934955016) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1103466580228128776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 7969885233938512265236) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5435957257) (lf 102263910301754) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 963869284357554228) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 1103472078994309146) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 8560262124484747264048) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 810733702887145500) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 102262635233338) (lf 12953559197) (lf 12953559197)) (node (lf 999917878962176198) (lf 1103490773108179006) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326221)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 954875279242330188) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 8191246156226359771144) (lf 53332287299617) (lf 53332287299617)) (lf 3277119))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 8633941012189639344172) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 134699569823756) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 1044953867785797654) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220629) (lf 9060679752) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 837769594302578742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 1103489671583268896) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 8560226100085774745656) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635340) (lf 7896071240443822080028) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372703) (lf 8486457142587358347328) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691792317210438565960) (lf 1103509465611436106) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326231)) (node (node (lf 10773132750418740527108) (lf 12483231802) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 981901275053113428) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7305577262904345001996) (lf 15772442787) (lf 15772442787)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p33330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a481181cca1131a3c2515087809a3d42814c1ad00ca0c2c814442d80da10b23d8c35706991e1e3d88786a08b3ffc3f0c83d0fc11e9e06e87a69f930a6403281ad208a1e8c7e450858e460eca841c3090f4d1e8e3d1886f0fb91e0643e8780825303a409450818062102a83fc087037e41d283ec73903a141ee26790628ecf079410a42518112094205ec767017941e6012801f00f541de25f80d0a0eb1304068477190c21dc2839c39b039941c63f8874aa0df0184038506d90ce21422ebc5d709c941ae81181d0a0d30184834407980c201e2834c74b00f13fb67f680bca0cf0a547e450658fe6200e43f88029fdf022414d80d088e3022c23847f580c241923b2c0bd1fde04aa3b0c0bd0ec21d9443e886f0e961fd4832c0730012105223ac08b08e9418e035829d01a1418622384dea0bb06b403f905ca0bf0c2c3d3505d81da0c2c806505b8072025282cc74f0f5d415625880610786415282bc06120ab10ec20b505390221382828c0610255413e1b581cca09b1d3c409504b8ec202f210dc21b0441219e44088670db1412636582c2a08f018401e8070a08b0ce41b750438e9e1efa820cfc700f140fe06d82910f4d40f6030803f089a01ca81dc39b05693f5e2ec84e48f4f01847ff883d0f4e087c00880071fad3ffe03087530efa3ffa7f6cfed04491f7e43087de9fb702f47ed81d0a0731de43c24763802e02f43b187408fd721bc3f5503783ce0a1a7aec6c11eb91fee3f187faa06b1b041614fb79f6e4052137c05704de40ce0f382109fbf0ce405e8fdf02a93d6e05e84e51eb61d82818c03b00c2036c0b980730eda040a817d00f039940b603080d3012201cc815c74f0eb540a6076812884730ce411c502789f616ec2c74fc380d63f0a812c0810471408e3bc87968f6321843d85021902e1f8c3af501f84ee0afa804c08504ee402280ec29d04551dee05e877b00e53f0e14e8fc2a0371de43d747698ed202f240dc8811035406616582eca02f0b2c19e501585960baa3b6c76d10fe1d32809c4c301a11eb605e87630f591eae43e87aaa02321bc3d1500f8f2e1d3e437874e9fc701947f1500d80c602f47f781308fab220c3ea475990fe1d62805c60d1f9b1b647e68842a013015c050500790fe1eb27f6cfed0f45400603290008f3f068c0ba80bd01261d8443e87568e93035c12f82b28e7f021402680a080eb1e7c3d3873f0e921d2c3fc80749fd71d9405e40759fd601d2802c86f0fe9400e3d3883d0ff140060f182208e8f018c3a34fff80e200140944ffd80a23d427fdc09105623fe63ac887f0f793fde03181289feb022c7f9c4bd01a13fc67f780bc8e8f1d1c05e477990de1de27f7c7791fdb21bc3b247478e8e1d9a3e0c7490f813fae00484168eeb21f43ba4fe980c600f406d8fe780e23f1e05e877b9f8e1d2a3a3c7470ef604a27e9cfd30f3d3f960d581289fc700ec0384fe190fa1e7a3c1c87f0f051fc643e87f09fbf1e0c3b1c87f0ec53f763c981ce9fb73f1c3c9416b810e05aa7ecc77b10c21e927ebc12900e23f563ba8fd390fa1d2a7e8c7951f9f21fc3b64fcd910621927b7c08b1edd1e6e3cd81e105d2011c0ff4fcb8e921e9a10dc7a7017a1d243b442138426007c10d4fc983c6087a3ddc2b1017a1eec7e3c87d0ec13f1603582a91f8707941154fc180d60aa40f2822c9f7f008401982109f7b014c7a8416f810e05ba7ddc70f065e0b7418a4faf9f5e1f520f8c1ef03e21bba7dcc15302f93ede43987c591021f127dac6f51f69153637f84110a993ed616982fa9f6707ac01a4fb18de614042c285b3022a14d27d7c8830f853eb637982d502360bea434c8690db1207643a881c906720cc44187889f5720647d4c88310653e9e2c78fa58db220d443a8868904b206444188249f470d2c1a682e1049d180630086ee8f171e2c3e3c8750f8d3e861db8f9f857603427cec4fb0b1d180601780310c013e6e0fa82a7049d3e661af87249f2f0a8c1274f958b621a2c1fd84a289ff13e427f83eb002e1f9c43e873c9f2715b427b851c9f23007401884049f1f07a40f3834e9f1b0d2c1a78f8b8112079c152824e9f130df41a54f59879a3d627c3c08b098a0f3423a4f859f0a378c21c8ddc9f0b3df46f3843d1bb53e0e1ab834e9f031c1c2b14f7f86ba1c927bec44f086e37827b9cf631ee6158a7bdc06d084e1c2c21240018012001400084b3086e150c20a812b1ef31fdc7bbc8610ef53dd61aa82d505f13dce3838f6283d707a40f586ee8abf1c2c2af806d098a109a7b8c06d098a10927b7c4c708e93db636682a11ed7133c0684f6981ee144a7b3c6e30dd215827b2c4c11ec706ec2e7483b90fa20ea5a3ca8106ae2d1a7b0c4c109e13d7e06581da9ebb0ec41614f5b90fa20427acc08b098a11b22b2c5650dca157a7a6c08b078e3d327abc4bf1eab01b41e284269ea712fc2784f5180d201ea7a7c069097e109a7a6c487097a11b27a5c4bf08493d26107820700693d1e34786df1e8b16d41b287249e8716d43924251854e0942422c88110893d0622d85909e7f190479c4f3d81f605a25fccbf9180a15bc60f4bf98ae615e45fc4f3b8a0a141c01a4f3983da0a8c1194f378b763cd627d858c9e5f15c426a8f2e96c72d8c2b9857516c92d8e5b1857d170d3cce5c68b9d0ae22db2798c4d709b62faa797c41108ad) (ReplayFast.packedGroup 6 0x454e09e8198a2a3091c1a4514f901a20da8a6c2cb0681452e0f3824ea293020c0409144a28f01fc03e81cb02fd45162f38670a28713e42c8514180ca1fe48028fcb1fd60034110513f810a034289ec01d042144ee2d685a6a0db0f14212462fa0da18ba3cac1cd0f2a024289cc05901450bde17b805b042d38b606f80d301ba38b289bc3c30882449a89ac1bb20e944ce020806301aa44bc09491318eea1d5a897c179012144b637a86f1042d44ae01f80dd089a01ca894c03f086a449e20b9125a0e201ca891c04d0145448615086c309861ac288fc5090b413cf62cd8f3ca23b0c1c7fb511b81221e540e7511981f20b540b3511783620c2c7fb511581e606dc0c18166a227084c1b191118426085416b82faa21f0364022847f0129434633f90d09e5315040984f1f807205d40494f1d9e3e12d425d8f1c9e3f3ca42598f1ea21b1b0c161510b8b661c92884c3d1079e1bba7efc081052e3f7a883c4410c5601dc7e98220a20b0c2c8148fd9043d0ebe1d78724a207077c8238fd3043d440616982f8a1ff4244130404781d6011a162c2c5075b0eb439250fd8072111c23f807321f740ac0494fdd8eea3f7287cc01b1ea143de2f8861ea1eb013c7a850f38fc20dd2878c2a10d820b02877c1d701a10dce19c83729f930c147e450ed878a18d421346c98d921c9285ec0d3217943ae36584f0a1d30ce40d6815486f70dec06850e7853e43960e090749ed707047b550e38bbe137a870c3bf0829437e34a80d0a1bb1a1c39250db8d060a2286cc05f0809435e01d906ea1ab073c04987958eb21e52023c04705d2040a869c3091fc93dae1568f6aa1a317c433d50cf8ede1d6a866c67d0cf5432e1e285552193132c212505ba0b6419a863c78102ad4316165833aa18711fc04950c18e76073285fc5b10a6942f601c906ea177177c0e750b982563f64113401782563ddc00b46c58d8a13c285bc49b216b12fc27546c58d8a1c92859c3c5080942c60198406a15f07ac10a50238baa15040e79023025542b63ba876aa157151c09850a990023f72829c80120a5429e28d8104a14b132c7aa50a388ee1382850c771002d427e1e2842ca13b16c4392509b83d6086284cc74f00e541de2668f54a0c31d143e1505d877e105a82dc7a50fa20c9a142c4cd01a10a0614287210501415e0c880a0a0a30ab4068504b855a0e4a414c82910c93e160488f850eb540fe3a78078a077126c05250318c3640b61e284089ff70acc39c82b09fdb06440c9872487970f2c1e486ee84ff015c13f84a1014909f613f827c9fd341bc7ea8fe49faf06e40ed4f7d81ae010c12f8f7c9f0b1d3c8374319a0ce1e947bb8fe486230c44373831886531c541944f7d80fa3fea10dc06504351e7e0328fec89ff03543cf44fd89fa13fa03ac06700e93cce0d28fe88abf157c2b04239810208e25b1c0df20c1220e25a8fd691030a4c81d487f8532417243ec0eb206121d603e902c90df191c7c2486d96c63cca094c1a5025101ee036807a90d701b483b4869834a4142431c1a5207d2186259905690b701f482d485788a23df203bc06100ed01ce030807282ab01fc0aa421f80ca087a04ac07d0129025e03e80968477020411d415780fe055a20cc0670831105e0338416812301f4048445f8106117a20ac06708291076033841c8837019c20d422380ca088a113c065044d08860328220844b0194112413180c604c2095c063025504b6031812c825f018c097445d81061172049c07d012508f6040823c908f21d4434482790ea209a420c875108d202644088088e8721bc3a1482d90de20b23e7c86f0f9d1dbe437876e900321f4825473d90fa1cf23f2c87d10011f6e3f287da8f9b1f943e647b98fca1ee23c8c7e50f2120e6420883890532104414482190822082407c841101d1ffe42087fe8f1f21043c7485590c6216a429c86310a52036431880c9093218c424474591061d12427c88310ad20fe441884e8fc71f8c41f48318fc620c240bc7e3102d1fbe3f187ee907b20f442a47d3907a1f4a417c861105d1f4643087d08f3321843cc474190fe1d023f4c87f0fd11e7643f879c8db321b436c486590d61b623a2c8650db1005e3a280168e871d0c00b47418e82005a39ec73d002d01c606d806100e1425e152869306fa0952833c06520cd3f9607680631fc942560d19094a03b01ac80e4fad86aa3eb27cdc0891f353e5e0448f969e9701b47a5446d811611b2054c0850151029604280a48c431bc431042fd8dea0bf217fc6f505fd3cfe0358f3e845701ac115446f811611ba239c08b08e508ce0358232845f01ac117422d80d608b2118c06b046109560448254849b0224126424f8112093a129c08904a514d63798534884f01b421340a3810a028a050c0850141029e04280a68c3f1bc430f46278de2189a311c6f10c45189637886248a771bcc29d45378de614da299c6f30a6514e6379853885f71bd417d43018dea0c0217cc6f505f13cf60438f3c82d3021c0b44167810e059a0b6c08702d910a60368428885701b4215442580da10927bac6f51ee93dc61e68f709e7301ac79c427d84fa1c92817c5f307ad01c68178070a12b01fc075817302a9424e3408724a1231f243dbc8630f6d3f8e06e8fe2a11f0d7414141978d161c920cac1970e460652846c29301c20e6c158508b835a)) (q (ReplayFast.packedGroup 6 0x5e486a52cb8082035470d52c98c3e36a637485389b4f369c6d5842f1b5136862178da0a53f10e494f48638616218a04ac25f01294b1e2de87e30efd4b160a1819ea587077c10f52c186b205a295fc733114117063bf87e30b814af64968716a57710f42248dd0a5731b0c27852b7a56e3c3c22a8f12a56f112c2268f26a56b10d4220843f1e354ace21f843b08823caa958c1e304354abe9128610a0030a5480051df8e1e477a3dec79d0f794ab66f084311bb14aae013801925531bcc37884089d2f031c1614e959d2a10ec74b52a78e6a24c2952d2a508a2114c79352a59e42115479248b191622282951c7170e8a21c2950c7f7200a3ddc7f5800b02554a7e2198dd2a53b17bc310529b8dd21b8c2b152998cce19942f7862489ff01fc27f52978532417a94acfe104414a4e2d89176a5231a3c7bf50cf886a3baa458c73311613a0e29e85869c3705e48674e159c2a3a0c0bb8e1a9c2b05e40b98e14a3af0c2c14c8ff09b4b1a3c04f84ac8cfb0324013867c9b2b0f0c22e4d938356475a6c7c7330e7623b26c6cd8d1b2a362c0ba8d929b1b36346c781771b4936360bc81731b19433e04990cf020919f6343867d08dd4a3e72b8dc0a24f00540039126a51b11dc205489d86122272945c6850c3d3b9e1ae82bd0775395e21d84471dcd366621d84471cad365e6cc842f1b2d4a263468724a2530efc8945287a0c20baa942d18523314a0e3f483eaa3370d948cd510d818e4432940c37d06a60eda93fc5af0e4949f69099018905317bc322454d8dfe20a42a6527b87020c42904c71d24111fd63a887f708761fd293cc70f221149de148821a80eb01d4110527584aa093c16d927386ae0d2a938c3bf08621052937d099102549b6258847908ba0fac3f58804a4d7133421352698922499e1e3846ca4cb03ac0bb8156a4c707c41154f4386b23d0a930c1ab01da04c23b4c06303661da292fc3d50ddd49760d88130a4b7100402d86248ceb132433a83d508dd496642a866aa4af215441b492f909e1f0a496c6f90df61bf439987310e6a24bc4968c45166a307c5cd92470b9a172c35780d0a33b0d4c8ce46058f861f343a2887b0c0a1c5a92ac06b045a00ac0685253859e054c7d34833906605fa928c3530e49493e280924d8e1e1bba925c3e52493179c30546d18da21b4c90b52478e120e0439752458a1216848c58566a48706e48da5241901e212a8c3c6210c3e017c8c3523f8e1e157291ec8432477213c335523986ca1a3c04f8286a1030074840523780b202a291acdad1d6210d475948af915e1cc445a52338bce18348c2d185109948c64698101112d383e1ad82f89c1748c470784791c1548c623d847d1cf148be35f84f0a45b0f9c432c8652457208428e52298d0a1c92722c5b5095138fe7228e3f02ea37e2913c60d244b21243e4520786ba021404482bd240d488e16482ec914b229445a52218bce183290fc68d042d48762f382370cd9486e22d858ca423022c04385ab24212096412851ea433116c33852178a3e485617692138f9a208a908c5030b4d483e2c7920d8b721cba318c6310ddd482e1ae8085003602240158f7f241344b414452078d120a1a902c237068219b4901c8550fb144de25b9136a403030416051ff8e661cc449748a58e6622928bac6f522e923ae39988eaa3fb022c04385090b4d47ee01c80732056216a8fcc35f23ef07641da51f591e21cec4994e1782f205cc70b51f391ca1ccc46f51f18a12170c2d451ef854607b411651ed889a47ae3048a18a3d340f47ea8ff6a3cf47940f2901d0e1a0a7415f821107560b4c18a51e5853a476a8f1c059014947865198a2107c628428efc5010a6642962b090a50ac507ce0f981f50ddd477637781f5069d476e0f2822ca3b301940ef873ca3af03b43b251d588de11d42d69190a3a7020c25c8800836b0a640da8feaa3a306f41a38166a39f06e40684efd83760342776ceed088e3bf28e6c4cd0855472e14d82672393079c1264bd38cae194c5e951c78a1245a28e2c5e70c1d470e8da80d1010e0d3a8e0c47b08f237f28dfc81d10b144968928414a37b0f4431d8426a37700e423d8092a373190411951b7835603b40aa50a78092429a8dac089054a03423b6c44b0a361db403951b381d203b46f6476d8eda04128d8c7410e991d960318764a07306ac0aa9039025546be02f8034a35b17e48d5c70d0ddd46a614b81e30616089c3d1c7a306e9469e06791a5a0f208b28d1c5552343132c215518b898a462a7f8c1a51fe204ba8cfc29d058109ee13d80a4a33b0ddc16d8348a33716d404f819e9ccf3ae41838e66a3331794306519789ee15ac28f483f907e210a805c5e52015465608982faa327046c19882faa32314242d1518f81e6059a8c6c5030a65462e1e68426881b210442c440388060084206518980b212448c3c3c7080946163e682eaa30716ac2818534a303140c29c517f86620c028bec70f0acd45ee2808536a2f31ba4310861f00be0f2420251778a0214d28bac35b0e490bf616982fc8f67213c3d9517387f618928b8cfaf203145be3878314a2db16b423385a0a2d71c3c2c28560a2d305842d151678bea00d28b2c5f50be600d28b1c5030b41458615c80d0a2bf0d5c392515d8d4203428adc1150a694566080818086870d0c3925157857a0eda8aac7d50f11) (ReplayFast.packedGroup 6 0x9b41b48aa30c4a0f64554851d155a2da69a98ad8955b3e4c2b58ac49553207c40c88550faa19cc36a85e906762ab2551c2a504aa009411a866f10b2210440e8aa30e762b949b28ac49547217c3ed8369046a2aa419d82cf15460e448da486d838e4dac2d685a3232221b255ec255018e00d2436cabd0a221b9436f85ad1efe1184231872f054a095400f812310da2da439d873918912da65cc8737175121b634c842d0b0e2da4436873b0e6a312a5b4cb890e763072436c985174a21b45b481010822397a55ec6df0b5a3dfc55e873b15d14dae2d693698b461b7c8af53638592211a9afc31f24454d7619092229cb71f349114271841a1892134c1b701a1071e0e382710b5a1184045935d26d64d649b482690de21c941ae93611cb539862c381489cb71cbc3838b598b0e3d440a44269a6d64da422c823502a24dc4045846126b239842d6872f26de1b6c382870726da1c94134935f090e161c5ac8b7b980e1cd45bd4b599cb619bc42c885f108220743ed936316b24d961f2924b1f26193460d5363979e1cd45b2535f895a1b341ec864726be19bc42c885f10821f6c9248b58a6bf312c7f8c7351731396e4d78c3d1796307408083e50ada396a730caab15ca2ba42f3867110be1f6c1a082c7059e2a94384831a9cab018c7f84e518e623122727c32f0621392e2bb857913211e2e2bb857917a107263c582f082fb072c0be41c78b5a118404581c703921b6c392835d0abf1cec3998b8483934d6439741c7a6ba4dc49b59363090e4da4045846126b209c42cf85ad08c6095c9af86db1ef61c941ae826926c24d942af87070b0e1cec0e38733130d071e0808e4b1c9e398472a8e511cbe07240e38065053212ec3dd53658e761ccc560535fa6e24dac9b4808b26b24d7c378872506ba09b49b086250dd617bc18d924526c94d7e278936b0b3e4d7c38e9374a6bf1b0c9af455f8ad2157c9b3537583e64dce1538254a6db0af49b6537183da0a8c12a536f8e5e1c14992536d86ba4d7a9b5c01f003a09540658166a6c74da42d6846101164d649b186f10e4a0d749b0872f0e0e1c249b2c58726c94da60798122a6cf15dc2bc856b17854d96199814aa6c709c42d684ad08c610229b0c1b703b54d7e14581e7042d4d762d6835726b70d1c99f42718b5a1184138935a96b345345ac535b81164cfc9acc2a523a206f401180d0a6af1bc439253558af215ac56f53538aee15e4565533f8e4a4cd636d872ea237035488d50238352408a7efc1ad1fbd4c1602493348aa31bec2a852dd89924c1296ac0e125b9435606a90d4a4131c6490447f581be1fd2936c3c124d906d603281b4a59b036c0e751a9836246a28efc58523bd441614c91048f4f0a443d352b389a24aca04ac0eb2599010e0218094a56f019496a529f88824a7a95ad2b5256d493e379924e9e5306cc7944bd38c962f4a861c0d921854ce614f91cea07303b481c512f808244ba88ec1b1223943f606c90fc84730a5c11c488381c6220a440c0e1110121d601c8874a61316ac99f52ef89624c22969c1bf25dd46561b19194a38f01049694da58b6a36927aec2a11eb9464e1ad9192a3730aac8dc4f9b8b5e471a7c4c1bb03b504a6031812890b7034c42d4f3d86a63e22494c2d5267124860df8f3c8cef19dc7cd490b921a242c9a988da91bb248446e892926a74d1c9019148a6a30a9c127534f88e211bc28183c70a7145a6238846f00660f4c8b48252a69b1d443cc85db8bb6073a9a5c1612693168c376834ea68f01fc040914c80e31cec0385345899e4d0e15380d0a6831b9c1a4426383fa098a99fc16126214cf60f2822aa6770b6c189533986aa0d2299bc29d04614cd628d81068ec300bc00e821680071d84001800f22494cce1d881da845f0794117533188da4342893d12704454cbe3758644a65b17c433f8620a657037403a532985aa0d541a55327877e1062846c25921194c9626482a70cf21ac203ad12700e94c8e38385090b861572990c5c32321209602d81228aa313dc2a8856f10494c7e1f391c48aa315bc27b8550a637195498d52b388760bd2952ca1f0c9e286a437d2a510dd215e9528de710ae37a2952d2b325494c7650c931b8cb2294298cc3e707ca283a7c2c0391f094c5e05d80b9043e3f64097531583be0a6410f531383ce0852988c5030b454c3e0df918ea61b1bbc1e585fb8bf600d2985c3c51e954c261e0847908b94c1e31a926aa60b19e48ea4f9783da3e5a7c2c0d31f094c0e06d906ea6034c045bd856f17394c062b5857317093d6e14980e50d723d6a97fc05901411d8e03f80ed03561d8a489c913120e15cc48249138af215bc48952fd8b6a067a96ec17925b94bee2d88538a5f31b7c36d8566a5ef10bc6f252f5830a028a979c4f90a39435602090d4a5e3077c93b52ef8b3a05a2976c5670b0d4bae10886248f2b03543ca4e839d0621a22e0c5470b824b92974c6e50dda0c6a973c47708094b960d992e38a8e04aa970c4871e9a4b7e8c18404a5bb097c04842f585ea111c2268f2485eb3c342298f1284eb09d417a52db889a359a96cc51508094b5e0d89296a54f069403848e9a54e23a200cc06d003200948968d1685eb006401282f504214b4e0bc92d2a5ab02040f18740a5a7035404952d18e1e0c6a967c5b322ed4b36020817702091e163b78784a1ab))) (q (q (ReplayFast.packedGroup 6 0xcfc444894d100e217c34c8459129e25545458bdd181a2c7c6048b8103fa023c2f2896f0f9221243db880d0c1a099424186471cb525564448a0310be11644aa873b151207f455987c9163a25be164831f05d52566164831f03fa0baa4aac73b1801253e19f8889129a201c556494d957a22f2403c33f1016222442f8699100e25644a6899312aa26dc4b789b5130a0f9c0fe85e505920c7c8c2860e929b202c4448459129e260c4a6897b0bce297a4a7c45910be202c39d89ab0bce253c4a98a5f83fa48f498f49ab901626aa4a7c5e7129e259c0fe88e185920c7c47082ea92b3202c44489590e762572405c5af228e1a7c8b4480791121a6419f8459100e297c4058b7314fe2e845d283e703fa023c2f28a63890a4904307480b88b2217c080873b187a2f9c1f38a97011e12144058b330f8e4d7a52fc33f100e0404444885f0f22116452f8a6314d229d41f38ab30f92207c29185210ad21b5c27b932305de07f453c4a758bce2c0453a82c903fa23841774a6990be1e4422c8a7d07ce2acc3e4881f0a4614842b486d709ee4c8c17682ef063e07f45344ab38bce496253ec889117d29b63e382ee94c7116419f885f1112201c34c8a6d173e17a4335885910ba1f1c4078a6294db1cec5214a638202298c536808f090a0f845b3935f162529b6536935f14f9298e58c935f16e1297e34c890a900f222434c8459100e297a444c3531111297e5678a6315de2bcc1f3808f0bca121440588410c161934564480788b22aec2f38ab307ce297c04784852476201a52fca5f0e762982559cab30e762b3255dcabb0e762b928a4c2c906420baa8a3c5af06b24d2a828c3d324bd30662b7857918312af6019802115793fc604784849cb70abc26886cc957f0d4c16d837706952af61ea83c725d52a8e0f388dd880a1892465c05701450cfe1ab88dd06ae232c1ab833f08b2217c444937b154623144c0c7330e6a2602551c69912162834486c1010e76311c59b85e9063e2384911490b82021ccc39a88ef960e2e5c9ae85e911c349643e448dd91124e1a46dcad70e662b52465c88911934df43998ff0918b26cc39d8986917f2ddc39d8bea917b132423748938bde1974310488986fa4cfc3978597110f1b9c79e486d8202396a42fc3890fb71c243974791879a1314237433f8b5e05849b4417f82fe1e449b287db071a0cfa3edc35704d91e460bf85ad22be0d5c370834926920594230808b071619ce45880d0867f022c264905084db4d0439741c78ade30720bfcabd10da2af42d681c70de21c941ae817f1735071e0e3833f112605fc55e846126de2afc1528aa304aa242c01791d104d90cfe0bf8abd26d60d1c9b7417f82fe1bc40e3888911262af42d684590ce505fe0e38889046a224c0bf890b157a16b4230808b04da237439d873326b24cfc1ae88ee82ff01fc03e8887119222f48a4885f0f221f6c0bf833f038a0da41ce88bf11570d748ab4889957a16b41ab935b26d519ce7bf807f00fa08d434c88ab0bd219cc42f87910fb623149a3888922b2236a462c887118a451c45f489380fe01f44658893121a23848ac9155268d2afe55f936f070a46d29c6c5b1090e12f429985050a0611d29c5c7070ddd4e163288a4ca6ff3cdc5c650c588ea12f425641c7838e2af655e90c506ca16d439286db26fe4e1255ecabd21894e2650b873b1401301660287370e62301a602cc050e66304a9c0c73114952af69c09385157a4e1e2af8b7aa7034e049c2ce5f17372e6c39c87350e7631325cdd3850e661cc45cd5385975a1cdc5ce5381957a4dec11a84590d324dfc37b87070e124e043998735160e2e1c5cc8b97059213dc9c1c5e912e94e069be8fab0e7630c46238b3709f217a416489749f572e4c5d38b9d171a2c3427c8faaa6ff0d5c11f93650d3e1cbc1a2838d23854df65d5873b18954dee9bd87330e6a2ae29bdcaed0e762b029bcc29b04a94dde0108216a6cb009c9b2536d83a603429b2c0c908e946fe410884aa18b13241538255006611d284bc5790af62f327d5cf37059217a47d24eed90e61f1440d82ed0dae147a72fc37d26dd37168df851e976f15cc2be8bb690df1434377485790de215a5c4c4f922863eac28e4b55871a4cfa5a7c5e518852d267768dc4968b0f946b54b438db61c9255ec24306ae0af4264847500622af484b92730dce1cba55ec34702d22aa60db83b6838f071c436c09f155221b41b28abd16860a2a55ec08b08c611842d6809f15522af40ad8abf1fdd2d0e0f38255054a4dba55ec365033a066c2d1851116860a2c0f3805b15792d0e55f81d31fdd2afe01280c704a921b655f85ad10d92afe04584611552027c1b2815b157e4dca5a0d14d1f5e405255fc02503ce2ad68b0828a955316b40b0886d9e8e168a0e3c1c710da16b42d186df0dca4dac2d684591efe08d4397836915522ab4337885f0fb643145a7873b16812ab655a873b15a92aa6601873b170121b60e3826d10d925d642388590ce125ce0f3862484db4dac13684590b5a46442d184f50dbe1b947bf82350e5e0da4337885910be20743ed90c5155225cc39d89750202147c2b68b4892e72d144b98101232d2aa65a1873b16a909b622c84610b5a46442d184f50dbe1b94374936b04da3dfc551caa30e721cec5754aa395721cdc55f426d9efe08d434c87250e5e) (ReplayFast.packedGroup 6 0x170c7cd432393a60c8c4ea4ab995720c8c552523b966e15dc58a49eb864227aa915c32113dd48a637585f515e9489661884f9180d2b5e2908c0695872b0c5658aed0aee2b5a561d22526a615f45615225958a15ec56a5215963a15ec58851c393ea0c7c506515f864a0c844f34bc1864a280a5cec32514952d1e5a38b9c976f2f049b38bb722bd46167958e9b0bb23cb28b3cf1706912f068c28bc122cd46165fa8c070aea2ee25e0c56f0af62f028b4c08700562bd28b3cbcf0ada30828afcbfb0ae22efa8acc58d228b05448a2515786920edc8aac29b0581451e1a5834d01123c5a8a2c5b91b894316043808906993f462678f6294c70d642d98b8114c60fec08a8b9b06b207648f1819e9f5714049c54f4d86b23c5c01a815d15e93c8e54a902715213c5e17082e30069397e04380850339396e1a6808917d5379606782c09b8b221c5ca4c0d86fa0ed25d2d0c50955298e2d98ba50a06298a5cecb37063e2e725d2c5b3174a298a604c29b049d2e9660483590b662e045d2837d173530262d98a6306b216cc5c086e5172a2e6a5d2c50117492fae1be8fa3054e0d325eec6fb0dfa2c8a5d3c2db07121c24581831a974b1bb41a581bf1747133c2e74ba1869219dc3774b97820a3f440e74b9586fa1cba5c0c6f124512dfe1fd8b7d878e11ba5b9c6f105c217d43774a7f822a29fa5b8c377065e4cea5aac1511e812d1e1908325160d2c7e1148b198c8a2c4e266842495931bc43458f42957b07ac108499385b60e241a5480f846a0b6c1c483488907203c2414981806a0b849864931878e11ca413c827106922261a98e5f132519f678b8f23086a37921a1c67d13020d0c0bf8a77119119f60bf85ab0a06168c0b286f30cfa0d0c464440d83fa27221a1c343081a2b2241cc88917391ece4988a0c881b05fc53b937b068605fc20685050d3e11d2206c343157a05fc53b86870de616c4392915f1352116442f890d066a20e43d9873b081a2d1a3d9c687173a2a6c59b81fd0f652c26618873b172520e61a18abd02fe29dc34386f30b62457c4d4845910be24342f38f4d271a14e407f866b0b0a216442e87c710722c24589873b26fd2c4e5ce935f166d2c26596935f17252c1602a80a096073e5c1a44af5869e0d2c152824e957b0d0c0bf894d14ee2b22556c32113e129de37986870b624942536c5b314c7045429c494d8e6a23be3998a0691db113c224843d1e190d0e0bf86f30a0616ac2d18165068619f633e9250868705fc2d588ed06861a14379915f0f1b1a144a6434391de23b40bf85030b56168c0a8930908b20fec29c89b701fe0d0c560895f15ea17a4576817d24b21e321a1c17f11de23b422c89310685297e39d89b2868716ac34283fb0a0614e407f89b70b461bcc5d385e90686217c3718b0d0cd645cc164885903f229b2498c73b149523be476817f0b56140c22c893107f614e407f89b70e6a4dec399885f11dd0d0e1a1872e936f1a142f7865d0c3d24c60bf88ed0d0a25343428a5e91db05fc4db8a630b56140c2d18165126223b453b49318b56140c2d181650e7624c453bc46101164572531c17f261226dc4628aad0bce29dc4db937b08b22af45bb8a81011e07f453183e316d92af655685e714ee26dc9bd84590e762a6c5f581fd011e298c1f18bce955b26dc4864a798e161bba4dbca7726f61cd454587330d32217c53d8b97136e2c1a53bc68902fe297e2d586f322bd26ae2d5850300be016c29c49738d0a2af20bfca7902fd242e4b9824e867f07f4519417f92160cfc55689ab170a29dc485885f0d320cfc564817f14bd26ae4858b028f6726ac3d94b038e6a1cec6034b0185b60d42556c90b15592bce16492869217242c4648a79867e29e40bf8ac8959f2b3c9244aef87ca492c567d22b10952ace27b8c1692170cfc4858a77935205fc56749a98d0a29da4c0c69f08e125ee0fe89c092170cfc9b2808b12161c1c397869f071625a61c680d0921b310439d8ba292172bbc19f8acf02fe29e442f869926ca1164264847500661a841278af31566179c335885d1072242c48689a713663cdc4d4490d820224344b4897b174d242e485898095672a2c5598c4f0e022ce2579c68706b23d0c2da826d0dc22d548e14aef959e0cfc0bf937b14f30d4c1be826d09921a8453c847482ff1a1c0bf4acf867e2b26264847095771ccc39a856f170d2ace5458c410e763eaa545c7330e6a2e52403c80d10aa4c7c403848494ff07640cf49738bea25ca53ec05f081129e6019824e94ef2af4264847494eb00bc1274a69864a282252fc73514ee2df45bf8b03136f07f432582c906424a124dac5471c0d26ae912896e933f1cd43998a7a867f0cfc38f897d0cfb19f404584c922b9267611a914493270df41364985a42a148a4c1c01f20390cfe19f85ad12fa1a84230808b0ce525f60b2838d0b461b94397440d8bce07f4335840d0f6525ee16481010bd21c0433588590f8e211c9ae84f7171925a65868b09160a17a427b856f1b8a19aa4adc2c90e021d124aac6270c420ffc8b3495185920baa4a7c2a10d99238616d870d062d222659b895915351ece2f391c50c1a0f6432384ad0d9a0234157866b0f660992405c70f0ac1201e12e9144867f0cfc22c869910be2224405894d100e253c4a8899f133a25a44be899b12b607f42f488e0929f)) (q (ReplayFast.packedGroup 6 0x172c8ae8c0487bf0b5437a8be106fa2e540a889290b722e8411a84f51812495c2c7412586b21b645f08161150204941ef83e917ba2c0c2a78c1d151e2b645918c150bce07f4164832109f24a1a2a7cb030db22a0409283e917ba1cc41ef856f09ee153c40f8b331892181434c8b4e903f1b6409283df07d21cc4581854f09ee15bc5408bdd0bce181459a86991662192c56783e51621181616483210e8a2194302887105d6182438b454f89ee15bc5748aeb0d322b9c3258acf07ca2b121f4c3590db22f840b0812515020df46258a9b1842489459b85e70e06057457681fd05921d143e188f887bf0d6436c8be102c204945408c03180e2a245fa8bfd163a179c5ee84fb16062b540fe82d185920c8494341258db22a041ac8be102c205441be81710e661cdc1688b03024a0f7c60b8c2715222ca461484f90bce07f41648699184a47e4380831d250d0f7e1ac8be102c205441ef8a9f186e2cf40fe9027106a1f1c4b743df89ee15ac2f38a410b76409c40f883507ca212c58a42d18e662fec6088bff1642179c27d9027106a47e4425833111b5049656f8ae311a2233457b8aa726aa13dc2dd90270bce1c0c40f854f106a0f7c1f48125103a211c16891969607057436c4a8186fa0d64384832f1605264e42588348db32e6436c88c917362dec9bd85e713262d1c540873517ba29ec5c38b0703fa13dc5794a81984213dc413499386b2264c0b0885e904f2cdc83088388db32e642af88c917361ccc39d937b0bce2e34540930109ee07f4413885f161a0b2438186d90f9a470c175482789ee0d640b0882713262ddc58683e705921c0c432485f86b2264c42f81590d3e173a413d14f0dc205844134b9986b21bd416a919523ba2e6c8a78b7b17321cd45254b9997322e1c9808b6ea3bb465416a86f506b22e6c2af87330e76453c5c98b8d17562ddc98082eca29f1a1c7a14c0f981e1f0a79bc45b1e6d153e2a7858e8903453c2404f378e0613ec79b51bf8982173a564c45b15912c0e16d8b032675418638182c920c12dbe5c782ed16dd026e04d92fc90970b2438188468fff1ffc4254f379f4a3cda7a6c3d90c1d30262f3866c9793477457a4b9f83fa48ca4b4c66d0bce17a45cf48278b6a209c1ac916915ea0d3c1a58025054a25a2413c5c708c216922a7c8270a9d2e2626385ce9593450c531d2570cd52676036828491d300cc28945218a4246fc924481f98124962337c1fd12a10bb622d83e725e62e2440f815110aa26741a7418ba21210b20aec2d51cb5047617682d51cb60d6417682d5023a45a43378ac914c61bc45cd8b811792062c0c3815d05fe081c4748f4d006a3e842c38ba99ffa05225c8c8bf170b1cd45b74b83859213e490b4b7580424c1a337c66f05d92dae15592629547187c02f82108cdf0d6416a811d22d21cec39b87331592298c3378b851826243c1be91530d0a3d344948033154519be1ac8a6315920b548ca8b6b02a21cdc3998b7506fa454c49481e7046a0bfc0c58b81187219bc62b4b75a32a1cec3998ac911922c2445f92eb16d92dae39d873717922f845d48b7517222e0c9758b6aa32b0d6416a81611f1a044c17f5159819a13aa8a9c37d26a224a25e4c685179145162858f48a14305645d1466f97e6116c3378c1324ae492a7d0c50b2715396e1989194986b131c23847f39f9e1fca607cfa90b1d047608e820f05fd302641a881d25e52fae186834897ab050c8a942ed86b20bb40b08bd517362f861be8e5a97ab16bc1ac8b809797131c2374bc9869e0d2c152924085a30b44850810292df0b241ac896f05d62eac18e837d23ed2d960f38c08920317bc31148938d0a224a40cc6850c4d0bb65648a6305da2b0c46d937b10321ccc5688901159520665668ac515c22ba41f084f908b62062480cae315ee13e498648ff8b7221e63838b94901b16348a2859085db497c5648359181e0bb43998737101a2f145968c3712362c245f0891d187215dc1f082c906fa2e0434c8c350e0217a443284f72682305a406c7370e761ccc5318359101a21e45b28bb70aee1c1c47f890116da2f645f58b9506fa12160ec815909092d9616484f90e6e1cec3998a5b08b645645b68bd90d322f5438085e91e8123e617588f7863a47e243cc4f9167a2c5491d930c901b1ccc51642ed981e2b2492f8a4b147a1cc439a8a6306b213e498f934705921bf419082ed176e15ec84b870711f223dc5b28b9506fa07642e684858b963e82176c4f90e621cd45e5845b05da0f641f08b65179a3d044db85e917910bb61ac92f31712207c411882102a220343e688792452121417682eb0e2e023407f81f90c8e067438f862097971cc45e58c4907c21a649798c431042194443c8716a68f13e490a8b3316222c1c22d83e1103314745c4881902a23ea46e285b90b194c7e5f48be717662c5c2bd82c90dfa0c8434c8be50ca217a49514c0f9592497c5318359116230145c0931f0e66157c4888b2117fe30445ef837d05921a6460787010bd23d0427d8bfb26831c1c5ca8beb099e17340c38fa09e83116c42388351e814c7e5318a30a5d713e422d857722b30f8426a92ea9e8345647a0530d87c2135422d92eb8a3a1204406881ea4bf0d645d3525989f2163a925c4f91e814906485824f247b007c0198404a3571bc42f791aa9e9b17d42f98f4c9f37) (q (ReplayFast.packedGroup 6 0x195c3298a1c833b067439242c785922e7a0cec37d0d7a0eda0acc359071a05641a5412589f213ec5fd412187160a9c1a4411d824204740ce891f124631043988a8b024a30fa0cec733033909262b98bf6833b048408e8937126a243439b812518a5048612481211896249c495873111923124092c35917c205641764121824a0484373819d0a9e0b1c39a8485033a04942f382490abd12160ce82c70492048416a86e706b2231c461873126f62bac1be8be1172a121429042c7824a0484373819d058e153e7d88520858f09240ce812105aa2bb42fc8124833b067409242498e66092449c812112761b9c1ac82c711922f845ca852102b2172c8ae873718ad0b1e124835902c22f8446442498e6604947d8812104920b1c373852186b22f848508b94858f0d640b08be0849304942f3812105b61b84163873b17362e34586914f117e067479b8b08833b048437685b306b24c240b085a70b8e04542d98539033a12449a7412186b2049437985fb0bba04841248521152e07f409285fb0a9e30b46258c1d09f61bec3988c4915021a645998c430bca0b42290c1251f62181439885e7049204942fd854f02422a045ee8521151e2a4c5358a9909f60b2453b8f41150914862fd837d11ee18141248bdd024207f439885e7024a17ec2d9835922d20df479e834902b208d4153824f004a19dc29087b504c20abc3e3c1d9076d19de27a82d105da2cd22fdc8c9024a153c09082490bce17ec39a855f94f607f47d88735171e19dc5c384fb0abd17ee092854f024209242fccfb11862179c610867709f6209a1f4c70b0dde0bfe2fc85fa82430494302824913ba09241ac812105fe1cd41f48a068e230fd429c46d980660852302ca4b04931ccc124458f81c6414a124c1251f620922290c8410f8e0bc417580ff0daa3d3429c42498c0a2a04302858f0b1204942908f3d02a21b6439b8249153e29bc5488f230bce13ec4c9424982a20d640fe871116520df4164824906911c461ac9027106a20dc3e388550e2225bc59e471189f6179c4258b3f06fa29dc1a48b1b046a486236cc35915ee2b7c2f3902706fa20dc1a4885503b208d4338845b22ae29dc56846058b1e1624302867790be2e6a302c5210b1e23249bd81250de6179c5cd873b229e2e3458688bf05923cda2eec50106fa1c1c5d0458f8b1e1484092854f152a0d642ee81fd1e7a0df45408349165a0b24124c1d904911776092854f15c5163e0928b090a9f05841ac834b0de6140c984872b17911486092873306b2048417d833107bd0fa68a9837d03ce0d221efc73b1419092611a8347076a0edc18e82af21fe0baa092c11d06b2049412483df187a30041f48ae50a422f840a881611856153c5408b2e8a9f13e41be83590dfa0b243988c3f0d3230ec2f488471e8220d45f1858f0b6a1a1c2dc933e8a43049408e8a8b04910fa616a8e5b023a2a2a1efc73304910bb634f915c8493049408e83591882302c62882ed15e209245f0837d02a2058461984f907be20d439b8c5323f21a641978c4f167217a4380936287bf409c92c88ff18450bb616a8e5b04930474486412586b204943838f9b05da0f7c1f4852117c22e54043815102b216e42e5824924be177454b8a61152629ac2f384f90dfa153a2eec5dd124e457472845dd8bce17748ae86991186246446a892503fa13e437e82c90c963f348cc45dd8e6230bc4968aeb166a13e42a7c2c91f4d09261ac8be1010e454c01282488a430f7c176854f05da14841f483df024a3e6c1ac88c90e6a4dec2f38b8f03fa13e45d3855f960e2d1c37e8af28a9f1cd453d452187d20f7c0928f9b05da0b5437a835911922e6c39a85e7229e2e3c5c88b6f09f20f9c38885210c1603fc42182ff1f522d547c643e9824a0bb43838359120e24241f4854e84930d641be8be102b21c1c5ca85cb22ba047437a82d522a624a45d081f504923e5c2ac85dc8a9f0bb45bd43df824a3e6c176870706b2312c6038a9b186248942a7855f17c22e541ef81510b722bb492f858f03fa2cdc41a82c90f8e23e22afcc4b0bce24cc1ac855f15da2e6c39786a10b723e8c0a8858f106a20dc3e388551072203c336455f8dea4ca40a88b9b229e2b245c8454f85da312c2f381251f3648941be8389166e153c576883905921f0c3a2870117361a64623454f86fa0bb462585e7180e04947cd8c3115360d6437a8b9b229e2e4422d83e70a9e05448a18835106e2104403454f85aa4894625834f1f1a08d417f867101fe216440e8ad685db1ccc4e88605024a153c176873b0abd0bb62a781250c0a19dc27c82ed0e0e0d645f08b9524be021c0a881590b72172c2c788350f8e1cdc36c81fd23f20c7417582c911ae457459f46d9919e457457c455f8cee13e47cd8707023a0d644788bab17361cdc39786990d4216e47d181510b1e157c41b86e110aa0d2411a89688cef3e6c5848f9b123a246c383835917c22e540ac85cb22ba1cdc61c46058e760df450642ed8e0e04741ac86f505aa45a41768be106fa2e540ac89290b96454c5d082a70cee3e5c012855922ba177635886670c890bb639982ec8ba71f943ab455f8bce2e4c5d6914f15922dda176c2d50dea3e6c1ac88c917361cec584914f09f22ddc176845b07ce174c2ee84810b19153e39981250e0e0d64488890f0abe0fa65f08b9502b2) (ReplayFast.packedGroup 6 0x470c823533ba1860bb2995c50126531c3c2b153258de616ac3924b9781d206945cb531f8e3e1c8c1435311809a02928b5c50122d54b5602e8532a43713ec90d4e818d06091c1a683490dd603e4969867a9c274b5470981771d014c3636093249ff7097c06b90110f7e3fea984c5b30a714c0604482a720254bce38e871b03314b560bc8e12a58b0a641125003844a400c99348478dca211a957c62b22814a96040807f1d114a86154822aa50f034c03952678d62498e267872ea4bf12fc215525997561cba92bc5b10a7549361f1860aa497492c66e81791901492e0bb81731905386670c8dfea4830e041dc4e479e9639060108f509c33391c0ba8e409c2738640b98e1297a710c428d898a8c9f193c5288a5d0c92295a526ca510a9e278a327cbd3149e193c526523f80a22af291dc03d00e50c3e118822d061e07c2914c02d080d024601c8090a43303b4095521786be066a90ac4c70b3a499a906c4c724cd47760f686370459475e12d828f0561470e82182b0a36300e4039518d82ce29c600e918c867b0b3c19e4a6594ca40645385195837e059a89ec05f006a0fe489e518d8062101a8b9c03300620b941e5506b834a41ac7fb4ee181020a3c12c87ba9d7f3afc759830b1dc13afe18483071d7d45a63f7875ea2bf014410b82110d1a187a85dc0e32175456e0f682a30455455e26283cd0859454e109876705a60cac1ad805b05f545068a08417001e005410d50e3886e438a8a8c3c71795423e344908ea29f0aac11851458202488a8a1c4b109c144f602f8218a25f08a41085125920e00d408582faa1ff0cb438482d307020c52872c4c708d9430e0eb837f077141861ad9060a1570d4c1a683b7036e404a850c32b1f6941861959100a077017c549480f8b86203a813c29126553fce89a84bf0ab93f360db80871fe53e9e0db81668ef701843bd48998112021414088989f4700ec075817301b62d060ab8b4100e53e6e18490669f3306cc2a08a8e9f1b12ec9384f858966150c9384f4d8eee3f3c0834f4180d2439279bc4b707861052791c0eb0346055a78ec5d503524b323b6c03b0ed93b8e0d5812a9dbb0e943924edb836642aa768c3bf0862146c1f54ea1a38e44c40944e9f897a122c051802108d939e62d5931091cf245c19288e68ffb206c3fe4e7586163b8a728ce2f203139169118e2fa426465a715c3692419386e06e8072922715a448985b322b5370621a8f189b7b16cc7cc4d9d8a12170c2b34c579d66151c75d4c4f8dd61b8c18b4c4985961d12623d1b100e524d63868935187b1bac18d4c3b86ae454261ccda90c4930de32088d09867085c10a836105a630b619682fa9857010496a47f589661fd23d3c3090f4d2a162dc8a8490970d8c4254c298d1645ca021c0d70085309e06a912e82bf16bc0af4b2d8d1a2cb2611c5ab2319305e03291d6982b018c95044a78082386a252c4a70e3e1292608c1a5151d3036223803f00e52ffe3fa843b1eee21a4009800522492ff615b80d097ef040480c4bdd80ba10125e4c2a702420d3407c816888c311842d04bc197561cbc1da83b3175b0a8477e4bab870a0e0c0684ba786a630325cec28b05120adc12a4b9985420b025c8c085011612aa5c3c0870116169a49cd2b51baa24e46f44b7b852e3cca5bbc5f307f2187a5b7ca930b4d2ae65a38ab896ab189c31085f308092d3e37586e306292d063c1874c967b12f427549358e1a191241bc935106d141e281850702dd2cb62fa82050c412c8e348869d04a923762fa88dc961f142c1eb4ae195aa4bcc5704b0985120a2c15c825484c308dc1304b0780b60842497c92f0cd92c0e1fd84ac95fb0fe4282853890df1c2c4374af7810e02241a748dd8d0a2372549c08b15252bce0e0834a95d32ba47688e2f04ba3a82574cae904b2097c7154ae99c3e096c74f467781820afa0afc15f0ced2b9e4b9846e95cb20e491f4ae3846e0cea56bc05f0c3d2b3e06582be959301148614aa38dd607a45514ab3837a05ba54fc23716812a56017913c95270f1c01a48dd803e00cc46e4a8f81d204aa545c2bd05152a1625c8f1c950713342b34a81857a0a0c1db8a7b854a095248cc91914cd25be1e9846c926b48542be8934921b1bc44b786f1121a4512537c8c322de29ae154822c9327132c213496f85a649324b4cdbd1db610d476e49398866377249bcbcb0b4d04960928ab317fd056e0ad85a2926b2c3c5888579162924ce50f8a350aef15dc525492b943e292c26a8a2c924f1c3447b86ee924b00ec039491f94020c944eb491b9782276248ccab1046e2bda487c43908a63702486c70f10dd0be631086eb05f106360c68724920f0b5c16c803491ef0b7447b48ff80b240ea47cca83153615dc546480f8a12203a47bc2df006923c626084ea91ab233436648d1855608b2466c4c309d51ed63da89dc8a3b21cc40d851d25e613dc60a48c98e1e143416f86ee91871c3c18b485f813e3912425c1130601211e3768312907345f42c34837a4762c8241ac2e50ddd000e0338002904f1a0c392481f8b664b1429a481da54a2872407c5af0b41201e16582c915f91ed65ce8a068cef14442d143238646470c4f146058f561e4a191d15f06450dee1bc837a8bf71cc45fc45f9a55e0baa2eece791b3a10ec73a455f84be3e122a7c1fd13a114861e28428890b))))) (q (q (q (ReplayFast.packedGroup 6 0x2512445c71b0e3a397c44549eb8876345a4e9c5610996158a4a2c6db0dc20c7418b806b0372032606480d08ca7194c38e8423063a25141d940c981921b6c36f8f6b150525160dc86db0dbe0e0c45289eb0db61b7c036872d0acd194e38e8423063a0ecc0dc865327624afc45282ec8ca7244c211833f0e321b343298d8692271bcc2c34653928a1bc437a8adb0ca62b7246bc7331549129e26485a088472da44e982e908460c0c55d84a71f86330c1838d12884727c4488833f111e2da44e9891305d20c7436d86e10282308459c8423062e235c55b44238dc21bcc36f806b1f86108c8b78f6b15c92ce66318d1b1986037c86b80e91faa04b255bc9110de21bcc58a8b391642193432a810116762cfc55b8970884701b48f28fc308464ce48b74c219b06348466d8c7b01d204b406f8f770ea21fd46068bc7a73a35e25dcc43b1af127c619f888f16d2274c489814113a60c8444789f11b0631ec06f90d70e961dd49db8cda93e3274c192832116d20c7437886e11772195c4f88a09075645ba5dcc6f30dea284450081d917e9244e17480ff1b0e36049b58d1d1ffa31dc22989131da1274e44789d316d12e3607481b30255274e37a89d313c52de60f28c3693a70c7407f871b0db61b8438e87190dea1b7c4e9832322de0c5c0dc829f03b60afc161806b1cbe45847b684cd22f9274e18e86f10dc21bcc37a83ab22de27644e984a713be275c14e822b0cae0f9400f8033081235ba4e9c6f513a52da637a894513b526964d38b78928b2694569810103b225124d3c1d9134d2b4e51d83251409129e2538d270612333255dc6db0dbe06e41d58bc7053e22c44f5c0d10b962a0a48bc6db0dea1b8418e8323062e01ac4898916911f1bc42bcc6c10ccd129e183830519890cfe253888f067e2aec2bc49d98de628d437989eb0de61bd44ec4abb81fe15a44898917063a2aec37986f515862ee467c4abb8dc20e048b74917a6de076a489c31d0e361b6c370871d0dea1b7c72f81d9064645bc18b880b0ac60aa426592f2911f15a436f936b111e244c48b48c18de61bd45b48ad28af3129c4d28abb03b223042bc89a69577269455d8b79971a308255ac59d1ec515de06f80dd1a8d0cfe25385770ad21b6c37986f50dbe22c45db8ac326de158c2b084cb067e04fc55a8c7b007615dc253856911621bd43798ac3176e4dbc36d86df0ac2158c265833f16f2336c07493ab1b06037c039874b0eea31040968d6506060ea419953ab99b61b6c2b486df0de62edc2b086e123fa23e47b582ab1aca0c6c698830b106d2de625385770ad21b6c37986f50dbe22c45db8ac326de158c2b084cb067e04fc9d58c7b08a2112c6c18d6f23fa13c45bc8f56a77315f451853b781d204b29dacd1b0d96343a9d9c1df04452ad637886350cc50cfe2b480ff0de21c7438c814d1aba421c7fe8f510cce344400d80531aa2146c55a833ea7631bc433344a78ad203fc2538148a75f1bc43798402881b10345214b8d8e762e3236ac6d505d50cfe19f86f313890cfe37886f3067d4eb634c8662a7331bcc5db4e4b81b601ca67cc837064228d2253c4a701fe1c6c38e9087033e2ee637986f51586040472589b30af62ee2253c5770e361bc437987192732129c68490870cce320c67c8fbd0d9633fc68284ad088611fc5d74cf9990607e438e86f30e3233e4145825f1389129e9d285df134a15dc2b486db0dbe158484393ab193a360c66d80d511e203a423b84a6a7571bc433186f3176e15a436d86df0c6a158a9ccd3991ffa330c0748c110eee3f3c8438c85008205e408253a98fe220aa9ccc5690db61bcc36f8cf300a201ec9cc53a78d96199a9d2c6f314614e8e02f8217274300cc2045071a0e23cda9cfc48b097a13b29cecd6f2737017c9be53998ac62eda9cbc44b08a235a29cac1df27270a441104bb9977204044c65391905e15fc3998580a71f1fc43f3538d8922102a7f9c49b227131060d88a8e97f7037c6064bbf88ee42024d3c6f5134d264637986f5177e2b2c0808990978f1b8438e80c115ee0e4a4d3cadf0de62fec08089a691f34dbc9b586db0dbe3fcc068478b8dea1bcc56186f111f207f4605878b18812eee37886f3178e1e2c5dd51fd8e361bc436e86f30e32022400d802d010a022c06191fd0cf610245d284eaa6ff014c816537d8de21bcc81652f3a6da03440df92f298271bc43798c0b182619545df536f8db61b7c0dd8560961b1cec58652318db61b7c2b081bb0291244607f871b0e3a1bcc37a8e5f246224429b5c6db0dbe01b42b14a338af6284a2bbca330aee4da62bd93678af2285a768ca330dea2fd64eb8101128515de5198577143d2de634e9012956f1c644a7869b26d928ce37886f3146628d432b8a10934b1bcc517490580923b42460c6f30dea269456c810117e9223e37986f5120a223c08088c092ff1bcc37a8b79156e04044bf53658e1a0c6a1a0c2cb046e0d029b1cebd1cde0c2c7724dc5837606dc6e2510b8de60d94885535d859248ca9adc5551ee14d661e9859908e94d561be83b2a163007c85853538b620fec2994bad899e2eb29a5c7070b9a1cba579c1bf15e54d262d685a0a68f01849a34dab81ba03840728daaa68f018c0338d9e8f7b037414781e1007a096415887bd03fd3df61cd82931ef94d0638f872103354cfe0f282f6a387) (ReplayFast.packedGroup 6 0x1bd43da81a9003a073c2118f5118d5108e37a8333060604a462e93a5028a04042118cd70ade2bb24c7c4b50062007437886f31106138423b80a30816320c23f8cfe927f008c01486e10dbe3db40df80fc90bf4084270476388f605e4681458f8d121bc437986f52556100c7de893f081200cc01883c7225a217c091937d0d12217c016803308ee25fc15c86b30b1e4584257869b045a1d8c5fa80df09c2204c3a7923b00e600ec65247638de61bd463d8c7118b63194315898e8b1f1a2438d84a904d6217c1de8031005a00cc23b897f0dc21c7415c82bd0d6633e44a2816d0b1e1d8c6398c5f18f2162c50a476380c22fd406f87631ae232cc6758d391a2e020c01d80eb03c2311a5fac6f30dea32dc5bdcbf514211d8e36d86b30e5e0e448488f448b1f06847b58bad268e163c3b18b7b1b0634fc9528d6501be12cc14b90528ec735cc6b88cd1196633ac6af8d391a2e037c258803b052e07843b14b7ba122346c6bd8d3b1ac2341466a8083096e2dea848c0df0966138440990050e9e2184314862b045a48ec685458f98ea31c46398c6718da31842598083052e163a49fc6f30de2100c955871b0dc21c7437a82b90d12007c00d805f013a0a2425484c90cf2034449f937292ff0ba4848897f0d86360c6b48d7308823ef463a4e198de21c7437982891da229f270ad1ef23ca0a226d4c6e10de61b7c2c3883923fa439c8b7497f8d8638544528e1921220ba438d86f10e3a1bcc15c868918ea35a44bf84031c220a246d484a89c2b0ba470a509185d242442268e14a1230ba470a843305d242443618d72a1230ba470c904f8d8631d27a2c6f506660c8c6ae4ed1806600849044e1985d23d440298e191cbf1b0c6b44e1985d23d4470a801f0db61b8437a82bd08921b0c6c08c37028a0c5c1918d569c2b1b0c6c142e989a20ba4222842f0886111c6bc8d8718f605147a8804f1aba008465e80c91b1f14f458942e985d2421c6c78e111ade114c6374e1180b24df26c7c4d10caa10e42298c7085d31a24268871b0de21b8438e86f30dea0ae417484031b1e12a4144867925560f1c2648fef0812007c49f82549b5319e4370871d0dea01b426683c526fa0344935801f164624fe579834285d31c6c38e86f51ade3244229844f18de35ac7fe8f51028a050468a804f1aa233fc0cf8cb105d205e449f4d8f8e361bc4379840300be12a41e384089a4f037c91d8c0d1a292ef63b28c15158f004c20a498f977a263c0808ac699f33e0c0de834898a706fc2ca816a94132a8c109449d893a23c24eac0f902cd25ee4ea897b14113086076875b0eae1d743bc87810f323f948278154982710ec2178dd88b271114790448d891a164c90642d18dfa0b425f0c35317c12f1e27b856f0a3d2ee60458089010e0d341a887230dda169a5c5c68b171523ae39a88ea91c708dc04580850112021c0478e271c22116c0a988e2971716c41fd8b9096d3006c015821694c70844449458d88b6298c2c64b45852e1d1a59fc0850052006c0438123026a066a59cc68f1e892cd62f484fb12b50bd6323844105e90986848826096171cb42d24b018112021c16d8f8295e3385470c4add8dce4cba56dcdf10c1237f2565c089010e0e245804ac182ea073a55dc089010e2aea3d8c089010e1ec255dc353069925563458954956f00cc01882e495071a2c30f49f1821a16140a649d98b66269e1af8b80934b16c41fd8da918512516018850f227646542d0491183b204548cd48e78112022c86842718d1a100413848a181460a2218fc5f5040a30a2064c31f01920ba4450831d1289228618f80c905d222841908101063a03fc38d871d1222239c4a049918e661cc459a4987863a233a4a2c9d912230c0c07f81471ffa3d448438cf31a36330c0298c851a2a11fc75048a181920c7c18e80ff0e361c7445081011296239e0cf88cfa10e051a064c6f501922bb439d86f501920c7c488831d0e3a2b041da86f515da233c39b8af9112b0e1417640c9863e032438e831d07762512064c735063e1bd4473889513aa0c7438e83b501fe1c6c37a80c9037a0664843924b127d032618e871d076a0a7c03488a50191225637a889491cf0c7c18e80ff028d22563998ad88cab31ec5dc8d8288470cfc66b8c111a0d0c7e18f84232761194e815885a88471954329891108460c7438e86f5112a233c47383b303ae0ab40644963899a4be2473c8e7063d225644a865311431bcc51a48958ca6244408088a10e76258c44a89870d3e1a84877496383b2074c6c782ec914326cc45089f08cab194c4d2431f8ca6108c38c86cd063e269c5cd431f88461c643668653067e195417489631b0e360c690814118f63084445831f132207645b649638e321b3432a82e90de21b6c36f8c1312c605046c08d490ac6347435c805117b2314c9be8b4492c70ba438c86cd12c6287c2298d1b12ff113422984411ad24e6c6b9496398261bc463a8c6918c61ae45ec8c5307ca10e4637939b18e1222e21d8447178d195637886f515e22b2c57c86551b06136c57646539116194c4a2c6f526f5239e18e86f10db61b8437a83230cc618dc18b488b864a194c3798a030e620c9432980ff0202222c4b1894511ce25fc4f88b8a92c70c9419088b112c62c2c4f8c1d305d9251607f8653064a0404445831d0db61b8418b916f0552)) (q (ReplayFast.packedGroup 6 0xec2c581af1681249637986f508ee027c2708123102632943a789249a07016437886f31a0535c613b8bbe9ac309dc06f8bbf8d86346a025c2b9057a012c06d80d319e6407c641404b988e012c36186f10de60ae415e8257177e346c6b4901f04ce017c64b8ed119034a348fd4bbf80961b0c01186f30dea095c5df8d61190233fc648887502e205e44128cb09903099c768871b0de21bcc344825700be102c23b84a9190247ec6414c818de21bd402f821703ca077401286f304ce3b4420584770046095c3598fd7104a47ec6448c8718fa0a5401d80730e961d543d588170476220c2708d710cd2326c05c8c811ede16247d14fd78de21bcc768840b08ee1c6c38e825702e2066c43a8d711d0740fc4094d718d66220c2708c9b095e06fc49f4d618de61bd46798d15190a21d40b88179194a349e02e8122977f012c37886f304ee345402c8bbf1a070f1c9c64bbf809609dc68a805900461bc437986f50d6634645df807300763294091809f08052efe25886f10de61d5440b84e108ee100a025c6c305720af412b86b307b200fc5df804b04ee346c22380730e9e1d544098d271a063462693c27700e61d2c3c08d1b04d6343401186f30dea0ae435987fb102e220c68f84c71a4e35846d2809d02464b4c6528cdf212a1cb419c8d129ac335843608d209a4f16242ce8d2719bd35862368f5908e200cc1de8d170d2208b425984170c56342a693c1a30de61bd40398fa30e9632943c08055024605c40ab80ed1985012e12b82bd05721b0c5df803f07b2008c38d871d0de61bd434486b3095a012c64b8c85088e099c76880730eaa205c4418c9b099e340c64a846d0b121674640819b03463e8c4128c7c9a0711e48a1404b8046095c0258c478d8225fa025c03f188e012c68d4c47807e1bcc37a807310ea1d340b881790eb220948878cb6977f00fc6798d05203e111c641804b8096443a49fc6f10e3a1bd434491611fde039e0428b690511012e84c875a80471bc437a82bd055e1acc00e80e70ec2012c49f80f300460ccc09a813d02120c0c6238d1d1986337c67981ab1fca036c3bf8f77102e1d445df8d1b276a25fc69091b123d2321468a849b01452efe06d86f10de611442ef8d27177e139a623c031003a1bc43798409009600f437a82bd00460ccc181893f026a03cc37887611a06311c7414d0381be036c68286cb1a05311e37a82bd00460ccc181893f027a03cc02586f123da00f4837874b0eea311c6b086cb19b63f946784d618de64e5c675ca1f26ce2842623ccef1fd2335a011cc47057200bc36d86e1127e0af437a802306460c5c1168629060603cc02586f10ec200c400e86f30d66358461b8d71007a247c2048e83088e33aa741cce91fd2333a6b8c6f10de6330c66f8d1b1a2e3f94259843b22521dfc68a8817214642026b0c2bd00461b2c4bf891f8dea247c50f4d038de233cc68491ed19fd311e36d86e1127e0af437a802306460c54181810901e6012c378876101be036c7eb8cc119ba34146798fe50d9600f47bb897f0ea201da011c93f009600740118029188e458468180df01b6034c6ab8cfb191a13a40c780a29a0724fc665804b057a1bd437887611a22311c6b08cfb00de039c018801d0de6053c2048d511a061d2c3ba8e829ac304240ed4c47819a24fc66580f319ca1bd437887611a22012c0118029005e1c6c36f82b9188e070499c8d5b0b4633ec06d8d711aa2340c6b0874b03be1dd46928fe5060640726b8c031003a4aa26b0c04b004600a415c802f127e1bd437887611a2203cc6728c47267233ec06d8ccb035601fc01e806101ce00c4681874b0eea1cf4972812b0782354c29e8d55085a1a447c34d03a47630344bf86cb1aad311e66586db0dc20c546a7822b1a4a274e0ef9104927f00bc49f86e10dbe03f40de86db0dea0af4025806f036e051c199831b037e274c3798c37107124fe36f89d30572008c0149161188e1b6c37986890d8224fc26692ec99d710d46b9479b8dea095c05780df01b6034c65b8d05192e050c1358d5719aa34ec19183031fee1dd43cd8d1a988f008c01486db0de61b7c435907525d9274e4e9804b00de1bd4378876101ce0af468e803d16ce0c0c0a68cd717a23fdc7bb875100ee012c018801d0de21bcc4bf84090d9635ac2238d8097a30c0c05b80af0362440c6b1830d1a5d2d9e37a8333064635624e9c04b00de008c01486db0dbe15a49cc923113a6458250ac0df08a249bc272498f8ad60cfa025c01d1ea2012a2b5c56b274a15bc525456b8de615ac2b98a348847150c29f8cd885d31bd419983231aa618ac692404b857a012c63a86cb12fe1b2c63d86f50de21d84631801d00621bcc2048c6f0c122d9c39a8bd08097007401886f10de6102417482bd17ea317418186f50de21d8463180e7004600a412b8c6f00961b0463d8609175a31e40d98ff70eee1d643ce910f18b209ac63381e104010ba621186c105d1108e63080e3057a2fd418180e705721acc21180f30212317462f81ab1fee1dfc40b898f142a31e25fac6f506662fd250ac109142a038c01180290db61b8437a84e109ce12bc2ef80d118ee070409e831517eb0c8c6354a158062007437886f308ee102c0518c6f08fe3162211c4d1057a1a2435984230d8224fa211cc5b18c2038c63c88830bb2204c40a87790f32) (q (ReplayFast.packedGroup 6 0x198c36586391a7610ec69c415581321bd415e807106660c0c013826b003200f403780230de6052468c818902fe009c03786f5057a01c404c80190666052437980231a320624181825703c2247c06d8154923f33f466081d319b90556013806f0dea0af4038809900320ccc0a486f3004634640c48303007a05546668fe919cd055600c81e1004e01bc37a82bd00e202640a486f3004634640c483330606095c0aa8cd719de074e0e98fe482ab00640f0802700de1bd404c81490de6008c68c8189007a095c0aa8cbf04721ebc3a78473988e01ca0aac1a7004e01bc37a82bd00e202640a486f3004634640c4817106660c0c23992cd0f2e1de40aa4473834e00640f086f5057a01c41998303007a095c2ef856b025e1ddc7bb90070ea208e4039847319d91e6e0408b448f0f07841818fe50eee1df48038fcb04721e6a04cc0710dea0af40a1813506660c0c013826b0032095c04c8cb91952327c2b581e10f0e05c40c28ca11fca40e43be83391f961e6e657830d20ce329a3c3d33326c206840dc8ca1025e32bc0e9c777200e08e204cc0710dea0af40a183330606009c1358019007a018412b898f1a7a335c04081e101d22f447fb8777200e1d0404c933326c206e467782391ac502661de86f10de6026404f840b1ad60efc1e08d751afa1a4c3c84071804e01c415e81d30dea0c8c04286db0dc20c5418b81b91681074e37a86f30046009c03888c104d6021400c86e105720af412b8d3503c232b43cd8171030a074c7c18ce501d6247c6a782390f0e43a248fc6db0dc20e4c18b806b05d91e6e37a86f30046009c03888c1195a09ac69a8019057a1e6c3d6c6cb12fe2dea3cdccad199603a4037814d03c202040fc806104ae355c3cd81db26c206840dd81b919ca356c6a784b5052e1eb411c48c1831e3462038c07119f6036c00c802704d634d40f0803d04ae41bc3a687550f3a205c100891f275e23046a8491f8d6611dc4608d511a06126c6aa8d570962138421d8e111aa5230630486c11ab901c601380230de61bd40388d19130d01c615e86f506460c0c3da8019004e00f40378171028e06240388cdd19823f947f48f7701be1d443b1cd0500ee11ce365897e80e300f42398cbf034601c2239c1a500e105fe6718cc719ee036c7f441238ad62b4c4604027803200f415e8c47004e037c039874b0eea048c0bf86f5066611cc1818c7d0ec6050c641812918fd1d8e2398c7d131e3262239c6f506660c0c09e8135193231fc4928c8282ff247c6464123804e037c6238019007a01cc3a68759057a095c8fd910f08ee048c48f847282470af4623825710ea05c401380df003200f4039874d0eb2443c8fd874b0eea1a2438e81f90512008c37986f506660c0c0bf8763024604f409a805d19fe35ac66789258ad606940974763988e095c01380df23f611dc00c803d00e61d343ac910f0de21bcc2018cb082ff05c423b871b0de61bd436f817902ee24943b18cff078e05fa492c6f10de64d842018ce888e71bc437984031aa1009e62386890e3a00640fc828900461bcc37a8257004e11cc091802100ba303406991fb08ee1c6c37986f50dbe1b0c492817f8cf205fa606c6f1192e324436591ed1939163e3998a4288e705c443a858e82ab15ac0974027804e1b0c65b4027988e0af412b86c3004d012e1e68f4a804f325c43a817102f205dc682936119d90066623847301be009c0aa82671da21bc437a8b6900960ae43598c81192a323c6488c0d0eaa205c27084af096a12cc64d80191df9323e640802702aa1bc437a805f042e0794643868908e6134438d86f304ce3b4420584a9004a037c5b4804b099224fc99c8c7f03424a5c6474c958de21bcc23b8c95196b017c2054c9588ee3224648803f08f2325436084c9193a11bc34891e524d6321c64981e3052a441a640c473004e05541338ed10dea008c3798257190232d423f887502e220945bd8cb0996b037c8fd4c8181be1bc4379805f190111ce013815504ce1a2470c8472977f034c8fd4473988e11ca492cd6908fa35ea239c0270b1e095c06991fb004e11cc2c7c6c3192d11ce23b802702aa099c768802304ae11cc2c7892508fa397a492c6f30dea21d40b8882516f632d22c7c71b0de61bd436f817f02e221d2239c03904ce095c334869123ca1b0c6968d3b03c60a5411d9059250d05fe2378bcb08e603340bf81670b4505565df8027190a311c069825723f611fc68a84d10d82163a013c2771ae2009c0aa84471c2234520aac0271ae2358413b826b1a1a020402582b9124a05c40c2818f19be329401d80eb00da021403084cd175a01cc89f93391a3e1d2c0d08cc31a2612d43ba8781100205541b68ff6924b009c0368d711ac209dc1358d0d01020214025806100461bcc37a82b91a32329401d8925003e13345d68c37227e347c6858073034212d414a8fc6924b028c013806d1ae2358413b80850096008c3598925096a2eb468f40279ae209dc01186f30dea345c21d802716f6329468cc05502452dee37986f516f5009e13b8d170d66008c0258d611ae2009c68a83bf007e10ec259826b1a1a02140308171030a063c66f8ca501d601cc7ef874d1a264adc0dc8d0b16831a7c8314027887612cc13b80850de21bcc02c8d031a3224942059139004e05c40c2818f175a337c6528d1f01d6) (ReplayFast.packedGroup 6 0x230c9cc4023808e00640948c7700e2318415c8023114a23e49cc402380d604a40388019008e318415e8bf500461a240918229186e074a091cc7718d61c7437986f51c2a230448b812283a7011c00c812918ee31d4638843718d601c4630888f18f61a6c38a856b127e4dbc5e14129808e006463582bd00e231845fa86db0dc204dc62d8317062a01ac0dc893f0252032429e891282531b6c370831700d612fc6d4404780e21bd415e804706660c8c67d812902822d9a094c2bd0dea011c191833300e233ec66590f5195a01a419f85430a82354c6ad809983760262023d0f500e2011c09f81451946263c683404780e2011c67d812902823562094d0f5008e32b4034833f00e233ec36d86e119960c542a185410372354c6ad8099899624fa023c04721ea01a436d86e10e3a1a240a58317062a08040dc893f210e3d448d38289003e10b2023c30321ea01c401186db0dc21a240a08cc1062e0c54100908719e6328c38d871d0512067c8e88cdd24963f94856804680e3006415e809906062fd487a82bd01320c0c37a83230666071438d871d195a01c40cf87ad057a1bd404c830306460ccc656825700e232346ab8ccb184e1d743cc875b0ef205e437981a5182242ec29e858716cd01c615e8099060600640384099838a006415e8257013201ac361860717ea31d462e80e3034a074c0a38c5b061a44cc074812918da31643bb826b04ee401c6338c6303c21e6c11c84af096a317c49f81bf18f1074e15e80190c0e31743618c7517ea074c04c806b00461b6c370871d0d1204f418a82e90f0e1d8c70a4787845230da174c6db0dc20af400c860717ea074c09e831501320af400c860717ea074c03582e88ec7069407186f30dea021468c818902e2317c7f287790f2e073c7b585d918f1181e04c82010e3a1a24303915b210e0a22303c09903a6051403586db0dc20c547a8801f186e0ba630381c105d1181e37986df107110b634d8b23070e24fa100c05104010ba6267893e83a707140e982e9066f43d40a542e9838a053a0e9c099038a006401186f10e3a1bd415e868906660c341748c5d029231b499f8c6303a61a6470a41d38de61bd412b826b1a32319c0c481e103a6317a174c6f5057a0ccc04c86dd0e3a1a2409c82e919720cdc3658fbd12fe32f465890871c2a08a48af8ca50c122eea19bc13901320ba464f81a5197201ac36d86df196e4e6429e85610ac604bc2658779127e1e5c0df90bb194205d48438c7c85d304e412b898f210e0cda0aac4cd02a9080637886f503ca085a0aacc370c8200cc21640998032095c04c8c6502aa04e46538cc52266421c6434155857a1b6c37086f51a4a0c5c1914099857a095c04c820102aa0ba40a28763226604ec30347638db61b8437a83170646332a303c6db0dc21bd40a28317064632b2174c6db0dc21bd40a28317064632320aac20101320af412b815505d115260d284738a8604ba174c6db0dc22d9c19b8139062d055636d81550dbe158c9cc420182aa026400c86db0dc20af412b86b317ea31746388c59062e069406a913318b604f463b8543025e1dfc40b904f02ff12cc2ef843709c9055604c80190e361b6c370871d0de61bd415e825700da0554199831b0402317462c913318b62cfc09e8c770d8631d42ef8c770dbe3dac405817f18f1080637086db0dea0af404c815506660c6c09c81450d86095c19b81c50e361c740cf86f305d2177c1008c7f193e05e419f89990ade26ca100c5df01c601b436f8257099a229449f8f6b037a202c10043379932335c8998cb885d3325c65b913319a908060e2820101d244cc92590231935080665d817f8a8228da0aac0190db61b8437a82bd04ae0c5c1918bf5191a332c89990f51959026600c86db0dc20af40aa80990dc21b6c37a82bd06660c6c00c806d04d6133449f81bd210e3174633831918bd0556360897f04d6006415e86c302aa05fc361908718ba319c63a8c71034a0a5407184b3255d05fe63d8d3f19b6360c6bc813901020a540d280e30966009c65e41558db61b7432286e1062e3d1417489f281330c5c038d08717e9009e074874680331b0404c80db00e21bd415e833302aa0c34181802704d6006401e802304ae25fc91d874b0e9a1dd47f0879d02fe440c9d980b70c52077c8338201198e34fc315812f0c1234e429e85211a6d05fe37986f5198a04a47f28ca719c2062468c409980e21bd415e833302aa0c3404c8303004e09ac00c803d19ee33d414a906722063f8406f874b0ec5055604c86f5057a01c41998303003200f40aa813d02fe33f46518cc1036203a47fb8f770ea21b044bf807682ff1b040bf80710dea0af419b8ccd052e069c06d801903c2020437086db06660c6c0358027007a095c4bf8cdb24761d2c3a6877b0f561e742578239040224fc65f8609037e333c66c8d030972334a19bc0db003205fc0f080810dc21b6c37a82bd00e20ccc0aa831b00d604f4181831d007a095c0d28473195e1e1c14b8ca10d8225fc65e923b0e961d3479987ab0eea1e7425790251fee04bc0ff8201127e0cdc07890190c0e06fc3e18cbb0a921d12239c0db00321bd415e807106660c0c01e81291eee1d44239417f8dc21b6c37a82bd00e20ccc0aa831b027a0264181802704d6006401e86f1198e32a467b812901b63ddc3a8807312fe)))) (q (q (ReplayFast.packedGroup 6 0x37b403f83191b2637d4148930d1bed0a060ef812d1bde069403482230f4a3ddc0978ff70a8e46cc70380871ed506061408e0300ce04b46f781a50966038c10f8df3060e0e641b482b90fee0bf43be87790fc21f4c3cb8bc3064e07346fa81ed054606040a8807f017a0a4c6fb901d11a249d431486370cf2382470084390786105a0c0c1810f121f548a6837085fb04b46f781a500ce04bc7fb8547001646cc70380bd010e06fc149907b1bed0ae60968def01c606943cc85e103a1087e18381df0532087c3d290111eee3fac142c00b1fed0a06183812d1bde0e640d282811be6077c14c87a3043d0a0615c8307025a37bc1cc836903f20c741ec828505fa2d3c194836f1bee0ee414086250d1a19fc4e08f970f590a060fc897b050218dc8f7436f853a4124365919f06ba0ed2194c3d903f23824311843323d50a1618e812d0f0e0ee44f3412d827e1e6c704836f1bfe0504702843d01320a146fd8df9025a37ac18389e8825b1e6c70481411c0a37e41b78dff0826380c7de8dfd01320a146fd88a500d20c0c1948df11bd606c42a18473025a1dfc6fb87fb053a3e3489a8e0686530c0c1b78dff0f3638240a08e051f7a37f404c82851bf601440f28c331bd6180c0d884730efa20f4194862911a10dbe04c9079186d0ca622487150cb502666f980991bee050470288391bfe13344c38df503c60a443cd8e09114a01a409f8deb1bf20c241b7821f01a21e9415687d11bf60e5c19448398f3638240a08e05052218ac21e8fbd1bfa04fc6f58df90a860c248014099828237cc41c809907620eac188409990720c0c70280690f3638244528bad1c0e0a8416182bf0d86095c70189171bfe13344c3933917ea37d46fd81b71bd6078c6f68541013120e670280690f3638244528bad1c0e0a846f5854110720b0c15f86c304ae380c48b8dff099a261c99c8bf51bea37ec0db81e3061602646f648399c0a38241d883ab1bf237ec182871513e91e6e4928dff0f3637ec41c8df71eba0a8436090f11bf205041618e05072a2dd46f98299060a37ac0d88473188f43cc3be4b7586ba1b0431b8e150d1a1982492cb751ea120e649288388f3724943cd8df7107320e46f5479b855a0eac81a42859ea2007c154822d050a18dc70442858552007c11680531bfa0144323828515b624046ff843314310a1603481b9114a0aa4142436f851e06840dd81b9036e381c6fd8ded1bd60e5c19c830723660dbc3ee87790f35261e26680690112490c1538dfb01a20a640d081bb036e37ac703830b23661e6c3be87e11f964b0c6f8813f1bf2311c4c38df6988f099c0eb82be8f373ca43cd4c0d855a4c1c266802d01a100360d88063061600347f5900d20220044113400d8016003485c479d8c8237fa0ffc547168103b603487a10f4a401c3ce8f77025e04ac184830b000a03b48d98dfb010e3ff40de91b51be203446fa829f03fe37da5fcc013002a04ac7ec82208ff31fdc3fc8f771f9604ac008822097eb01a40684bd1a0fa220a5e1c081052e3faa5ddcf711c012dee8848f4a96cf3f4c03c43cb879646ba507cad3141d2d160d28dea96831cb47034a0f89a211647de84a52382283a591c28d051e0a446fa91dd1be52b4e21782b8936b05146fc839f03a125fe0d98dea927f151c6f547ad84b237d2318cf6b136904b63d68df3025a18c405880b7017604bc7bb8751208e25fc6c5412d8fee1fec7bb875524c21524096812f1bda37bc00280af036206cc043906f1bf6381c6c582a9127e3d0470489171c0518c63d68df30c62362c06e843f208e1d2c3ba812d025e004c05c84148c6325fc05c84bb025e381c3be82ab0c621f846fd8987872e0dd24bfd27105711eb6148830903be4b0c98b87a50f523f847bb87fb0e9649842a4812d025e37b46f78013000a02bc0d881b3010e10548378dfb1c0e1eb46c582ad1e82380a41cc93f1be605047de8e051bfa20e4148897f13073ff46f8497f8612077c96193170f521fec938493f855e01a420782ab0c6e47bc116823123b605046fa802b05ba37c41408e05027e09646f58543138e15947b5916e924b37ac2a1879a923f037c039491788261e6a41cc13f1bf1104e45287ad00d212cc033891f001e0f0c70088390992245c31584131be60aac06881a1037606e47038dfb0ba23d6c6fb813f124a37e43bf87151062160a48bc7ad0966245c20d491f8f5a12cc41c8415122f150c6f54839914a1eb403484b30fee1fe48028f771f96204c48f89251bee20e448b492580d204fc1508bad267237e40688e071bf606dc6f591b3060e3b6a48fc7f7105e1eb42678e070a7e174409f8df90e2a160a48bc0e50d72139241cc5d11c0e06ec068828d054e0aac6fa8df303c618ac11047ad887610dc6c5879b828238123c3c9831ea11d8e7f28dec8c6702049584631896e12cc7008e0301163d02303c59d1f0d15ae5fc8a5c8aaf01e46c5442da0be37aa174d15b1be90ae67de8dfc84731cb46fd42019c823d3a0ffc1e104b207fc81281d3a2e2405a0adc6330c6104d609a8dd508763c5209ac42f086a378a094ce131c7d048e2ab85530ddd026611c901b24c101c61ab8cf8808f16bc0ad4023867208f200cc01900e2011c6308023026a050c62d8c7718ba0cfc2a1854118e231e4036809880470af400c804717ea1b840948c770046) (ReplayFast.packedGroup 6 0x3b631480ed1b1604b46f780991bfe001c70180031be60334213842b23160f141e7853d1c02129404191c11bd6305c6fd81bd038237b42d48e070b162ec2076c629013237fc0668181084e0f140768dfc8303000c6f98299043a37ec0da831881db00fc32d4099813237aa062c42f21c102660038e030966000c6f981a1013237bc07180c50a8e381c0e081bf004737ec6f691b305320c2c01140c581da37ec0038e03013237bc25980e317fe362c0628e05000637cc7fe81451be237e4184828081db001c70180991bde12cc0718bff1b1603147028ffd1be206040a28df88133001c70184b3000637cc04c81b7037606e46c58ded1c0e37ec06f854710fd03160038e030966000c6f98543018a37bc04c81b70372362c6f68dfb01be21fa062c0071c06068407185df018a1dfc3bc88170f2e41f40bf4007800e37dc36181ee818b000c6f98549083218fa003c0031be60a440628e09000e362c0d080cd1f7a3d447fe8dfd15b600846f881df03de206450c84331bfe3d2c7a7853d1bd618a4076822083df033427840c5800e362c0968def000637cc0f78df70522038406241ef819a43aa062c0031be60dc470380c503de01fc0058ded037a37ac6fd821b0616087a1b8cdeb037e37b40e08dfb000637cc1859029043f3f6410f40c5897603146ff421f9bf6000c6f980071b163ff498a8df083df000c6f98065034202f47bb8deb03de381c0e081bf1bf640a46f641ef800e362c7fe8df1025a37bc0018df300ca068410d91b3037a37ec10f81ef182d086e0038d8b000637cc0d08ff702560c240f7c5411bf2051470240c5897238041e69306800f001c70480cd245d001e0018df3018a036c6f781b7037237ac6f68dfb061607bc882877d1eee001c7e5875106e218a496240c58bae000c6f981a1018a37fc315844122820a646fd8419036b3f5403c40c58e2a380404180031be618c470385d70342033406280bf18fa06d47028763207a411c8378dfd1be200dc003906d078a3d5c38585530c5218ec377821b24ee3c5c14a8df7239637d23b1c0031be601940d080cd0e96474c14892b91bed06d60018df30c62381c22a80790e961d3c3ba81b51bf606f46f58ded0a8246cc771465b800637cc03281a11fce01fc6f681bd0cb51c561e680031be618c406680cb18fa462c7b88f7b0c521c546fe803f089a01cc3a58fe1200237d433c8f8723aa14240b2875383e609522ebc0b30c62381c25c8e010bae11346fe8715890e45622ebc0b30c62381c25d8dff0bae41a2318c0031be606840e086308cb710b46fd463f861637ea2ebcfe10eea02ec0018df30bae18a41108225002237ac1858dfb037207046f78e0710d212e429e8bba8baf1dd405980031be606842eb86319bf64a5c6f545d7837206f40e08def1bd646cc7038869097214f48ab8e0088e7038406e841b9bde04b46c54419834206f40e08deb23664b8c703441381ba411a1b8d06f00ee037c22684411c0637f47ab8dfe83df06dc0f74319837a07be3b18dea80070c6400f8f5103de000c6f541ef863237bc0dc8dfb036e37b40f781ed1bea0d4419c81d703ff27ec39d89f68007362c06d831903ca07b46f88df5007a41bc3a587530eea1f040ff8dfb000642341b841ff834206f40ff91b302550e660df872e8633032c1168637186e37fc2098e09019608ac1818deb0832151c70381c1037e06ec6fd8ded1bde3f94001877d06321f041cc8df68833032c1158deb1c120c0c1168629034204bc3bf8f770ff61d4420d8d8b088201dc00484188837032c1158e09025a0c640a28def1bee430c6fc839f1f7a28042198dfc8827032c11686371c1230dc6ff822b060618a40d08e05087a37ac2a1812f0efe3ddc3fd875108324c9c0048dfd00ee3ef46c543719c120dc46fb43998d6e22021cbc54708350dc606680cb0d8218dc87882c30d6247bc1ae90da804701fc3a3400386e2362c06d8dfb03420334065806118fa000c1818fc31be200f48a7822b22b641bc314863f0c8207746fa874b0e9e07c46ff829717861eac89b84bb1c02381c9ac81bf0cd2008c6f640039b16036c0d080031be200f47f4906f1bda1d2c0df87751c0e04bc29e854702aa37fa001cd8b01b637ec5bc8dff0882000c03c8e070e9606fc3ba876286e3362c6fd81a1019637dc149839706060dc21cbcd8b1bf60e6c14980db267a37c401e91c304ae09646fa81ed1e7e3ce41278dff0c5219e489b8e0086e3036c1cd904506e9000e06d81a1019611042a384bb00062ffc14982971c0637dc6fa86c306df099c160430d81be1dea0ffc02b004a07fc32086311bfd07fe29e8033085207fc6ff42e98c8210a2093c30300de019c25980df05d21d2c3a787f11fc2049c6f583711be60c348f78dfb06de37d21b8c4410c56449a174c43b01be01e2093c4b31b16037c314843b00ce218420d800f0012004c039874b0eea0e5c6f5854706e2381c09388010e5a37ec88b829705d237ca1cbc3031bd60dc62a18ff71c0a06940a18dee86df06c45e14319853a08b47a88e0900a2014c480831886531a64161431980a637f40288adb143210cc3ce42fd853a469215cc4b3007a114c48f8755102e037c2678e070d6a175a151c2ab099a1ac2140c12d1bde038c03482810c5218ac7048a0f1c02132404582ad1ed6034470381bd0a8e)) (q (ReplayFast.packedGroup 6 0x37cc6ff84b3030201dc0058d8b00c20a840688025051e37d433c825506fa02646fd428f8966002c6c5843b030201d614a8074850b0a6c1b7422180461b047044201a3ca3f0c32e9152825b01dc6ff800b1b16049c7018181087600462648010824f008c11340c78876247a03bc0231c121b0401186290cca3822011c00b1b16000c45280230c5201dc6f9806b082e47946f880c71bfe02f409640c7853a106203bc023114a000c3158dff05422672011c0231152008c036806b0c8e2b7403b80c70e1a0c5c1d3870d00da01ac3238add062e37fc0058d8b024e443470140c7804601ac6f98deb018e22746fc40c7804601dc06383a7065101de0058d8b00d637cc03b8dfb05320f420f1c1f1045904b615c8e0280f7110403a4023914a002c6c58003017a0a84701802301a1004670090550ff61d540084023899238042668dff20aa1fec3aa8453030200462ab800b80f618a40118dff00160044704407b804637fc0058e0900f637cc315801080f741e4468402380f637dc26688a5025a37bc034800301a20a3415582a7055a37cc6fa8dfb03c6008c314822120221efc8468982804704b46f782ad1bf60a9c6fa807b1bee002c70482ab1be6080470186b911021efc8089067061637aa008cfbd1bfa10cc7de800b1c123ff456d8a191202286a005c00b124a37fa005c4891c06283c70084c91bd6000c005853d0a8e381c008807f050a37b2008c0231bee2c8c6f58063025a37bc0d284891c0606042598feb0ef2002c2a38e070a7a0a3c7028a0f1c02132400181451bf2173c2ce872d236644746fd400b825a37bc6f584891c0606040118df7164612cc0d2800b15a62ef2005c0231bee2c8c6f584891c0612cc0968def034a060460a828f1c0a283c70084c90102002c0078df50256107415386790ef218a435887970022381c2ec89b4851f12cc0d284370a860a3c0078bbc851f10dc2164023a1f21224701800300f6008c1478dfe8047132401144898c8e089a216c1a50a86003220dc4b3085e4172147ca0f1c01087e6ff8df30522019c0c084af0992133c7008e0701060f0c10f841a83db132470084cf1c0e087c1e1808300ce060425781ed1bea0a3c20dc97f1fd6401449f8414883313340019254882f000c83143d19bd606c421643979eae37f21bac5f10c490dc631a8f55260e1ac432f83d10cfe189213ac3c5260d089e70482258d7e02d626184f080ef22940c08e0300060dc44358dff0882036c6f780b3016237ac03b85430a8e3814703814320ea37e40358df30c560c2405a822480ef37ac45281811c06000c1b8886b1bfe110405980af016201dc703907500d637cc3158bf90ff2105a03bcdeb114a0604701800306e221ac6ff8441016601dc113839700d618ac6f9407788821fdc3fd8f770eaa4b940028076844f000c0c08e03114a11cc05e8df6817737bc6c5822706ea37dc361823900da37fc25b8e01016602ec05c806b1be6420c6fc80c7095e31f418591031be20b0413a82790e4a12242774227914a000c11382a120e90dd603584191be5089e6f78d8b1bee0dd4113441990c608e21bac2ab055a37cc4318dfa86e311cc1508df68633131c55a42858b3a173a115c2ab04550a062668dfe844f000c25780d0844718f432186ee826304c47bc8f36843f10ec5698d8a843b49cc7cb835084370a8417680d1058607be267924681db06c46f5407b899a000c1508bf5003601ea05ec2a1202502d63d48fe10ff61d2c20b800900ed026614c8deb03620c2c74b839506ea1f743ef8779050a02f2011c2a117e9004600886c11bed00460968def168a260c0968def141e380403484c7011612cc0c08067000603447b582a71bf637d41cd8ee0801b305420a40078c6a468a001c1a1000637cc0038e03013237fc0c08023016a362c0968def001a381c0e081bf1bd637ec6f691b305320c2c03f874709a612c48358e0100220f348c58f710d2217147b7400d9bd6001c70184b5016a362c0968def030202646ff80031be6033407681bd1bf60a64185800d0c5210ac8c5853d1c02020c72a40ed816a362c01180071c0603b46fc81451c0a3ef42218dfc81db000c6f980b51b163ff46f881df1bda001c701812d1bde176425a80991bfe0684066830921a61df43bf8fcb0fc6088c314842b231614f4700858b0b7902d601180071c0602646ff80cd088e114c6fe90ed1c11008e0038e03004612c470084b51c0e02646ff80b526b6381205ac0031be6001c7018023096a381c0e08dfb1bd60c2c0dd8def037e46cc04c8dff096238041e681810bbe445c835877f0022205c35984e708ee1e447ac86910b8a10a2011c0071c0606840118def016a37ec0de81c11bd646cc70385d901da38142a0812b0efe205c41888830e62160a076c0071c06060407681ef1b1602d46fd8deb037a37b40018df3028a37e418490d30efa3f2c7fe93b31be102d60038e03030203b40068dea8023032c1ca839b058637da006c0031be601940038e03030200340d082991fd64044185822700221d1a006c0071c06060404c8dff000637cc066808300fe02d47008ded079a06f46f58dfb001a14f421241ef804637bc0038e03030206843188e070bb201e43a887550f32205c5e841b58e72220a011c0071c0606040018df3034206dc0dc80231bd5060606f80e30835) (q (ReplayFast.packedGroup 6 0x25de5a8897702022aba560c5090b861c1c2b044d3837a134a14cc299052e3aaa177d21305dd1e4628485c326421c1c397938b037a27522b3c5090b861c1c4bf8567248a1a8c3c847538dce1b84376875295731ccc3988c1e956b1b9c3769374951716f42d340818b7613540404a818b0a2c4a431c10d023200d23d6c1a310c519b633687ac94f3068c7d14489807e12220bfc0e302fd251621c8c1288c7118c4a24a2781ae475a507c3571d0127de25b8d9487a31b741e840c589660312151c64105451c462d8871093cf0af484749c180724a1a4dac5852655267629f8f8c930f05cc7914983865e430a456c689115925fe2d5916292fb063c20b44198306106249fc67f21ed24961c58bc8923f1a24540491783ce4dca486c35d173923ee3448b08903f045440f48ad86ba2a2a454c5c912f9227632b9384910b0f141e7853891074b1c54748819ee24c2c254487f8cf613349a14785a4ca1e1404a412d8b3a04b2435c05b1f65218e06a8ac090c312448c48fb1224520f60d592189073075c1dc409184b60242416c059078e124420343a387461c9209ac59d1edd02ee05d8135087e10dc2188dd2817702ec416844b0886376a416cf0d08a2374205dc0bb1e1d1ffe9478ef287a31b8c37583d08ff30aa411847e38b8616ac991879122c51f7e3ff8f2e8fbb1a2488547ad823a1a3c7a1459b8dda1b945ca859b1e791ea611691e50bea18823d2c381076515261af85488f4708a40fb479d8986002a05dc0bb1e41031e1ae80c68a470404291479b8dda0b6c16e816716dd1e2602f93a104311dee26192b88edb1aa406847698b6214ca3b1ca9510491d1e2f78a788e732adc884471585960bba385c6850c4108ce1c082328dab175c397469785a62432336c6811e85196e1be85d717290dd633f83748c870d4c9aa44e189661382022c04507d645a4049463f83fa21143e286d50c1917e61f385f88c7b12cc5ff463b834a073a31cc6bd0e4917e616585f88c672eac9a582ec8c63192c94245d7876a2eb41d945bd82ce05b40df85a08aaf382c73b45538aa6155c5134583805e00cc91e89550811155e8f0855307c228622a9d31923c1152619791f68a230cc470740b38afe20ac41687f10f2e105405c80b3039d143e25d85d50a7e10549d4857e89cf1c1439744d3a0961cba244c44b1e3a403c725448181d61db219dc66d24060cea239c35d0d124c92216c0f302d1106607981b702d1105e02a80a287a3442421443978a22143c7a4436f95722d1c5764341854e093219cd1650c450ca634482bd0d990c2e34b90de85730ff497d429586b645fa147c36503310a0602d8051029908e67728ed306723a2a119c35b05a6418419590a107660ed4189805b23cd089e25684a9078e11d2110cf9726c9087e960834883db12f424584708303022c2638efc82631c841d9412d837e2e22093c6e50dda0c52076c6f12511031e15e83b2817704d42238ddc81330d7c1a981668103116c240921a80f70b2c0fe8341046e098c0bb82ee80ef14049a9406d8b0a45da035c10124fa148a012c68d0c49008e3b7810480231bac371831280170ab48e7400586be0eda001c0051bfe000c6f581b11bf606ac6f6808700da06cc7b58e068007002c6fa8089000a37fc036800326860014140400b80d6380c01280051bfe008c0088df30522002c6c5847300c202043198feb0c521d3c5fd90771bf901ae01280051bfe01b401180111be60a440058d8b08e6018400184bf044e229406882a71bea02040358feb0c661d3c314912b072d01ae0028dff00da12fc00188a501a20ab4035407588ee42d2035c0ed1bf500960128e07004600446f9829108e6002c6c583d10471009601180111be60a44239800b1b160f446fd80051bfe01b400184b50972380c70082ad1fe9001601280b9000900960088df3004a380c035800b1b16008c148847300f6089a035c62b044d00160128e03004600446f982910016362c2398deb0f4e37e40358629044e110403d84bb1c0e02ec03a823906164b143d28fe11eee1d2c92e80051c3501d62a181431c0901ae0128e03004600446f9800b1b1611cc00182270c5611040358df516ce4002035c8fb260100962078023002237cc148800b1b1611cc001821f087612cc0128df501120a9c0688deb00ea22140354075836201dc6fd4025804a37ec03a8deb00ef06cc5a04075802237cc04084b30016362c21d8023052211cc035c061208100960088df3010212cc0058d8b0876008c148847300c203b4820401185560044701806b00062294809401180d6008c0058d8b0006009470488a508a6034400884cd1bfe07b426784c90466381c700830312fe37ac2a381311e6e00143fd8755018d0046704879d0c52002c6c58453004611cc00840258c6e01dc6ff8023000608b40f69254804737dc0118e09004a01d46f9829d00ef18e420c40759bee00940368003013201d470181811bee00940368077004638240018df501020a548008fcb0542049c06884af0996381c3b48dea824f18d44564099899a3fba03ac1271bed009601180251c121b2c09684f0804b37fc03b8e03004a38040058d8b20aa1fec3aa843b030201e2012cdff1c0612cc0058d8b0876060409680770006022c8318df30442009404c80751be9026614d82c2804b04b4001808b20c6) (ReplayFast.packedGroup 6 0x358e4528baa9ac33f443974d55a2e6101a6a7c8f7062d3256327865f1e012ffe05084a48c671a7c319488986fa2aec00281d505d9190e5d18b948b37166c44485a085370df455d82d5192a0cc42888643174e099c0f3829b03ae1db41274ba1924205a41718ba0916322c45ff4bc391622f0a134c8b104d10f5e45883d697f322c45fc40d191620342584c8b1161121ae458886a96cf22c45b348639162218a3b6c8b10ed91e6e458879a8f3b22c43ce46d591621b5219cc8b106710e5e4588396830322c40c045839162160a17fc8b105fd0fa645883e8861722c41854633916218ca606c8b1181934fe4588ff4879722c41e54d3d916240ea05ec8b10179086e458821a801722c400549279162249a69dc8b122c934e6458933a9a6f22c492c4d35916244f268cc8b12601344e458916697fb22c45fe4bab91622eaa682c8b1202533f64588fcc99f322c489242ed91620bb25d6c8b1175933de45890aa99eb22c49b64a9391622a4a34bc8b10d2d0dee458837a920f22c448348f7916223da677c8b122b933b64588f1699d322c48a34981916226024aac8b112a9339e458924299cb22c477e4ce391624ce2670c8b122c1337e458913e99bb22c47b54cd9916241fa66ac8b120e9334e4588f9e999b22c47b64cc791623d2201ac8b1006933164588f3a904320845e3454987021522661c707248933069d686cc96231ccc58848959162481c44a80c6997f2ce400c8b6b2472079c34993729977016482b42338e1208ca50dc5e90b190cae1ad832a8c97192c50d4bc191622f02195c8b1065523a601788e8996f100492d8538995f0fd43b44ca9886a3b1a653c03d254d328e1df83ea85f3082c34682f899431a1c5ce419d86a6067264fc4351d3109960478264992b0b545c44c818cfe1c9263ec5ab23012dbe346910a96d70d9404f8b5f8d1e0a2a4f9c0af00e51ee60d481ce860f0c1c1828e688cb72dbc761407b908621343ea87b90f9a01ea1ebc35306fa431432d422f8e662f32068c3d7114a464c16c86ed18fa046c14a835b0662034429c805f006a2bf488840d181a20f5c4528c950236464c375835b06623ed463e82951f5a1bcc38f85b10a5a187c10a80211502191411745a5943e29443268a56845f0d6c1988fb5052a08bc375861f0b4a1b9c36a8b5f11aa12142798885128b323c50f4885928a379c6e08f2490ff1be437e89f28e231ccc51e40d1914a2dac1c1838501a20bb4356866487af22948c982d90dda31f408d829506623eb410480350e220f5c44283cd0b662dac38f83310dd60d6c7da82951f8a2d7c1dd81d7119621fc643931e96bf3ff45af814696d70cc48c988a50dce0d6c36a43d786b6046c198829523261bb43758c95114a082c64082d918fa082401a87110b0a3eb47fe8b6b1ed6051c0ec8fa70f3a002c73c83290d5213241eb83d9191e292c52d8a3b143e29040408a2c992f1ccc5244b6b8dce1b52322c6eb0dce1bb45b586449903199c3318ee71902031a64ac11b06620a547fe814c991f1ccc3988a48990f0a943a94945a56625146f04c818d36002a63ec2d723252a9616782cb154931b634583fb0b624b2262fc5b30a7530fe0a08fbd0a7530ce2fa81e50c41307e1c8934a982f1a4c08e4c158e66285a206c40d13b905d660a817702ea392260ac00302e63872134c08704d1304e3798bb71b0d2ef671c81791d25293e38e83ba890b2ef4242931d149d2ef652e931b143d25be0ca811d02dd164e2198592801f3c6c793842f1e5500365de800f001916662cc84c712dd087e10f816e980f1ccc61f4bff9e7614e25fcc8630a6d0fbe28d804907dd155e70585571c1a11fc73e4a338ade28ca5e8c52b1ed120964128d270c492f262088af086a301cc4e0803b0005087e10f8350978702249a24bbb8876409a5d8cfb70e2d2e76379909c97130df41a9834896f30d0c4bf49499296192c4a44ad395a63d9a5bac1a90366398a5b7c3091ce511ae029840a837314242b0406988d601a40dc838303b52c2e4e4873313a11696028911080d306e403485a5114a03422d2c06901861db2235c06902a216bc23585a50116002a2d2c5af161511ae061846b1ed616925b3cbad0e5d2d7e0dc83ab053e0e4c1698709062d2d4615391c8969f06540cf85af15652d1e7fe830096833de441e4a5f80764c0a2ebc9f720ca3cda195d24707020cac2eb47fd89524bfc25144578ada3e4c3fe8456918b19342f2924c8f1f15c427d85bb0a99134e1ae8365118905f61b28b23169e05f452f439d8cca4cb20becb2309a62d3c5a3836106ae0d745a88b5f0f6a05f219ec569029505f6391817d067a03fc5a0433d9862054c80c87c30f961f543c79017073a3ee20becc3102a614540808bf7067a1f0c3e58b371f521f543c7870f02f92d4639d8b4f96460d745064b4786c20d749bd42278e461c841134b45837e05aa19ed35f1f5e0cf20bed01702fa0da46189225241d2d060368c0696471ccc39a835d140d1d260218ff90e912c26280806d0b0a26d443183c50a652bee0dc934a95db23449684add803648a256dc4c908d92b4e4c9929a95430f144da4961954225840808afa955f017c81844d386ba0d5c1b284d2867b0dac19e44d38e46170c99087070e5e134c28487230e3a170c3c885a1099246f48be45c58a124d840ed85c50b45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f217cc36105f1058e1ab8031003a344c674823f02c619ca51cc8a505d919163708644945317a49024a01870a075435e800484933064124438d871a4d2a454c5ad11510d5637c8a0085f7463c17d42d585aa0d547ba914b069125ae399896a92eb0b3c4ba4a018df61bf45934889857a22224c2ca290505243e0808984845f08bc51c8c14904338048c148198d1e2e723e5c1bf174119d63798b6c85eb0bd494f8dd1088a376a32cc90f1b861104779449d8b0a14042d88caf00db218c0364339846e023c713422f8e620ce434c822e86731a64399865914910bbe16582ee865b2fdc08088210f950cae1d983b503ae334a106c137027a0ed2040ca7f0e120ce419580810cfe1a4c32885ef114a191c5bb861f163208a47394081865629fc4528081041a0cb41698207041e33148d58650865b08341958a7f114a191c32885ef065a1a345968e730c3d0cb63238a7f0656083432885ef01020ce438488a51f7e2c641148e730c3e1c846618b9a841b0204195870914fe191c342869916ee0834452832d040e2342106c8a5065629fc323868516ee1a6404087090de21274596820d0fba2344662886311ee38c43778619187a03f463e8391071205aa24eca7f01021a143238aa30d421a6424e870915d9020619583390e1229fc45286471bc20f6420083fb07f22c7c47b86510d0a1c2c71f85f50cea234418d872d12fe020440c48c987ee2a0a34bc39106290cae34b88a514020cac4644c2da1a21aa42364a018d2e28043284a0b8e120cbc1894a01867222945058a0100be191c53f8709105208a41088b230d2e2322500c69714fe17bc45286470c3e1c845004a0b8d2e282c32848298bde20a41e28b18941729fc323929d0d2e1c844528a019986232639a8a0b0cb2280234bc70914fe229434c88c905a61a5c103820f11a238c4018832c95db476c18d4ae58b0e053a464c69714fe232435088a50d321c24323838115ca2bb471a8fbf16470d746614aed865e3922572c8a50c8e2b9402f83f711ee0cbc7314ae58c8e386234bca7f0d2e232634c8e9690331cd450046978c8e1a6438585f50dd61c241c0832f1c3912761c08e968673206419c8381192e19444528a7f15ca127430c869726f5127634f86850c8e187c37486eb0be617d4213849c9033325c3288a7f0c8e1c2c2fa86eb0dd2206483b849d9cfa45f219ccc970ca21c2453f86f1114a1cbc57683390c32232434b849d05ba079418d43398ca229fc34286470672187a576cc970ca229fc323870b06731bac2fa8aec823f043c08f833894a714345294ae5992e29fc3238c2d192e1944740907714fe1a1417386471d3248f48bc8f9115ca127438586eb1cf91276350869f183e1a4c3848a7f0de2229402f821107962c8c0768e0719c20b6c3a9849d263d3a6664b86510d3e307c45286a114fe1a1432384e90d9a334c74bc73514722802740ca7f192e194434f8647251617cc21385f50dd61ba45728e7d91a21cb49684e7387f239ca73bc3fb1505325e3988699192d382e2e1911e9bc3229432386230c4e1ba42f985f50e3e218c29c4c2d8b0a477c705871f16ed2956169811b185928ce3998a44903b032c1604651903a19643288a548ae728cc2b9432d865a37846634b1f8bde1c344528647120210041fc8b1f145d0e861d087249ce717bc2008a2e9cd31bc42f888c89cc71a1470e8c330625397e39987b49c7f0cbc71f4e558e66251a724c5f5045a00421bfc32f06fe0c4271fc647062d38d6342928b21b21882705c50114a7202c4c99328947f2f2c1a14a398e66382a514c8cb050d0c5e3758316810319447058a53147228fc0408a289c671bac70a4e318de222943238d3b07964a2a70ec8d106253866342861f0dd61b8c2fa88d106350c5e37183169c2b2a8c3104a6b9dce2294323879d86521e740634317862e0c546198a6a9c2713a436640778b0a01da706c5f315a513a627486729c1719445224e09819a076a703c8a50c8e1a2467086cc94d329a44ef4a7f9c0e192a50cc35f14fd227673c84c71c01192e44e864b113a2862703c699090938160a38fbd0a71380e63e918d1cf1380628185ab0b4f2a2c07985a69bff1ccc206422185b60ddc110919c9bfb1bcc28186ee9bf737bc01a4a2f8de633144934249849230022b9ca2f0ae628c21c7c38f0ce537e60be82889bef1c643664df5878a2c4a1fac5b11bea14d429983f510c537d62d88505198a218c1fe853a9be70a0c3ec82869be300645674defa5aa14d2603c503180d37b60e086729bd71ccc62249b18e6626c2607cc0f2031378616f83169bbb133c3394dc18d5e1ab43394cc38702330a603c6f31356426a28fc731180d0cee1b4833a85df13dc08082ef0a3d0fa628583e89b7b0d9404f85b503351a9635286a70ce536a61be8693172a190c7b181bf11562f823ecc057042d1f5e0f98252861f0c6c1878314843b0b6c0df821d063519c660a8a1e84c7179c3eb87d910821edc42a860f04c611f43384975846e25d26cac2c90c61364e3798dbc9067491c197869f0b92334c69c4591906616426c5c7070b861cba607c153181d330e384832f0da9213e421884f18112db628083e89697170c661436b96962db41b58b149afb172c3394d7b87562d9a6b8cd711af611ec23c8e309af73ba423f8e329ae338d477c847d1dd5) (ReplayFast.packedGroup 6 0xd0486840b79b66056c24280b682b70cc42c38667041e082c103820111ce19941ad86f519f20534179815b0d4e09320add0d107a6056a167c6a30cc90ac678d8f1508a63752104c209139a17a44e5420993a2271c4df89bd138a0d54167420380ba1022100c35b06620ac4100833104060824115cae50662383c16b835b05aa045c8308f75114a33e4375870b05ce08ac2d28645083e002c195420984120b56198830485770cc40a3420984020cc4101835b00b6042c6d981d7026e2edc180820907660aec16a82fb114a334c184834507561a145c08cc712aa45e466685b708d216a21d5c6d90b4a1d9c338434584060cc41ad86c307650c261ad83310766229434d8cd28413080c19882011b660c0409b8bb702160e5417383ab1f161a647e08209114a16944aa868511a90c06903879c84030cc41ad82b10662080c1ad82011c1e0c0408b830907662edc2c3834513ce02845748b0a872f1ccc4e443098d82080a100c3310b0e053402d82030402161c1848b2d0ce20cc41ad83bb03ae0ecc35f8c0d01750c261ad833107760ecc105885b0d36198a100c33104020c162c3814c8403080c1848201066236cc1d58137176e0c441828b1116290c9e47e88f311b222dc44688e311e90c2610182bd02160aec8a583091b660eac4948fa68613080c3658201057a016c5968b6d0d8e3dc48ba88a52012129420780ff0576452c198839505ce2b940eb83ab026e334c5db85b709962d242d483970cc618a424b83091d92111c7664309894a0c9c1848557145a28842a88a22864f416c19387d10ea242f471184471c512db610182bd00b62cb4365858701752cb630d86d894b303547ed4a278d820eea4e9ce9d1c420974755430593a60c1473a8e6c860b0c241828e7093a7399c760485ba40e002a3e9c1d705d90ad606e82b5208641ba3e7c33106b60ac23dfcca91b5d1b6636c84088f7b1cc452c47679e3637a449c844724be3caa24bcdb71b6a368c8d48dce85633ff46d842099d2e3c02101c20306620d6c6d88ffd04070824198835b04060c0470782d71eea4404740822f05ce0a166d9822b872a04dc88a8bb71d1a39fc7808de91d5206ac1158edf0f7a1e9c76a915b1d9d08ae1d5901d1e16274c767420984120cc41ad83b31b66080c1988e0f0dce22946bd42098662080c707835b0dce19945b68d6284070cc4740822f072a0b9c101820b040e083c2c38285041202845db8f0121fe0ac47858e7b04561d4476787d1060a0c9a158ce3d072a0eac7c58edf1daa289c8218e7a850b0cc41ad8285076619943568d62850b080c332820b0d5e0b02104c331029d080e740822f0cce36cc05bc587176e37a41988f01072a0b9c10480b7050239fc3b39313165902de76f80dd06623c041ca82e704ae080c05b822b1d9e0a4415887bf0f9e0c9c1848e7e816f03741ca82e706060c9c3e787d31cfe1efc7ff80b7056108262c38bb706623c040eb835b072a40241d5828512523c2c76a82fb1d1a0824160829d1f923b3a104cbb70b0e38f46f486f504ae082413c885b075e10242018497078a11dc42b8bbe9b670cc4572485b976e38f46f48db31e361d343ac910f10b63cac23b84f29d2f39fc596cecf06122cb2740ca5d0e6e292a73dcde9217a38f26ddc2f50ce12d961338b649b672edc2c38f1b1c7a37a45fd89c11e563d4c95a4db1a1ea0c0269ecd3d078e081c2044daf9b6636bc2178db096db030c5b64ca99952111c21d8ec4995332a47654db9807600e400148859b7210bc6dd42f585ea221272bc447086a39ea6e1d2b525592bf651d841114ad196632c8e568fff1ffc57e90cf1b8539f63458b9c9caf371c77f843b1ded36fe516845b14812fce26a8bf295fb395c2178dbe934b0a84358492794b21cdc523445787c2115a458cd3b11ee493a18fc9a517160fec2d8868b15fa2e9402b88b1063e028217fd1ad05fe249a731cb8b134a30a408681191a7539262f48c489c7f161c75c4e358112021406082c3050d38c609e8ac09c4f18943748536871b05f4343838d1c3b02240428288871b1a7c1c68cee85f7446417d4e198b0a14043b44e0d8d12039e04480e695ef1a3457b4c3980721e5257bc6f124fd0d5e3918721187101c608a835715ee01c44314e0b88b63fc2703c3fb18f9380e0fc923280e30b84121834f00e210b24aac8c9198e255249bc503126e39e228bc517249138060be87249bc30bac36987169bb74a643134dd185124de4145490787f2241a6becf6f068534e62d98b809a274c8c8c58e0a99ef17346be4c8781c62e5a5fbc32f1a71192e26691bc82c700a40b143878bde383210ec3870439169632585a4956b1b8455a409181a602422c1c02b0b05080615e820097a3038c5fb463d81b618f24aac8c912a90f261e48bd088c716b423148c98be623221a2c345190d33a61488ffa992f01847f34c21957633da3cdc2df0f350dc62668370983306b461049258196249248fc35d123d1ea614e87a88b07007c2c1488b88a6222a5fbc4b321c52f1e8628d1297433bbc77b842f1dfd2276700846f019a463c44e4b77819a380a5b6c6ad17810b3e27b82cf25452cb676a8f0120b63b3a593c37d24cd2c9613b80a4963f0df42734aed8e6229fa4d8c73113612a8e0808bc6950715bc56c4a7f8e662baa1b0c6fb0dfa2c9207ec6e90dd6)) (q (ReplayFast.packedGroup 6 0x221e04783e111ba0c5c43fc9830d420e0492381ef17ee08b484285cf108e2e1a42ec35306ee0eca429c32f10a50c5e04783e110ba199418b8867811e0e040984317862e188242ec08f07c2214e46e86850de221442db92411dba234418848518b86491a1d6c35306ee0cbc1d943a387460eb418942b186be04540ec82b08e230d7c93f46d38d464cb434986648d8f0e0438486d487c30cbc047c8e5111a023c19089ca830f2e9c1eb8187110d023e472808f0de20f84346894d0d8e16cc7bf46c78d8e023c368894d07c21a343788f7f191e22b446e8193123d1b1e04783e1129a222464743e1811e25341f0835f1a72323a1f0cc8f07c20b24369808f0da2047437e88930e661c445188a47144a27244fd8a4509f21b1a369c08f0b5e25344d38c8e8da31a4c64742d98d5a0b62241c36515ed0f864468aed011e25341af8d39111a2b0c117888d011e25341af86850de249fc37e871710e6206c3998ad5159a2b141f08ae0811f18b4241808f11b1120e241808f10a220da291c1010da1120e42988510906224c11785230da204044b383e112c91b463688eed0e2d148e29188730e2e1b4c37c890f12d9148e40d85231281214e44688d710a313d437e822f26d21c5c43987c5228a3952241c08f180a1cc4047888d045e29fc84b89b8854b170c43c408f911a2024047868d129a0d7464788ad057a421c241856910a20edc34989e7054a1a343788f7f06fa095412685310291120e39989ef0e66323c4498483045e1c5c43987c5111a253404788ad210e277491180ff0d1a285c429814910a344e44be8e2690131ccc335d22b13b9023e047862d89ea0c8447244f5911a272a241c6f90dfa2cc2047cc8f112621fc446822f13961ccc4e48a17128e27bc5228a25011e214c3498a470bd213d442888730e2e15d451b87e3147a116c2f4862d0cd610dc241885c89eb0b243e2880910ce488c27a80ff0a6e460c1ec8e0b1479214e4498a45045e15a438b887710a6161451b84110d26291c2f4862c93971ccc4ee49c786ba03b24dcc99106424af443989b10f8a0c848a28c0493671ccc3988ab90aea2f3249cc1d71271268e399873113220c8457546538ca642f24cfc1bf0ce5265e8f78bea8c47188c31286850cc9220e0d98882932b1c24494496986161afc05d4955933e1eca44cc08515d2226249fc5ad21b907de0fb86ee92771c24065839124cd07de0fb8cc49273239c1b1438f87220e3a494c391063524762c2917a920f252c516808f13a1240e3988be891fb290451d85bb1495213e42792208edb1ccc4a943638d561db216cccf71a6d0a561b18e5b02260764198829505b20eec1da8b4f11eb015c59248b7916e265427d899691e71cc462248ed8e662c72472c73313dd238e3998be491b31ccc51848b789f213dc4d148978e6a281a381c70316521bfc59d47038e021c0c612431f9c0e0c7a446c0b710b5071e0e38c02910b252c52d89d113fe28b450f8afd046e023c712485b929a1eca41fcbab076d1f464dc873713650be64b482f911091426284938a8d2f1c2434b47cf803e02823cec5a708de2f2c066918f0b45155e20885568ecf24ec44b88e51176240c471891c8db32a345ef808f13411b1e11b845b2705183e30791c50bca31521ccc4f7245906f60b581bd07311a9e00d802c8afb15d42be89148c8b0c2c338402d805a10245c8434f8b562d2a0fac34f03ea10b657a869508590d3e1a7864508591a6e6d38e95088e327a34ac0cb049e19161a481bd069d17762b689a08b5310044834593926245445bb934e8aaf1794316883f0c19003e00788ed0aae3c6421b8f12801f003c2c98f1508723c3a2abc44308623c922a8c55118160f841f28bec8aa30f8c1f28bde850b3cc414245118d0a189226dd1090ac5135e83b8856892f30041f08be288d30f8c1f28bda816f229420f8633016d113e30d8662883f323c74043e99bca26921e9c731139d0eae452863286b71ccc58b43458cca24fa1a0c733152d0b5e6df8a5a85370b5c14d84550892113c6e9430b92724ad495d8dc284570c2c1158435088e3c22185cf071b9210ec78243058bee0c12184ce5512950c1643783e900690c060748f4d151d0bee6cc8e59086a397217cc44708763b62179cd971b350b5e14d82d70896110c6f342d79bb2114478c42d58062102215dc2bb09aa136c51542bb9492135c51240d18a661c7c31240b7816e0cc4068835b168d02de08980b685632d3c1db429b85620a6c22284471bd10a6e6f1844d1e550a165ec8bb509b22f3a068c0b703b2044c15d40b781a202da126c6850bea1892115cdcb085e3732107c3011dcd081e1038dac8417177472b8da11b3d080602f8406822f16c425540b78f9e02da085cf2d230a38f476f8f2b1d9e3a6c0d484b500fa0a440328a58816f02dc198820b045602dc10582d5022e0cc4100810b03ae0c04185802b11ce0852085c0b704160b540858117066208041ad8ee707760ed434a86c30d2210ac126820f1a7a36ea126c08906f6472a107d0cd21a217fc10a420b840202dc10581d70d22198c473830a84170cc41ad8a26816f02dc830820105ce0cc428882951eea0b5c105932d090a0a12105c2cf0401081e759843b1d6d02de14d80b682b7375c97b8dde816f0cc40ad85870402053402d810b016e0be4103893f1a7a) (ReplayFast.packedGroup 6 0x335c63b8d1d194e341a133c111013505860e3860307c208fc3b0816104ce1bcc2d98d9304fa09e41584267838e0f84301823f02c207e41638aed0e621ccc22d8c050bf22d720b0c35f06fa0dd43d882b704ce2e24136834d0dce06fc67b81610c850d060199376858f071c30183e1047e2da415e879a847f084c1f041c7911a20244a68657111a0d6c11f86f30b624a4411f81c706b60d041cb8a770e621ccc4c882c715310d0611f835b068229dc576423f838e0e8c1c683d308d21ccc6028b1d047e0b2470144698a2e11a472a43d3871a0e8c0e388d715da1bf411f81f92442212443b8ac30e2d08fe4f3823f11590e360e383d3071a23b41648733173e2a221c6c51708d20e3228bc89f12d50f4e1d181c711ae1bf4576873307a60eb430843d38c061c5c4398845081a48821d1c1c707460f4c72a8733146211a616486fd0bce451429187c90f86212428b874487a70e8c4b5889f11d90e8e0e385e711ae1bf43998aed118e2b545558aa5074618cc56c4397838e0d041cb8b9f0e66201a1c6c96b05922e7c3b64341838e180c3998a61155608dc206884e838f0d6c1a0868f038e1bcc2d88f7e838f0d041ad83d30da211a43de87330d32300c4d7856f0a4607e41c681c688d30d041e986d10f7a1ccc9038c03135e2d6c196863318390f4e4f0869315d90d0640683410dae1ef41ad85b10de61a0492883d303fa1ccc234885c901b0d0436b87bd0e6626c4602852308d31a8c23446d795da0d0636b8693068207f439986990add1b5e34989e086b7180c446835a86f700c40b4435b845e0dec1ad845b8e66240a1adc45b06f601ec0fc835b05920c8431888e30d221ccc9198be686b70dec1ad445b86f61ccc566437b845e2534404889b00f6272c647821303f21ccc458847308b60dec34c8b3088b718a431891990dae0b24403884316561a4c7d4880d08b615ba458c73306f62c7444fc8370a45226e44d86578cae19c244dc89b113e226c03d81f912d60b2445892330e6626ba458c6931361227e190896a86f70dec4a8489b8e66257243fc17d06cd18b620b8dd08c232a0c56a437b8f9221241bd861080f71cd447780110b1e323c34c83e1063a004403d835d0c5a21fc1c0870903de0ecc36a89a50112021486d487f8cc6083a03dc3e100222234117862d13961ccc18e870907ae21fc4a389c913f601ec444c6d1148d221e1888fbb045918b631683e090ff10348cc8a4490cf1bcc383850126e911a6389873113222a642348c4490bb1cc45ae892d13462ec214acaad13bd05760ae829490a716ac49b48478062294a410c6f31f551f5e2828cae8f8f0d745e045678b56159a111c6f304451ea61c08a0a84c707f413147a589662eea3d1c133187d15f6399832687c3323c11783e10a9208bc1f0857d057a481c3cdc3750da70e14176457d845e15f21f0c3e1191d188e1ae8b011985185e2bd8522848f091c507826c87c30f844f388ad047e1a4c9b9801f014508fe1be823f1156371434f8cde87c30f8430b8c8f111a1a4c34c862313960e5c0fe873313f60b2c5cf86311885188e34c870906a60b6c1eb899716e1185e647857d87c21a4c34c84f5072e07f4399856f26ba27ba2b7cb331b2a310a24bc2c905962792234c1fd1b290f86008858e875b0df455d8632874715bc27b92a286ef0cbc1bb80c686f70f8c338437586be1f1a193c469092d0c9615683b6862f2adc82842bb86a6334c1bd83b285570bd40a28ba084ab223472f401180222532121c89f064a226a110c7331709086e47383751cd20c4a068c86318f9023e280858517f1009627b8c488023023c2a4808f03de1c241c080110ad21b4c10d831704aa26942f780d1004a44e412140d183de26942f7924724022074110825105760aac2e78e730a02034212ac08f0da600441c0870903de0c5c9238569065e0eb41dc82bb1ec626d412a864106210c5e2b48bb7065e3eec1888127186e158a10dc08f0e120e043428893062e086c360870b0f5230f218bc32f018d086e446808f0da6004418b81ef15ce224c2b483ad17ee0954410821a862f224c4298bb6862710041fc88b0857720848c18c23078e227212ac50122d626d44c9838707f2034210dc57d064d004604785490021047e2d98a188023047c369808f002217bc15d868d06ba0adc012913905120224121923d04aa491c10d82db15e5090e346835d051202242f780250e1a1bc413883f9048623dc486937103e614a41d142bb823e004435788930581004608f86d3011e0cbc1c0870900220a8493385f50d821c2a008c3810e120a8493386c111a200443854243848628ba08fc08f023e0f841c08131253a18dc18842ab85ba1e8a08fc2bb0626047c346835f0b664d5a08fc31305760d7c69c85b30da6023c378811d07021c24933872504a203041558665023e0fe420088f7062d047e31186e9023e4c2218bc6f10802185c0fb431387c20aec369808f13060c5c1c08709248e07bc9338131210a0ee415591df1ec6004418988470c4a32dc3cd431787c20aec047838117ee421401591df10fd0aee1f0808f05760d7c3d242bb8da6023c15d868d06ba0a0c145832f062e19946ed805916a90c5e46e80c706ee29ea15dc3e1062e161c369808f045e1bc442e888709e6199443386270c4245e479592370dc61f5c15d8ae91385))) (q (q (ReplayFast.packedGroup 6 0x19141918333129a0d0c308832d0ffe0daa322c35d13090cb61a186110456275c50f894313f227a45098321129a0cb42398a108c2326dc8c5460380ce020c25b8fea89c310bc3af88170eb61fac80283bf083613841f686290d66180c330460183be33a49c945fd80be01646e8455b810a022c25445598ab615640f545fb8c6a47322fcc4b108f22d8a2f3cfb1252644e2270c42f09c1172e3ba87f10a8e12ec56392e48b1b23a40f542c381960b0a16ac01d05a915be34a816915e9090e6c6817508762bc202ac0550411069e16f860082433acc25d8eba818322340608121048622d2060c121034e03042b7801b0056481c531456f915e0482060c1210186030405f831d24aa49ea0d3c121034e229a090c88d0241155e5348a50832f1bc40cb412182420f7e3da873307bd145e48d8a348a0f003c7de885689b3136450e417582ea3a140ba8e171c85056e33e815b0876111c788421583d6085217dc5bb0b19048618e82fb024111a68d0915708520f3c2d0445b95a22d345f78a8717e20b2c514412188d2116c0908a4888d31ccc23444678b5a119c545446588ca17d473b446988b611a46268121863a04843da449f8e1a26dc32e88931052017c897431186223eec8b788d10dd618dc70a446988b6297418e812107bd0bbe5468a9112ae0bbc53944659192218c63644619cc600421fbc50307ed116e39b938087ff1bec37c8c1a87ef1bcc4d58abc87a30f44290861e87c701446a741978b6a065a1e9c22d11d2078a1d1c3f707fe23da1cbca930951069e44681a6871b079446841a7871a069c45a438d871a1ed40d383de871b0e3418e889502410e360d38e808707040451a435b951a04044ab42fb86ba1b1a179c2fb05e508ce0f78232866307f419843378c9a0a12198c64d0aad0c561f187df11890b1e85f84070a6d0a1627b856d15dd0a0666f828684ab3dc444084aa845317f45694227850a31345f98bd8842b07cc45042098142045a0d3c20901820c74113825505020e040d388870d3247fa0d3c1a70412180c00d802b042a41842b98228850315241134255844e082418e921104aa161409342558412030c05f82338b9e491a114c087157e1ccc45c88c711be224448a82811211089e475820984aa069c119820882430e0441986990d42221c09042098e260822093c3811f760c440938c372651082612a831d04120e047dd831126963704468420984aa069c18e820902430e040f792471ec6173c1138120841308a41048255034e0c7438483d7058d089e0f79247044e1a642e782dd05ef23441bf422783de491c34b85ce83e30b7438481f10f510826647822905ee069c301821300f616c418e820904aa330c1c081ef248e2fdc3498f630d86089c58281271c090bde12a8833191d0b1e399873110662bb46028ab913622a645ae828183fa0bba114c54904a908261408209093a0b7411488c2850314042c28fb10de61c3c03d8281215d069e44681a685130224042828684f30cdc0a7426d8e1a23dc18a41a7834e152472f41a7834e397c1ae807b0d1e387466141a7834e397a133cfbd029908262d891de838f021c044808526820a220d3c35d0c0605865b48cc282bb044c4a6415988ca00d2089c1c7013e057430181c7013e0d7c089833103b2212c133919b2225027e32b809e823f171c230409f9012071c0b0809f1222047a090c81d0771047e0e381d9038e027c37981610cda0d7c09083b70b6a437440e811f1b2504860e3809f0de605843368d93070a047e2da835f022a047c0cc84a10a0e4bea04fc1c702c216d41af82090d1e4a449058b430dc2048404f8cbf034d027e0ec85b50d1e482c1af8b4325221b840908f47013e466c90b80f302b20bdc1db415995661cb48b6412186be05640908ddd1729069e1af85b50d1e2d0c9059291013e09b46bd919b242e069c079835b17560bda136d239122e2daa0d3c35f0b6a1a3c5a1920b2522180c8cd85fb034e09b46ae87c70d5a1982136c3a704f108260e381d902c2180c1638383070a22941c6820904da13a4660426d838e05842da835f04121c94163826d1ac60d6e2e5896284db071c0b0860304260e341af85b504121c9413381710bf62d641dd813d077604e41ca826c8413071c1af838d07760b1c1be88a5070a05842da86810d0e0d6c97e9217021204f40b78ac10bf60824356883e86b7058434382c7114a0e0c30184a1093e358c1ad82c702c21a1c0e3835f071a0eec13385b50942358c1cb818916b10e5e0e3860303322f5409c8667099a19121c6c2c70706358c34f82c086eb161c6ac435b99ee1ab426685650ce2197c15542c7838e05842da835f072a05c41db82c7010a0d6c3438b9884134af443982090c7e2bb2104c1c7023a08221adc72516861cbc26782a121e20b043398699229e34246988d650d8606fc6c18cdb19e2038c84542c7838e0d7c0b083b5076e16d497e921701fe2cfc08482c7023a0bdc343881d02de38c42fd92bd10e61cc43e281c7023a29fc31f8a6485ef2d0c39781bf054233540b7859d09510b1e340909316861b8415086930e5e207466c84a908ce19e45c4816e85630d0443541a7a336027c12b839502e2199c0d34279a4722dac0f382f6834f09e47808e931dca38e409d81a70f2a00e46e34279827204f474d8f0b1c7a37a40d38c3884db) (ReplayFast.packedGroup 6 0x247268ebb0352060c19eca8f1cc90ab60048e4d08ee122c8e38e2084f70a841568ead04f63aba186c3c700a64b8213ec1c500120cf213dc0e120e507a607485c083b726743f990a6839339940c7c0e925c906262c592648307151c732417b9ffa1c2a0a7c47708f6101402c8e20826705046d6412f97f641342fc4123898e439493484771c42036426f41159a4a09f2084cfbd1b5900e606989c100721d4475d87990f71024675580911d5903fe0d587750f0220047f291b7051a0db4181833507263aba07bc9c101a643ea079c7f10eea1054009812a8073038c01c89c10e9a1d443ac8799012646ec3d684770ea503c60718e82816f44c441e406d899604b40df8eb50eda173a004c671016e01b409d8dad00123ac422687bd1d7a1afc75b40b780da04ec4a2806d00123ac43de92351ea63ada036c0091d623ae487a8dad089601b46754009816e01b40048bb71d7102de004806d0b0d00260848eb30a7a002409d8dad016e04dc7488e650c7a233475b40ef8d3e13aa05bc0090a7a04247598dad016e3adc73280ef026e3a42077cdad093638842438eb50f6a110425b83c308ee03cc20e90bd034a1d2c3ba87e510d204bc22f80ef01e21c042f4862e81e736b406980390ff61d5483740b78a7a042475980b70e8a3a4205bc137001314f407981091d6601b475c840f1b5a10fc07b847702463ddc08a8eb70966002406f8e9101fe40143fd88130eaa137c4e085d11c423aec0c788c1037602dc0ed40ff81e60424759805d00da3cdc20a8eb5077a123c54982030bea03fc3e34009896610fc5e88813200a1d3c0048414822b126c2438e210f623ad207bc1091d6610fc0368bdd078e3ad43d88f371c421fdc4be913903121e6474881711d0e3c740d18ebb217623c475b40f3821203dc08a80f31f01048e3a8843f0fea270475b849b1c4103ce73280f31d0e045429e883d0eee1d640368f9108ee0424759813702763a446d680db0c7a3adc24d8f1f1c4104560368e6502123acc02e8e3f0a86284c21f827a821301740368d25205a042408a80f520ee17bc4378bb71c7d04564468d2682132294084806d00ba40b41e280351a76048c08a8eb9155e3af47de8dad08aa33aa091c06d1a4a04540f481230b0d045613a858281ff03cc0c19361016e2092036c0ff0a2a04cc75b84a11d720c347598e65100a43d46d680df08320f14036811b022a053c562898d038a15642bf882b105e1dd43a8883d138248ec0e4817a8ab314f42a0842509963aea036c30d1d6610641e285310a5604cc75b90f51b5a037c2508eb91cca201469285df0ba23a4475d84cb132610947bd853d0e263a1c41e8f770ea2270491d8e211d3a02142ac806c8e270174043818301e626049874419a1ea36b40998eb709423ae41868eb31cca201428a8eb118462fec3a587750e26177c3ef8e910a7a1062389cbfb0eaa205c3a8882f0afe17e429e8712900b110c2288eb11b5a103e02e8f50861b0c3428084a1081e3e0220cc83d08323a1a186c4a11d7204cc75b843706191f7e2ef85d11d223aec2658f628f8f3a1c41e8e6489431f1c23b858509411f1e0998eb70a5e3ac43de85150b0a04ec6d6803f17f61d343f48ca307d63acc1e087128f7b111c09d8dac894314bc75881331d6e14543de8eb302763dc46d68eb5088e00fc5fd8479078212823dec52f1d6204cc75b8515085e0efc08a813b082e36b4710803f17f611fc250d2830e9909fe9d48580826704cc466427b9ea236b2099cd2508ee09ec75c87d702663acc25f84a109360174295849907f64c2c7108f7b09e22e740be90af1ea23a746d6827f0d963ab43b4c25f0ca509fe6d6827f1d79128669287690dca1bb42808b7a826709ec3eb8eb902663ac43b4850109411ec621f87b4826704cc13d8fbd029d04ce13d8eb90f62126c2438e211d6a04cc6d68e65087e150c3dad07113811ec675c8eb10ed2308c2808f6508323aec7438e650a822d044ce427b88ee14bc758813b1b5a145409b85851d2209ec22692350bf63af2250cf4b1d6610c4186ca130a86399213fc455045e287a13dc0db007e01cc3a5874d0eea1fa465183eb1d660ef400984bf084a14f44348e6484e70e546d680df00fe34941398edd075e3abc7568293061909ce02c827f09423a748f1827b04e63ab47708eaa85632da4158479b81b2217c049404588fe01123cad02b221d16fe41d85be8edb162497747539d0e485475a47458c7a399234bc697100900260048e4a8e273dc475a470d84ea3af237ec1791fba304237dc72d1d5d0a5665e872484c3098480a409f8182027c14a46f98b0e215a36bcced0ea5119e28184668d8f280417646ada6e22ad418d44d789ae0a6a34bc74f13811a064b88101164119f651d832113b5196e2ce90e48bb703542ed45d38ba6024a17dc4fb05f50ba68dc803305d10c1e9b183070cb5197e5db858719290d6e1ad8a668caf0d4c64046458a9e2942308c81d1551065e1af819686d703041b58a1e89070d4c1be86930d9a0edc5f084c30d4209a21eac237125e40621cdc43b06a10dae19089e8868708ac05d82f902860e6c34d42058d260812196ca57143e252c5e48a3a840b022c45e83c707aa081461a83238b920bb2102c6850c4a187c446878d040a1f6c39783430d7e13249b986c10e0e11c42418ffd0d0a)) (q (ReplayFast.packedGroup 6 0x7a21c9c59d098e24847b941e9896606cc0f441238012393475c8123090e3ac428d83cd098a3dec7b881b90b120024726859d1cca3a1c0d58784840b122c091c4c509d504268438e208207034c099406d9d6a3ae40818eb71b5a11440048e4d007601b2081ceb91b5a12f427580091c9a00ec2438eb1089601b6039874b008b1dd401ccf991cc9008e23b88cc8027002472680450026008c75b80091c9a010401c8eb900da0f1c04881031b5a03dc4e0887508ee1d347e781050a2a436412b808d072645544e941039f7a004a05bc3c725be3d62048c437016e3aca036c0390026002472680411d6e3ae475a847b0212114407b403980263adc0048e4d008201b46d680391d6a11ec07b820708a61c3201cc06d1b5a004c0118eb701b200247268041011a002c7b88eb3040e0e6c07b874b0eea00e474884d901223aec9728e648123002406c808d00163dc4759839b0eaa205c25983c70116048c096809080733adc00985e1007101b62b4801307b23adc06c80091c9a014c0a08e911cca01a475984b300da3ad41e382050016040a102c1a5008243545cb847725b1040e04580231d6e03642ec8ebb098e04b4743810309aa1362081c06300123934020809309fe30641468ded1d5d01b6259806301b2010403e847b0786024c965875b0eae1dbc3bc87430fca040c60882cd08be15142a585ed10c901a600981411d2239940d28eb70012393486585591d763dc42ec8eb508f64352009ceb701b23ac487e8ac91b5a1d743cc801308863ae40a08e911cca178431d40139d6e3ac456487570fca1d6c3b790fd1b5a11fc0048e4d008202340348eb9002614640bf8103040a3acc2ac8f7114263ad4252814125de2ecc4c485bb032a01b475d420595921d6c3f590050eae11fc03e8067091e0efc062841b07da1cf437f81fb0c920b34805417f80123934022c0e91cc9004e564875b0ede0364020804500260412034cac90eb61dbc06c851b214e004c02240239d6e03640048e4d0082105475c80691d62110c28d8ac9008a1d6c009802280d3105475c86b31d6e0024726804100d23ad423d84b10f361144084406980d20f1420a8eb90d663adc0048e4d008202dc0bf8ebb0ba212d43cd8a1508ee36b47ac805325bd05fe20a8009029601a405b83c50212022c0048e4d0082270407b84771eb2196c048c58901223a1a034c4151d721acc75b80d900123934020808d1d6610dc259879b08ee11ec75a808b078e05fc748841d091a196c2cc920d17963a1c29a858900d236b4048839a80d30f1c034820508d5107675b8eb309663ae421b86b31d7617442728419883220420bfc4b30012393402084370f3611ec75a847701b2177c0bf88150f32073c3d681a91d0e196c75d44158d663adc06c80091c9a010420a841d0a7a1564759848f1d6205040058e911d6a399423d8c112262024a247c4b3091d156606c80091c9a01042aa8ebb1cca103c07487770eb23f3c5648093020a3ac423b851500a642ca20ec4150d663adc06c80091c9a010420e8eb31ee23ad423d84b101261d7c40b84e31d6e128475d85d909bb050474844a18d32468a20ec6b31d6e0024726804109661074758848f88fe10bc3cd441d9f7a105675b80091c9a01046d690fd1d6210544e080f70e9611dc23d87811d6a022c0058f711d66106475d812d241a3a1c2c4898701223a4220cc5cb1cc9105675b8dad21fa3ac406c8207016e432c75a8ebb23761d6c3bc840f078a2a042c3440f8012393429e8b8d1cc90e4e6d68e9d0abe3ab2006c393001200321c9c5852311002e1e3853d0012393400580b726b63aec73281b3151e1ddc7bb87590ea227046d6805302823a442c292e7238d002e0058eb7035f121c59e400b835e36b42c2800a835f03640d78eb30966002472680410a7a01cc3a587f1082a004c73287f51eee022c0048e4d18824b94079ceaf19ba3aea006c49122724b3c8c4400ba312388406c81af078e3acc259853d00a6101423b80f30a7a3acc04580091cca15940a584c703020a3400681b100163aba079c0091c9a05047488e65238e06940798756835f0f1c268853d1d6600247268437040e3ae40298861028216142028e211d2211dc8e38e650eb61de460840b7816e06bc08440b79d760e4c7de80b6872713147b883931eb2162420784eb1d6d103e29e80091c9a12d4732888309ba176426a82691d2238840c2913887273dc429e84c508ee121c2488eb71c42036425a8e6504d301f40048e4d01d206cc3b28a8f051a1ddc1348759238e3a4205bcdad035e3dc429e80091c9a00ec743839308ee121c2488eb71c4203647328177016e024a1c9d18b078e13147b891d50bee3d6473c9191216a1014201871f1d6e017c8c380110cba089a0d7d35b1d72114475b848711e102460048e4d02ee03ac3a5874d0f021d640488156835b00247268e8702ee36b475890fd167a3ada048c0091c9a05dc0d781ad1d763abc2638ce719c602421b6c0091c9a05e406a8e65034a0db423b91c721aa1d743cc90c086db399415690b511e2315a156c1a5001239340bc8c110eee1de43ac8797238e11dc47885db1d75012e0048e4d09160ab4710875b0eba1de43cc840f1d0e0db41c9804a881f03540048e4d02f2068c86087ac86db0024726836d037e16748df83938a7a3044732436d9d66) (q (ReplayFast.packedGroup 6 0x3934024845917f644a43a587f10f02031437f812d1d0e01fc07581a302e621f40ab90950e7a3cd427d82cb0bd63e92036c0151d222cf475b80e300163ac475d81a90bb2015c0e781d102e2448c6d6844701e206d202bc793008a00e40058eb10f2e401475d804d83060312023c00b1d6210bc01c4015802a388402384bd091613aa023ceb7008e00e473284b3008e05fc0058eb1009a36b45fd874b0eea1d3c06f806125ca3aec09681811d0e0a3403f81ab1fd501360a0800c808f002c758800d008a1d2c5fd8132808b14f40058eb1001a1fc43ba80c51d6615542078eba802b00340a08015011a002c758800d1b5a034c02283cd0aaa3aec2078f770ea240f49838ebc808b36b429e800b1d6200247268eb3246a0d443a587f10eea438405c833c802b002c0068141002a3dc491a4015801200340058e4d002a3a1c0bb81411b5a3ac402480f708ee06b200ac07d001a00247268e6501d20c6475d81b3002a33f41468f711d6604842a381030ec9005673283191d76002472680e900163ac475b801500733dc47594015885e12cc97285470efe1fec870400b801a002472680151c42002c7b88eb3035e3adc00980d902f205dc7488e87028236b410383510e9639942e583191d75005602c84910146478c1e3840516de20b2006c00902463884023804d001a00547588491016d005602b8171002a3a1c01c8ebb001239340758eb9214e01143b5405782463884023804d00723aec75c80091c9a028c24584911d6e3ac422185d10a36015c2bf85411cc9015e0048e4d008a20aa006c1231c42011c02680391d763ae40048e4d1d6614fc00680a308ee122c2488eb71d6203149c78904801b00e475d8eb91d6614fc02380091c9a005474380eb024638840b881db1d6200341868eb70122284a023c0391d76048c7108eb908b234946d6806d0166037406d8eb71d5a3a4425e848b040a23d4759843f008e064c0c886c909dd011e29f80091c9a3fcc03d8eb10a3609fc4ce40398072048c71084911d62122c75b84771d72002472680471d6624143f387f11f0a3992023c039024638842488495079a011c98380091c9a3a7475c8eb10a36495c75e86270c1208bc60540478072048c710804709260452023c0091c9a048c710803909223ac42458eb724ae125423b80151d0e03ac6928047014206e47f68e90808f00247268eb90a360124221804d00ae36b474e8bfb0e9a1fa47e783f3260a07f44e24039898e002472680151d0e03ac0918e211d7200e47588047014e02949888171004236b4853848108da1dac0578589218d011e0048e4d00723ac402484c7002a3a1c075807f0246388475c8257008e0084026805708da2f2c6d68e9d0b1219a4030844b14f23a440c0828d04823aac0f0823b0f5e1d3c3a18bfb077e3adc1028eb2808f00e475884c70012393400a8e8701d6048c7108eb9014605c4853876b0f0206e47488193008e11c42c4815703563992023c3651a4a209a01cc1231c4234948f1848d22a244e41b28826802b048c710808b00723aec2ce81bf002a05c4969816b003a00c407c80a1026a337461d4015808e3adc75c81231c4200e475d84c70b3a49a475884430012393428d8049037e022c3398e6501d2429c3b587730f561fc43f78f851d663d64303847707d600540558b45030a3a442ef8c86815719a41468335049608f47554039808e3adc0918e211d72002472685d1015602b40c28e910352038c0e780390f2d02b605581231c4211640238eb701663ae42e880091c9a448c2488eb124ae146c4cc40ab8246388422c80471d6e02cc75c85d1096a00247268171224611dc2488eb1088602ac26f881300731de401c40ab808e3adc75c81231c4205c422c80b32246124475884430012393402484770e7e174425a8151015a02ac07180e51d5a09ac8048e651d563a742a081e1110613f42c840b39b5a037c03640478246388422c8d25097a122c0f48ebb03da165c02381712246028c0538dad00da008406e80db08de3ab47488683075e4d82023c1ed0b3e048c71081e91d76122c75c80b3008e06dc8918ff31d2236b42448eb0816707b40049183024638842458eb91c9a34fc0598ff311963ac403d851b134102ce0f681231c4207a475d848b097a3ae40458459030a057c74881a9016611bc13d8dad01b601b213dc669051a0134988803504ae09040ee8eab0476181413d40b38baa002472683bd078e0f347588eb30a3610c429f80b283db048c71081e91d76122c25e8eb90012393474f92691eb211b40c28eb11d660ef4748851b0862143a0f4c08b0b3a06fc1b181ec8247048c74881b984fa3ae2091c12300120532091ceb9001239340f483cd1f7a3ac428d81b91e963d3c091853d1cca0b347438095215a20f2166cf87011606dc35241b983d200247268d25002605c40bb8e87036e03ee1e684c51ee23dec07d92d3037205a207dc3cd098a3dec8c58f71011600bc00e80fb01f21584182860683d300241668eb1061a07a2166ceb31d72399421882cc86031afc75e42cd9d660efc0048e4d0a36019c020807d01d2150c1c98ebb03760e6c938932701722a3c180801717861ddc3bf82cd1d561fa441881e107de18c42c0439b8a364e443fb43939f323de44ce41e99d663ae40048e4d1d6e004c0b881771d0e39941c98ebb0ba2) (ReplayFast.packedGroup 6 0x36b4000800b1d6a00247268ebd00463adc25f930b1cca42dc71080d30072115475c800d216a3aec23b84b90366103c13487771d0e1e0c0c440398012393407488a5002636b44e0874b0eea04ac62081b301e5008e73280131b5a3af422980091c9a00ec06f80730e961dd40008a8f03663aec865814c80273ef40048e4d1d62002c75a80231d6e11e40098eb90a36110c01c8baf210e129201cceb100163ad40118eb700263ae422180091c9a012428d926d0b1211e4000917b24ae1f7c5d9401380261372011c0131d2205047de8e651d723ac40118ffd1d3a04240048e4d01d2018c0058eb50782012404180410e821ddc01c404180163ad41e0847d0012393428d8049008e0fc407481fb020e01043b54047801239343f380418eea00e67cc8ebb0d7e3d82011c0230012393475c8eb10a36002c75a83c10092000425f80131d223af44528449210e388423e83eb0fce1fb43ba87711f32025475d8e8703763e244788f610d0e0aec62984aa804700247268eb91d62146c0058eb50782012400084bf00263a4469281711cca42d47a980e908ee16d4343810509561dcc0c886c50fde3af422483ea80033acc0098e911cca008c000854302823ae2000c0231cca3acc0008ebb00263a440048e4d02823ae41c9804680033acc0058eb51cca000401c8777100627dc2c4877d0fc21d643c180131d2206ec5e18eab0082015c3968eaf00ce3a1c0b48b45003a00c41a98bc680cf0a5c1ca81ab06e501060b8804100ce3a1a020c17100263a440048e4d010e06145d68e211d5a010406b809280cf004c74881bb17863aac0048e4d01d243a437d405780263e247484045868e29ea01cceb31cca002472680e925ca20f46208ebb1d0e3abc0438cdc80473994759800b1d6a00247268dad007600e402280231e6d01166d680571d6500e60228dad00023994759853d0a8e3aec01c8057840e11041128ebc8073004c74881bb0012393401d800b1d6a3acc02b8eb701be01cc3a587e5007227da02bceb300263a440058eb51eca23c42c4849b13ee1a5c7104045a46a19c201cc5891745008e3fb87fb1eee1d544f98a8e802b130c27640019cca00040118eb6800311dc0048e4d01d2002c75a8eb30786019c0098e91010611ec23c8e211d62016489c91e325ea05c40c98e870356005406f80e51b5a3ab40a0826b04ee3ae47558e9d0a8600040f08016802b06ac0048e4d01d23acc0098e9100163ad400a87770ef21e0c3018157051a162c75d81bb099e337a00ac1ab09a2002472680e900163ad475984b700ce004c7488083151e4b942a18ebb1d7206ec0a08dad040e00ec039827301fe1d2a009c0091c9a00540d480391d6e004c07185d91c420114758805708ee44e40b881cf0f2e1de403481c91d6501a601c8eb7002638840228eb100ae11dc89c8059014a0d940058eb5078a053c20385b301d9015e7328039002a3adc2ec80e3035201a402b87790f2e41f202bc0091c9a03a40228eb100ae0052034c0091c9a03a40228eb10072005475b85d901c6002c75a84b909c6204c3bc805798224b9429e8df51d65011601c80131c42005475b85d900163ad40978044809711f486a40398072015c0048e4d00963ac4024800b1d6a005425c81a9010636b406d8c968073421c01c405780ae14f40348dad00da391c759406d83060052034c06f001207140a340579cca00247268c1100ae36b4156810880af3ddc3a880b1001239340258eb1009201bc039903d246a3af4026c4bf245d012e0e280091f7a051a023cfbd1d6100560dc8ebb002a19c402380130212081a023c6711d76005475984c109e2011c75884330601011e75d84c109d6126c01c4013801239340bc8012808b421c6d6403986da388200ac1c5002a15542658425079e0084004800d2196161c63e93090b9e028c0a381bf1c4204a4034401580120034865800b119e1292006c4cb094213c2005c00b1c42005474880091c9a05e4009804b1679002e00a8e91001a3aec0d4804709163adc00684950926002c7588d2500ae05c401c80450e962fec6d68e010e7d00e60268038801b0134759935b0019015e00a8e9101c63aec02b85d9039d013600a8e91008e122c75b8477001239340058eb100fa3a1c03f81a302e60234048804d00da022c146867303823abc14c82931d5a19e413587cf049d02460048e4d002a3a4403e8e8702e6068c03f804d00da011c2458eb7092611dc0058eb1011636940cc8359011a0a3433981c11d5e0a6433c8250811b10bc259806701c6414c39b90a880fb011c24a84931a4a0634036808b009a06fc339859d25a62d1400e80a10716058a026c04709163adc0058eb1085e12cc00a8e9101c611dc75d85d909be204c802804c80db011c2458eb700163ac421784b3002a3a440718477098e3aec2ec841909bd011e00a8e9100163ac40048e4d167a3adc0718047019a12bc2638ebb00ae06a42ec81cf02e205cc89180a31d0e36b400e8bfb02d21d2c2c485be808f2cf475b80151d22002c758800d0012393403680470a7a15547598e65096610bc8708f791821011e01c80471b5a4c448918171167a3adc259806700da005474880e3001239340968e87051e03ac2d785cf08e207047578fdf0cf23aaa023cb3d1d6e12cc0058eb1077e019c023806d0b72005474880e30012))))) (q (q (q (ReplayFast.packedGroup 6 0x223407f89dd010207f431f8873007201ce0c380718ad20cbc09340398102030438b8de10d9e489a018c1af0ce500a601480310d262e6a018c6f300521a0c446817d1efe06d400d8072805301c44a6803102c600a2018c03100e22dbc3ee803880e33ec407b816323ea03dc2c2807107ea1f8c2c2870702fa140408c856082c705f443c837d0b86431408cc92519ed01c62c287070a02007c017803316e60b8416380710cea16ac68940f78b0a1c1c0be85010de6046407b801f1032085207bc0290b0a219c07b808507ea058c20b891c82c702142c283f5227103de2c281190e0e223401885010de637e40f58ffd01ee2474949805f1aaa1864199882113e20b9208cc68f02c503de08c8707111a140437981eb042e1bcc2808031021a1c1c0f5811901ed00a62c28707111a00c40be85010de620649ba81631efe05d46fc931f03d600a408c810d056203de45280f680533ff437987070a0207ac2c2888d123a017c6aa861910420b940148d7b029105d62c2817d1032105c2f3891c82c71c1c44680310a021bcc38f868d1bde355429940f78b0a1404379803501ee34ec7d04159978e0dec1a64121a06e0a2a04ec1130a3d022e1ef83331ae228b2024c033009101ce01588e70111012634185ff048a072a018c03100e601240be8a55011626d4210870f0a021bcc0f58b690ec20f2c047408ba2d626d426586f324f2109a018c08b006216147d880490e1e05f428086f322f614cc08c871f1c3a228409081f310c5022e018916b136a132c2c28073009205f428090b114e22b741e28b0910c600d44c9871f0446016402992d10516338c0a440318b0a14043478e19217e0ff40be8e1d00921c3c280852f0ac6202c1e289930a021bcc01882fe80e701249278585070d0126375807300921a3430f8271011626d42c281c102fa199421088f71c6a0cbc13c40499f6201cc16f82dd05b60b4c024870f02fa140437985851c32247429982b10e3e18b2039c2df05ba0274039808502b101ce04e82dd05be01cc0accaa1006901ce0b1804905a60b6c16e82df02b201cc56e416385be2294189407382fa14042d8868f00e62e2c5b48dd082b31bcc0be852d013a022c297819f05ba0b7c54982db009214042de81590e4a0b74169921e82b3374447d868f032201ec0ac409d81160b7c16e82db0dd601240be850104e2027402e805f00b217f447d871f0322067c2c9807b0b7a056611381750fa102760be85010d1e027415c805b1ba1022e16e88a501160564452910b1ebe3824672916a82b32294591408b8e3e2c22044c71f042e3872024c16305ba0b7c0e88049011600d41e689b4809301240be86f3011214c4413408982c60b7c34186eb038e012428086f3011205640e7861e82b31c3c15840898d06058c375867b0112074416e82df006a01247d88585161e108412081590182086c03d86930ce213cc1b8864f044e135c09c8efe82b31a0c0ac867b011212720acc08b02b1074608c8049936a012426680210d46109a0e5cadb0cf501260b182dd05be05f434180491c3a00d4550891c8093058c37581c70396239c02441cb839624720e7c1c1059d072e0b182dd05be071c189821683930bac4ee4163a49e16140b141c782fa295203fca0d1296072c5254031806200a4017886305aa01fc09e81c680ff143416f802f00fd071e28682df05aa46ac423407f80fe29ba0e0c8a5030106e68ed824d11a106d635487071a6e1aac67b41af83aa00120d6ccad0e4906ae0f287d88347100c204805916bd066628090a522f5064e42b85210535064624c84f2831b11bc545418b8ff24cdc1d9418999c62d9a02bc5b10fae0c7c1fd868b0232308c02b4187821e15d460a410f8e6628da07ac02f021e03d421641858d6e05fa06bce2d01ca035c6c841838056006c10841818d3e307c677417f991e297205cc0b9147d0036446800c82e7022436b41638bee08a20afc64d0629057611088be813f027c72f41579716119208fc5ad023d053e1b281c6826b0d54381413395da2be2097c7cb168904b601e8c9682570aac007412981122262091c6eb03e9048628584da8237040427c8153181e38ac0e94115865e3c02084c6171461041e060866a82071b1c6c940ff8182044c1b740fd86a60df48628b1f0d462f840df8dc081ef0b9408d85a90a6d03ce1778a6681e331ec076cd79086a35ba073c88d0665038e5bf8c7c81bf0bc438a80c115fd036e2e384c912fd03666148010818b11dc03d40b9805a35f205bc69f05da172469b40b38a0645e2058c96105e102be56b8620815b2eac1dc40ab92e63dba052c681154d028e4b481430ffd02462f98624811b3efc81993308107295c51d8411143d01fe378874680fb079c9a8402d8b5a1a1c01686f124a2216a016c8a905da1a1c2d6801b242200b2039c7d71bf501b61ef83331a22293439a897a80d31bc408e81870cad019e0cb801080af02845d2404d86ba22340738cc2809300ac044801b01160864341867a808f1f4c4554041857a1a241ae838103de491c38486a10d2622ac0dd86ad050100ee4e88a5b13fe293454f89e28073057428f402388522adc0c540139bfe2932006c31d07ae0f7a005c1bf1999002605f81bf01fa00d2000c0131b5a00040048eb10ce211342238ebd009a3ada004c001078a363c00082750026) (ReplayFast.packedGroup 6 0x12e422e404b9dde394c780851b1c723a4c5de81a90baa435488d804b08ee031412b8efb1eb231f436c401780c63c0c7a8804f1ca600848438e39028239bc5ba8e931626035429e8c110dfa1ddc2ec87591dfe01d48e340018232018c7818f51009e394c7de8eef1ffa3a9401b80210036421c71c8097084e1094320853d000201940ef80931e0205047378b751d2603a460880170eee1d647e791c707ba0412049cea51c7218a400086011dae15a40a582a119e9018e7a8804f1ca63ef47778ffd1d4a008400e801b210e024c067806301363bdc8648555132639bc0a58f010c5219040748cf50002429c14681df252a1daa04dd0871f7a3d4400d801d0042013c04980631dde35740e88eff01d63c040a088f1032a16d404d866d037e1c840b7859d095503ae21886708127394c7778e3902e22ef40bb814103763a2c7808e6f02ce05a4969858918fa165477d847d01263bdc21885430bad024e0dd84cb2192264c33985c50c8223841bc8307106d018e08c8f51009e394c7de8eef1ffa3a9401b80210036007c06780931dee10942aa8993011e39bc78089010c82018c074851b214e266c000898b0ed6077c1ed873c81273d440278e531f7a3bbc01b801d0036007c8438e39077e074477f81d31d2603540498e8b037e05a496985891df612dc23e85d308b9024e08c90871c723d4400f801b1f7a3bbc0278e5303a23bfc0e98e9301aa0efc7fe8ea5006e03ac4788e6f08ee3a8404983030eae30648ec8ee5254200020e9c14111e23c041fa8bd2819f132c2608ef703a23bfa04bcf51009e394c7de8eef210e05c404b8e8b032a03ac0a08f0118be39bc853876b0eea20f429e8bb6812f05c40678f51009e394c7de8eef1ffa3a9401b801b210e38e42668ef703a23bfc0b584bd1e063bec23e818f0eb6471c04b80431d26095c76b81d9057d063e3bc818f1cdd07467de8eef085e19c2052c0a5041e3a020b2c1cf129502961078c8e81331c1c0b480990149040651d894b146a0404728919715fe21b44114133832619c2079c5c7094d037e44689e28163277440381c8814b0294058817e81b722340998709257a21cc3e29149132102c63988e81014b223445286e30db6003405b88ab076e0abc49f81db0d2618e435e82ed0d8216bc06d85ab0ad2070c0a88165014a07e41f086211499029644687090e0a1bdc052822f0e2e21cc3e289cb22922ec405840a581e6116c4f180a50f921edc132894a81b702dc45586db127e0edc31c85af014e1b0435e86e3111a07440e980db04263efc86c861e814b254405280de81b71b8c310888d01b5076e2e385c919a5074e36d85ab0c71074636d893f016e22ac006888d07c2074410986852649074605b86db1156223400683e104261a1493f87631751073e1c189e281b7293406d418d9f7e2a540c641c78e6237aa0c5c10103b50536089858e818f062c47e814d018e323a0a6c3b3054222940a682c083170034382870903160ed41d9888d038e043c0e781d1148227d44f181e103a628d48a291f91295074e0e8800d111a278c38489f5076a0ecc382818b038e274408781cf148207843378a511cfa074c48380a70e4e38da0f0c88d13c61c244fa84fb0f86256c2f48a5b0d262e620edce2f05e1074e6c989d90cfe0fa20e8c709111a1ccc4f789dd0e12003408781130e6628f427d8a43039e07445188573170604048fc894683a31b8c06c81f905a217a444441cf8e0a072e5198a56821f043c51d41c7818e071c00681cf0e66031c382868d03a2072c47941d1818e19920e7c0c70e0a003452b81c70d1a19940e5c0010e0a1b8c30f81cf099a1c9c0e541cf9ec6427c0e5cf030c563bd20e3c00d0e0a193c33087271e0500360068e81191e003644681af0019053634f832a801b22341ef88a50fa62234060831d07be2294525869914ae18cc09a802323f200345d389ff148227d44a584fb0b76494c2f4869314b504c64a589d1145a0b5c52d833913fd038e360883905d9036e5db89071c3d008e33e80c113d9003601181c703ae22946e0800d0cca008c0e380b783ae28e2011c88d07bd0036452800d111a0f7c6c58587038e075c6e080b70046130c26682ed01b5008e2158cd309e225140118192816f223400681c7063a0f7c0ec8d8b0b0e0ecc1ae814d026242145db846901c61b8c39785c7016d053618e8ffd0ec60532071c6210b4a027c5268ea8816f22341ef81c703ae19cc357800d1b16161c05b84f101b7251426b80239f7a003a006c1c701820c7444686f3242216ac3d183df03b2075c6c581cb01b6003439786d5016e171c6e0914f06ba13c44a2802307ee0bd465d81cf02ae11841138907010638ea06dc1c7111a0f7c0e581d70b56140c90880c10e0a036c1b182ed0e4e453c2cd85a30b42445407181cf81820c742d2809f060e27d20e5c1d72422072c38282ed0cc9072e05b8dc10cc9071e0e3831d1b16161c13c41c7863a22341ef83b9076a0d740da888d07be171c90885c919a62e620dacd8b0b56140c27384690ef609e40da813b1c0906d60a3852f21e236ea0d7c733020d06465ca864306a62bca0bac55707ca145a0b5c4c1133d05660b58169003a05620b1cbb5178a2f5c17d8bce824f0d8c39481c2823322cc39988a281ff0ddc02040b992e602e207bc63711a100e639988970226)) (q (ReplayFast.packedGroup 6 0x13c44686f103d62a547df8d35011d009e055807d0d0a2354055807d009e0024349888d0de219748e6878d0166015401786bf071a4e2402881eb004e3ff405d40278306149c0139311028a0f8c4a6808a804f0f7c17987ff05f21efc05183331b560a4434d820b25d20c0c0d280270e5a2a140ad4051911a060c1ef8211160e014417987ff05f21efc199829105da082c18181a1072203a47fb822b0686311a017c6850cba00248e6888d0d2601f43c680b300aa0044312824d14ae1ba453680d901a21afc03f802e81a34844068407f87be234403f9311028a313c045407f814601fc34d40d98dd229b461185330a6e1c8c091876710c502ce004807d0cba113c05940b99476292c041892b0ae23c82059c0110f6502ae360868500fa1a7c275894f00120afa03ec3fb0b621a1403e84a3022e02ac97d8a6d160902ae37486bf1ced01f64468ca107f6002434980b906ce29b428189a8809f00243498685111a1b94371804f0b620fec6508cb714da082405c8366809f1c140048707239a1a4c384894d111a1e34027897f0e56453c19983df1496020c7358ebf1619013e446869300121e3438287070e12473419983df129a0b5c0418ef0805f284c5eb85e902c500263498685111a364c02783fb07f200bc00486e50dce1b8c310807d171202ac2d580ad90a622f454a85bc81571a1401780090dc618846c9804f07f61a4c373807d171207e438386f7080202a44468d93126204c411781d0801300bc02783fb0d0a364c2008693015a002434f80fb16fe09442b380a90de207340db40098d26013c01780ad07f61a146c983f9111a1bc434c80090b56214c92888bd02a216f4055897f01f2178c30c86a10e5a00441878a5b13c627444ff84972409002645286d3009e229401780ad07f21004378872f0d3e173c0e6870b0bea34ec0868008815b0fec34286e90a0202cc29483c90a4a2e040bd8149074a3582017c04f07f610043428d930d261bc432e8613089e036401786e50dda140428181910d4209443b381f7046208cc3608982805f013c309865d089e03641fd86851b261a4c01783ad069e1d9c31940a7887e19c2017c0a70cba013c309844f01b20fec3428d93080202a41fc86930de202b4350802f0dde05cc08f81bd1f7a41dc6c981770e4606bc6b0832c835f3b741d0814682ef1c94296813504ce0ea40a441359ac2077a08fc35306fa2f1a017c0ad0d42029c02786851b261a4c37886e71f7a047c5f09251171214b41278149005e075c0b4411f809e02b41fd86931262184c32e844f01b21a146c984010152094409840ad809e184c32e844f01b241dc1fd86851b26100405483f90d261bc42d59251117a16ac545802f04a62212055c3fb07f2214c2d58dfd0d3e03e45bf85bc814f1a4c3428d93009e0fec309865d089e0364378853124a20fe420080a90a6214ac3ce8251126204c2027c6851b261a4c44686f1009e48442d58c230a0631f492885a712e6227408f80a7027a04dc0558b05095902ae36580ac814f1a146c986930de2013c2d5925118fa223428185a712e6227473b86270dc6016a027c1c3009e229405385010d0a1bc402d8625049a17cc047405b80b60732053c91d009f1a7c6b1804e80ab1414817404f83861a146c98693111a1cbc055804f063e015408b404f83861cbc47886a1136e06e434281c30d3e1a4c4468d611216074c45286f1239a013c0f081f9152a3efc0538a090c3e0bd418d86e910d614dc2b48a1f026a08bc0d740a7911a1a4c34286a112161a7c0e981c31ac21cbc2e789b70372473402781e103f2364c05381bd0c8e1b041dc83b70e4607a429c853b25d215a409a81af02ed07a644681f9136e473435081b90d0a1a4c485869f03a604f41bf80bb026a074450f41e18d0a189c00886c1143e0ee41db8969027a0d5a027c6851ffa3d44027862706ae077e36083b683871a146c9888d0d261a84485869f03a626dc37186f70e521c9c38385110c3e22948e681f9152a191c0b681d1143e3ff4342861f0d7e00344b487ff0286070c17641d381f62e243738da883a3061c0d741cd911a2af20dbc011026106be0d7818f93962ec409641779296090c50f416f9f7e2a54289415982b213d4060807110e61f1480a82e705e21cc434c897682b313d42f780d900e221cc3e281f901824054096407182b22e6c04080c102b24af403889b282cf030411f41598e66020406086990382061c1ff8716829f22e401c892282973414194412d8e6627ea08cc9ff13fa00e44df41058d162c0a07dc35310f22f841be82a5023a24942e6816914ea0562075cd271cc1009e08c802681ab046409640cf82324bc2062c1190f3d02c608c87ba81372da40a7409786fa003204ac6ff0661024e3438e1280eb371494040658e6621cc3e280b080c71b9c5c482a70e0a1ac2025c76102d1007600e825d04be34ca00ecd0d04b6343a00bc0d502f206a49a68a5e800304648438e391ea23ff47de804f1d4a3bbc72980631e06000477b84bb031e1d6c3cb80171e0205047378b751d262ef4074854701aa30ac61381cd0eca3b5c12b8395051a0afa00bc3931cdd00060318f031ea2013c01b801d1f7a3ff48438017009605c4000404b9dde394c780851b1c7235740258e6f1f321ddc4018fcf012a3a2c0db816901f6162477d847d0782) (q (ReplayFast.packedGroup 6 0x223403d8b6500ea012a00ac925164d0006047808100e2000403d8015111a3ff41a0926b040236ea000c049011e0204327802106ba01c4338888d0d1e206403283b1013e1dec32f80a100022bec2668bfc80cb020405a802106ba1a3c1448cc30042023c4468065239a13348c5926b1eaa1c1c844871b0e710196024808f0102193c0388671111a027c0008143027e135a024c08f0102193c010835d00e2027404980490d6207bc26680651032028c1dd83b70e520c74338888d02563ef432a9173015329f40d140a386ba20643278671111a027c00083a70256499c7de87070df10196010835d013a023c04080490d6207bc26680930c9e01c4338888d00f63ff404f88570ad20192024c0490042223435480a300f602a45b48bfc81530204010835d01d60eda051c6a900421a0c024809306ba0274446867301430d74015801b0112156a024c09300420d7404e8081011e01c43388035019a0e14358934b239a012440c85870a0d0126446807b00923ff407c8216813b0a8419240938986024a032c07b03f20192049c4f1010300841ae8071111a1a241948e0d057a1a843498081013a22ac1c2809300f6245c4c2409d804201c4350888d06ba38340eb814a81030df461080751a3100860a688a5013a00840f78bf709e100860f78081011e01c444681670146008405083cd1eaa2ffa050c0c1014219c2051c67100e2023c0f780810182109c050c32f0003000432c409d8182223411f877b114a0e040478071006a027400f8033014220747dd8232814307bc33886930d0e18cc23a80a11ea21ff425281930a5a102204ec8a503de023c5cc82f719a5023e04781130159023e1c086990d46023c1518e4e811f1c1401a8071013a06f435183810102030449a9371065e023a04ec62301f9023e11c812c80e3198c34c8666809b223418b8474806b223405180db0b9203cc01a804d242211cc0ed87270d421a64603807b0cc6024a026c03501e6036c2e180a901462234026807b045e07e4047804100e1023e01a80db0b92028c399814f05d901c6089836104921ccc04789dc809b00d406d86870b5a028c05485c9009a1a9c0ed888d045e170c0c386a10e5a024c41980e302260d8418e871710e61ccc3e28070809b22341ae8e0d05d900d6051803501b20274347804c813b036401a835d01e6028c446816100f500d60518035013901c64fd8aa5081a072201ac0f301522234051809f047e118c06d85c30e120e048ff80710de6140c0f880bb0de60cbc43182b9006a09b40d340bb8a061bcc38486a30d56119c0f182df063501c644680bb00e103e602f8dba81e7036c0518549022603cc45281db0a3d026e04d8bfc81e7036c0ec872d000903ae1c0809c81d3223404f40dba48e044c051858e811f2cbc04789fa81b3044c051851e815b1a6428f40a981460d4c1be8bb919860532051c0a30152161c3788851054a362c1c280d9015a16b40cb8b4b0bde1e4206cc707101e47c46ce89d50c961422056c7070de2223418b84c908de1a8c9358d9c81532b0405486f1015a1c440c3864701462234068c73313ba28c40838523128d02ee43980bb136102ae4468187015502ee40d8ab9180a2a8c57640a981462edc11780a90173011c64740a981521bc405687110146223403580b793221ccc3988aed13620c840848a1c816708bc446892d031d02b63428c8e8153030408a40a388c2028c05680a90c3631f42d589c70012140c44680f309e22c1408286650d460632056c5ab0de20d4c1be92510c3a31f41068c22815316ac4e3815708c2028c44680a90b56140c7df80ac8153118405181570ace16ac4e389ab0152002427981f90a061bc433f86a3039a0e3432880b30e4e24e418e82c5016e15a439880da816f0e544d9810a8167028c4d585ab138e140c378888d039a2a543938729127239e40da8839013102ae4d18065911a019495e40a38a061bc4388861d14d9009637f8024812314b42c3400b82d6002a045c85b008f481c34f8bab008d020e07f805080d7216c02ac671016e1a6434283ab07a2020c02a8051004e1a4c44686f10b0e215c47f806b0e22065c91e8f9122b225bc583811116a901ae2c3885711fe4484446848304a2161c5db83d900d62ba454a80ea80d726f44e889bb137e24f44e2832100d5020e02a80510d0a223437886270c3e060c37486e300b6020c04582ec811f0c845d8408b911a2bec3198333028d020e33886850c4e22347df8699085201540138587061501563428fbd0c3e1b8c02a407f93ba312c54d826113f5015644686f10c4e187c374923e80a3015404181c10d42009c5db888d093e0144176888d0056060c11687a90cee04a203ec9530e66255a028c6eb00fe0704446849f239a01f4028861b12d219c2028c1c10dd6229403e851107460142041c07d0e120704446849f239a009c35086f1017e0e443ed86bf0b9206ec1e9831b25d21bac03f808300b60522041c6eb0a2219c41d18011017101fe7fe8fbd0a2101f63848685111a01f47198929147101f63428c330d32234202ac1c1004e161a028c0270d32191c008802f8ce228d451d8a2d1256020c22b4027801225348fa8685005e009c1fc8090804f013c0138501005e223400480511f62218c1268b730a6221fc5c04051804e1a6402781990b0a009a017c0270a02) (ReplayFast.packedGroup 6 0xd63788579006a01940aa8039114a31ec6bc8ffd0f0e421c027805b00aa02f2032c039006a1b7436d8065111e2c647208c7a80cb00e401a86f1239a198c6bc8c7b210e3ff43bd805a8073019401a806900721bcc338930b00ee161c0394069806a01947b8871b0e3201bc034825480df223c01a806f0ce21bc437984030b0e0a6a032c671006a1bcc04180851ae611440324085810619c437886f5087611046c186670032084c0098d1a810719c401a86f30072020c6bc843f0b0e361a041c6f10d861212040cd510936323203dc06f00da03b2031c6f10dea095c109806280ef11542258d6e80e735ac2268d8680e303c4036c06d25b631c2036c433088231ba034ce110945019e2a98d6880cb161c6ba406380c6095c01a86f10de61bd45db80131a39018e01a891280b719c438d86f10de61c646c18c7b085e35bc20182d50b06014c1cb4057949a3472027c0c1065e357201cc6f1274d00d601c88a5006a013c15b86db05b1013e5cc83ab0073013c01c8019173501566f882c2809f1b84027829f053a4b42027cb9b00320afa01ac035083d01363788662806b0eac01a80190071012e02e902c809319c437886f3088e10ec6a98d6701920f1c1018cb280731bc437a821300d900d600c86e1006a4b4414f88c3065e0afa01ac2fd053a08b400f80330de21bcc33885a50812198c6b78c7b24d610d46bc402d804a296a015c57b27710046008802580022532010c5e50bd23142008c0df14961cdc0084015911a025c1ef4011946a05fc00a870514ae004438487070dee1b940108693011601ac32389f50592292c51d89d114b600bc33889ff09ee17a44ba878f0a9a116452085b92691008638489f5002a022c349806b0c8e1c1452b87070592292c51d8a5b005e19c42f4802d0f1e290200aca510e0a295c00887070dee22342f28015059200840118a3509ee21941f2836a80430b243828a570bca004438487070dee1b6c5258a3b146a13dc010810113fe009443287c307ce0bac5168b390a9d008651a87071476292c16480110db622340108a2d0cda059472240218e0a295c2f286f70731005638489f480231c1c5db400980020df46e28abb05da3a02002cb6103fa2ac2000c0b9000222340048015000a0e04345832f06210016000800500221afc02a4011800200240cb801500ee0082002c88d0002002400886d1045e065c01a80050de200ac0268f9500720c74338873313ba04244a34039911a00040048011114a1b441178197006a0014378802b009a3e5401c80b700aa1cb40714039914a001469b802b800200240cb888d045e1a7c2648f95016d0086446822f016d00560008009032e0054731888d045e061c06840158da200040048197000a1bc400a831f00b6149c02b401583f200441178001000a1bc401a80150156008430a8054802b004436880010012065c01a8159010624ec11940118da200040048197000a1bc401a835306fa2e540978be0801300040088005006a0054378888d03060024647808300aa18543198020801300540008011111a07e400286f1001200ac01c89a3016500e64468a95030615a40c3850103d6016c69a853680570004008801503f2030403980b28043223454a858d02de20d200ac0050002004400a811d0d4617c433f8c1706fa498c01a888d011a1994057401580020044002837d172a2aec3788353006a22340978f3d17c23e3c17186930cfe1a8c92885b71a6a0d12002c001000a24e40028001006a00843828693073a22343938015152a05b447381268043005400080050d261c14373888d06a60df479e839d152a184404c401580020084034831d0029008600081970022001401a888d16a23efc61640158e6600040cb801103f2001433f8d930d2622344ee87090e0e1cc44c8856b22921f3443d822f2579001638287070dee000401a888d045e061c002804f0e66277400a89fb00562ec401081f900cd00ae4468106804328c40c3822f0e2e148c43888b7135a39244d74015800200140278733146200d435086850e0e061c11786f70dce00545c4831d12161c5c1ec851c800b1c2444689a3111a00d438387050e12061c11786f70e2e21c4399873115da249c4c881c715722cd4617400180020d7c002838503aa00ac2da80630096000400281d5005616d41c2806306be012401c8113000a0e149a586f3049200040ea802b0b6a0d7c05f80cd1a6e06fc03183b5006a08bc010813517aa361a031cdbd167206fc99a402b800200140ea83850072044c01588ab0a3d012e36d8049a1ba0082002c005114a0bb4010402b911a006e04f823e800b0004015800503b2223400d8048800b076444684c301360012024c4c3175500ae00081d90096018c000835f006a2234074801b000a0ed44558bfd099a498c37286db167201241f0802b16ca0d04032881f196901963738705043e19840ca81391b75018e000888d00c6006c00286a917f9018e0ec80008097358c01c811301860bb428f404984ee0f82015c76107c1006e1af80870056006c0428089033500e62a4800080431ccc398851f00722a6200ac37d06a6031c1eb4001806a19c4038808f00420d74040800106fa091c00a86e70e0e3cf4024881900c6161c06684c3099a05a416a800e8093000401a808f00420d74040837d048e00543738f3d1712)))) (q (q (ReplayFast.packedGroup 6 0x348200fcd87003b1afc00d401780361b6c37986df006e010c338801d002e15745db8d7508821afc6094017806e007433880430036005c35f807700e5005e00f801d007e010c01b801b0d66006438d86f10e3a1bcc38c840309360f1498584770d4e080c53e80a90046017464c8cb90e92005c14688f91a0d008e68e898f1949007e00e8671008600dc268801b00321bc438e86f31a9210fc22a80611a8a35341e28aaf276a02a402e401d8de61bc402580230dbe1b6c01b801b08064bb41e28a7d0936121c7ab8691205a007c00c871d01520b5438d85a10dc2050c09e819f0ade094c00e80431b72161c29e805508ee00fc02681a920de194c3a58c7f00061dd4547404d8ca6320a025c6710086006c01b8023009611340a1804d009d017e2be8550809f1afc684404d804604f43388043003600dc025844d0e361c7438c804d0d7e0a52026c03f03521bcc2c3853d004619c4021801b006e012c2268a5f0e961dd454786bf19b5012e0a180190de21bcc37a8d4319fe012c23b85870a7a04f46678cb118221ddc7bb87590ea2471c2098fe3192234540d58d2880971b6c37986df216a4bb201fc043006e006c02580191a9619c437886f3088211346bb8d6d1c220f142018c9b14fa11dc0274023808600dc00d86b300321b6c38e86df004614f42b092f9097e19c4026805f007e018c8fe8067072a0ecc52781d719ce04dc339828d05520ad46648d23195634cc0d98a8f1fb23e6a033c6f10de61bd40ba4063806e19c4021805f089a006c35f8d5c80bf008c97c804300321bc4379805f1a82354470883c5080629f464684770ed2344202fc01b006e010c01192f9009a12fc00c805f1a86030466781b30f4e01c4694405f803600dc01192f90d323d5a026c671097e006437886f31a9613ac23b804d1ada38441e28a7d1936013e3b48d1e809b1134025c6bf1b11008e025802312263612011c04b1ab6010c01b80231aee4c2c0278d6c8047108c011404b808600dc025804d00be029c668405fa616333c027c44b0ce10136025891319ad012e0218019036601342a08547009603044898d491aea1e9c1748d2e809b1bcc5db804c80471bd4011404d8dea008c025c6f306e9010e36d86f30dbe010c63b8561176d010e4898c79006e4be433884bf0a7a31740d986f10de61bd48fe804d18d6012c630813709d6316c23b8a8f0eee1df43ac8fcb008631bc0ba8c6b00321c741d981d719ce19cc63382a91f363192021c01918d21bc43798e11078a29f462c804318c5012e6358671003231a437886f30dea07141cf8a4f028e280c2ab83e5009631ba026c1b3003231a400d8143027a318462d80e1151e1df43e08fcb0d7e0064634801b0d66013431486910d3a19046328291272a40041598c6318ce095c8a5404d98f61bc42d24045949e0f7a01ecd671ad210ec637403780361a6400c801b009a37da01ac0190aee0394634401b808a00d400c86f1009e18a401b817f003631a46998d230aee40047f0874b00f24c6c02f401b82fe00dc0278629008a00d400c86f10e3a1c6437a801b042637cc0ee803d0aee018c69693931fc21d2c03c931b0cce360a031c6710de2199c445403d8de205fc01a803c80bf199c6a640378dea018c137803503ce44b402f80370de2084c12b804f008a00640bf806f01ae019c63a8c5918de1ae4887847f18f6138431a8c7080cf1c6438d84ad0de21bcc0428066810f00940e740858c521ae40428d6f1a521e9431a8d66810b18a45fd874b0e9a1fc43ac841b221e327431a8c9280df00646a38c691916350c3ca8bfa80c70064378801b276212146a6401b82fe00d4378801b007b31d435c806e803701140bf80350de2006c69686b90cce34c200dc04f02fe021401e8629006a1bc49ca87a11fc21d643a58e1b2636018c3338d8300362fec7088d6e810b18a4022803518c6342c68d87a50d72345c31a8d2081071bc437a8012809f00d400c86f10cc2193c6a68d830d7605fa022c0190de21c7438c86f5009e198432791ef008a34841418012808b0064378871d0e321bd40f2804480d327ac68d4063806a1bc43338654809f190402780350c6e1954338405b8516004a027c17f0032013c01a86b51a8d013e01a804f02fe1ae43208d73088219c2027c03518ea1ae40bf4035809e00d200ec019003a322c64282591911006e69080191a9a1bc438e87190dea0a2c64e8b9b149a006c23b8042806b00d437880690cce31ec6908d8700b6018a038c641237200cc213406f8cce31ea034c6f31ec213c42c384bf25f1019600c8d451abe34047be8c9280c719c400c86f10de6112c21f8d671a8a100c24d84770ed2324a030c01918d2112c6a1405d8ce21bcc015878a80b712fc38d871d0e3219c403b906d26fa14f402e833f0529015600c80dd01a6322a01ac039006901166f98212806b19c49d88071006a4ec433880190de21b6c38e87190dea12fc0278c7b1a9a018403b80dd00e6084c1a08257084e109431485551b12336c0d986411a62015425c8d7f273e0a1c090867925ba0114397405585221bd406280b106060e54199404f8de2121201cc05f00321bc438e86f30e321bd41098341225a102c24d8120806b1bc401a80390cce357201cc019030a350201ac6f10dea084c1ef86670149006601a80630de2121400c822f13a1) (ReplayFast.packedGroup 6 0x1f740058699111a0e3c3ed85b9002f00040e58021061207fc9bd82cb02a600ac0874013911a001c157800b0002000c38480c10d32003c42d81031af61b0c109801300f2005475385e11d1d005601289490232054c01d401183fe2554017937a801f2234016802500a647cc0178068801b022c028400b914a001c001869f00160c8c3ed400b800e0e3c0014007811600d43498699000e002c37287070022009c0e5802d004a003c00c8017002a19c43268145027614e438f800d0d9a1ca43c38306802f002c0088693111a005a00cc00b00221c1c01a86930d32223434f842b1b76005400bc72716f10056005800f0e0e02441ec8011004e19c4349802d0dce047400a8017007100563908687216229c42b7400f80161c1c01a869902662294007800b00221b9438f80370a6a1a1c390800b0022009c3738693023a223434f87270e521af45be8b7906920d2c07a8f97002a05a2007c035129e1b3434f8bf5001e0d4c567400f80161ca43498011004e009401686e70d32223434a8349006608d460488591082003c1ec801300dd002e005885b0e3e002400c400b806a1a8436682bf0d421a4c1be8be1172a2aec0054035806a1b0c03a885a80731a640e580250c9a17a4446860b26f625544268095000e1f34502895900cd00de3728533002100560168075019622348a5824f05c2265400a801301ce01b475140358d42229427480ee805f07f480a87c910aa4872006c64d009e019c0af828500c216c402c400381161a4c44680390d32072c01685e90006009c2d2802500ee489c02340038d32072c2f48003111a004402b8043092e2c2c11b873b006e00741848087005e1cb400683d4805f0cec397401d8b6a0d7c00e4003807e1a6403f888d0d26022c03586710c8e009c0168057006a00bc9758003000101fe446807f0116004a03fc0250d32072c03f87c9109216948cc407f804a01fc349802c80ff223403f80470086125c80a831d07be0034535836916162b8c11b8262808f1a640e585e5111a183442187d50086125c80a83df001a011c1b48ae3161501fe446803880f7334c42d4023866e19c200dcb9b0d26015c5cd87dd270e05c400d800102ba008c0164025804a294200fc025003d006e012801a804300940104005804a001203cc02500fd00be012802e8077009401d4077804a1912039c025123101c6012812480df0094307406d804a36fa034c02511a5019e0128b2880cb00945ab4063804a2b7a030c0251635017e0128a8680bb0094568405b804a2ac202cc0251641015e0128a4a80ab00945464053804a22ea027c025166d01360128b4c809700945394049804a2d4a022c02512f1010e01289fe807f0094516403d804a257a01cc02513c500de0128a0c806b009451a400f8ce249ac361800e80071a64013801100a23674001926a805713ec7ce86ff1f49008e9758670803f1a643978a570b72286a00dc4d30d12006a001c0030e71007600190dc8037000c93f40198006067200bc00324a100060008017171e1ccc5c940178e761cd4618400180022902003c7090d260e243ed821d15960bb2001c00700321c7438c80170006421c14540179ffa001a001c007210e001c00b8139028a006c33880250e361c74379819f003a000c0418cf3190a34740bc85dd067d000e00c8ca51956097c001401d8ce2001c37886db0de61bd436f8a9d151a0d6c1f28cb9196215b4029902d0ac62a4200dc017027e001a00bc01b000e005c37a80190282011200dc017000e0064378871d0de61c6437a90871ffa027c145893300ad005e003871b0de21bcc38c8671003635741128d57003a354c13a8635002e17ec6a8918b1ab2155425181411ab60c9c2ec8cfa803b355c338801d085e354200ec0070e361bc4379871900a6100c20483c7210e12a200dc671000e1c6c378871d0de61c6400d8d53087a10cc21c8d591aa2355c09d85870282100c0d6853d19f6332c23b8081182244c48e3401b8ce2001c38d871d0de61c64266801b1aa211242228d591aae04ec2c38141035a14f467d8ccb09d6304423b87770eb2471c8438c8c8037001c37886f326fd005e13a8d51088619c2003c0070ce21bcc0158932800f19c400d800718ee007c638801718de01b42178c7b0d7e31d200bc007002e1bc42d2866318f5005e37886f3000e1bd400b93a300321bc438e87190dea016c63140178c521bc43798403003231a400b801b0dea126c02c8d031bee31d42048c73099e1a7431b803509620d046328c63019e068466f400780321bc4379801d000e007c6a48d6b080638441e28477193229f43b48d1c803f008c00b4007802e00743388447000e008c226801e80471bcc2aa8586800f005c00d80191bee001c6c0401d8ce21bc4379801d00be19c437886f30806008a00ec6710036007403d8037088e10d435f8d72806f19c4011c07b00361afc01e401d88ee006437886f30dea00746ba8d450046126c649865304ae097c3c48d16804700646a280dd0de61bc438c871b0d4e005c00d8df719a2008c2548059081200cc07b8d2b25ae33746af40238de6161c29e8d730ce2005c37883c71a0601241018a7d1926050c65980691a0233740bc8064803b00dc37986f10e321c6c35386710882005c00c84870936015400e8d4d19b635fc66e84b71aca0a4c0d880d50072)) (q (ReplayFast.packedGroup 3 0x30434c81bd007a054c00a8e888023001c001804110b50036003800d000500160038003001a005c34980070006030400780050d3e307c03d4005802e004c00280250d2600b444686990396018c01188da800b001c00180c10e121a4c0078025005a002c0008011004a223400c89fb009601240228065000a062a00cc02f00aa046c03e4011801601c400380030d2600b444680010e12030434f838f003e006400e80108033223402f804d005e017200bc6930016001c00187090d322234020869f00322294670838f03121f6c2dc81bf002e36f400d4019911a05f470681808027229434980130052001c001869f0082) (q (ReplayFast.packedGroup 2 0x14001800100121b0494040058d32022c028866300031a4c0038003018200b400680250022000400281ff005e2552002c00700060304349800d0022003c0028bf68003001c00180c10d260034008800f000a1a84446800126f60e040f780308003223400880070d2601cc02d80030e120944006800b0002) (ReplayFast.packedGroup 0 0x41f10b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33330 : (runProg 6 (evenMask 217) (s33330,get4 s33330 0) p33330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h72 h75 h76 h84 h100 h112 h119 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s33330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,(R Z5768 u112 112),Z1758,Z1758⟩,⟨Z2556,Z6895,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5245 u124 124),Z1123,Z1123⟩,⟨(R (R Z1945 u46 46) u54 54),Z6038,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7297,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z459,(R (R Z4508 u100 100) u124 124),Z459,Z459⟩,⟨Z1340,Z5432,Z1340,Z1340⟩,⟨(R u121 Z2112 121),Z6322,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z7764,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4984 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1586 127),Z5613,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2266 u12 12),Z6674,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5138 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1805,(R (R Z5800 u112 112) u124 124),Z1805,Z1805⟩,⟨Z2608,Z6961,Z2608,Z2608⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5313,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7518,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z485,(R Z4651 u112 112),Z485,Z485⟩,⟨Z1398,(R Z5471 u124 124),Z1398,Z1398⟩,⟨(R (R Z2161 u46 46) u58 58),Z6394,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z7823,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,(R Z5019 u124 124),Z705,Z705⟩,⟨Z1633,Z5639,Z1633,Z1633⟩,⟨(R Z2342 u125 125),(R Z6759 u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R (R (R Z5170 u20 20) u84 84) u124 124),Z1053,Z1053⟩,⟨Z1828,(R (R Z5841 u112 112) u124 124),Z1828,Z1828⟩,⟨(R u119 Z2658 119),Z7061,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4278,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5350 u124 124),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2012 71),(R Z6174 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2911 119),Z7601,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4906 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5511,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2196,Z6494,Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u71 Z751 71),(R (R Z5060 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5673 u100 100) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u63 63),Z6841,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5201 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,Z5970,Z1899,Z1899⟩,⟨(R (R Z2714 u84 84) u124 124),Z7167,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),Z4407,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5390 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6242,Z2053,Z2053⟩,⟨(R u121 Z2953 121),Z7734,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z635,Z4952,Z635,Z635⟩,⟨(R u126 Z1544 126),(R Z5575 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2238 u75 75),Z6582,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3382⟩,⟨⟨(R u1 Z817 1),(R (R Z5084 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R Z5730 u124 124),Z1723,Z1723⟩,⟨(R u64 Z2474 64),Z6867,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5121 u20 20) u84 84),Z907,Z907⟩,⟨(R Z1762 u100 100),Z5775,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2576,Z6899,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4067,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5270 u112 112),Z1127,Z1127⟩,⟨Z1952,Z6054,Z1952,Z1952⟩,⟨(R u126 Z2813 126),Z7341,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4564 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z6342,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7777,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z683,(R Z4991 u100 100),Z683,Z683⟩,⟨(R u127 Z1592 127),Z5621,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5143 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1815 u100 100),(R Z5814 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,Z6977,Z2613,Z2613⟩⟩,⟨⟨Z298,(R (R Z4170 u20 20) u84 84),Z298,Z298⟩,⟨(R u71 Z1172 71),Z5327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,Z6122,Z1974,Z1974⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7562,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4659 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5479 u124 124),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2167,Z6418,Z2167,Z2167⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7834,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5034 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5647,Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z6786,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1060,Z1060⟩,⟨Z1832,(R Z5847 u112 112),Z1832,Z1832⟩,⟨Z2667,Z7077,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),Z4291,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z5359 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6190 u75 75),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z2920,Z7608,Z2920,Z2920⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R Z4916 u20 20) u84 84),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R Z1495 u125 125),(R (R Z5525 u100 100) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2208,Z6518,Z2208,Z2208⟩,Z3326⟩,⟨⟨Z773,(R (R (R Z5066 u20 20) u84 84) u112 112),Z773,Z773⟩,⟨(R u65 Z1694 65),(R (R Z5688 u100 100) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2443 127),Z6848,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1104,Z5213,Z1104,Z1104⟩,⟨Z1908,Z5986,Z1908,Z1908⟩,⟨Z2719,(R Z7225 u75 75),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z389 1),(R Z4442 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z5399 u112 112),Z1302,Z1302⟩,⟨Z2059,Z6262,Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7742,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4956,Z647,Z647⟩,⟨Z1553,(R Z5594 u100 100),Z1553,Z1553⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5735 u112 112),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6879,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1773,(R Z5784 u124 124),Z1773,Z1773⟩,⟨(R (R Z2586 u54 54) u58 58),Z6920,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4096 u112 112),Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5283 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u119 Z2852 119),Z7413,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4584 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1388 u75 75),(R (R Z5447 u100 100) u112 112),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3088 64),Z7800,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z692,(R (R Z5000 u100 100) u124 124),Z692,Z692⟩,⟨(R u127 Z1598 127),Z5629,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6726,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5150 u20 20) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,(R (R Z5821 u112 112) u124 124),Z1820,Z1820⟩,⟨(R u119 Z2640 119),Z6993,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4182 u20 20) u84 84) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z5338 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2874 119),Z7589,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z519,(R (R Z4666 u112 112) u124 124),Z519,Z519⟩,⟨(R u76 Z1432 76),(R Z5489 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2180,Z6442,Z2180,Z2180⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z722 7),(R Z5039 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5655 u100 100),Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z6811,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,(R (R (R Z5181 u20 20) u84 84) u124 124),Z1073,Z1073⟩,⟨Z1836,(R Z5858 u124 124),Z1836,Z1836⟩,⟨Z2674,Z7124,Z2674,Z2674⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4307 u124 124),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u57 Z1250 57),(R Z5371 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,(R Z6206 u75 75),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7639,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R Z1499 u125 125),Z5548,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2213,Z6538,Z2213,Z2213⟩,Z3355⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5071 u20 20) u84 84) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z5696 u100 100) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6856,Z2459,Z2459⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3858,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1110,Z5232,Z1110,Z1110⟩,⟨Z1921,Z6002,Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7261 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4464 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5406 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6286,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7748,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,(R Z4964 u124 124),Z652,Z652⟩,⟨(R Z1576 u63 63),Z5602,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2247,Z6630,Z2247,Z2247⟩,Z3417⟩,⟨⟨(R u65 Z853 65),(R (R Z5096 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1737,(R Z5748 u124 124),Z1737,Z1737⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R (R Z5132 u20 20) u84 84) u100 100),Z915,Z915⟩,⟨Z1789,(R Z5796 u112 112),Z1789,Z1789⟩,⟨Z2596,Z6936,Z2596,Z2596⟩⟩,⟨⟨Z290,(R (R Z4124 u20 20) u84 84),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5295 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1962,Z6086,Z1962,Z1962⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7469,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4622 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1392 u75 75),Z5458,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2145,Z6378,Z2145,Z2145⟩,⟨(R u126 Z3204 126),Z7810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z701,(R Z5014 u112 112),Z701,Z701⟩,⟨Z1612,(R Z5634 u112 112),Z1612,Z1612⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5160 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1824,(R Z5835 u124 124),Z1824,Z1824⟩,⟨Z2649,Z6999,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),(R Z4228 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R Z5345 u112 112),Z1212,Z1212⟩,⟨(R u7 Z1992 7),Z6154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,Z7593,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z586 76),(R Z4714 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,(R Z5497 u124 124),Z1461,Z1461⟩,⟨Z2187,Z6466,Z2187,Z2187⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z739 71),(R Z5054 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R (R Z5665 u100 100) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5187 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2683,Z7147,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z338 7),(R Z4376 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5383 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,(R Z6222 u75 75),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7705,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z628,Z4939,Z628,Z628⟩,⟨(R u126 Z1536 126),(R Z5566 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2226,Z6554,Z2226,Z2226⟩,Z3373⟩,⟨⟨(R u76 Z796 76),(R (R Z5078 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,(R (R Z5705 u100 100) u124 124),Z1712,Z1712⟩,⟨Z2463,Z6861,Z2463,Z2463⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3863,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1115,Z5238,Z1115,Z1115⟩,⟨Z1925,Z6018,Z1925,Z1925⟩,⟨(R u119 Z2761 119),(R Z7267 u75 75),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4488 u100 100) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R Z5415 u124 124),Z1336,Z1336⟩,⟨(R u57 Z2089 57),Z6306,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z7754,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,(R Z4977 u124 124),Z663,Z663⟩,⟨Z1581,Z5608,Z1581,Z1581⟩,⟨Z2254,Z6646,Z2254,Z2254⟩,Z3425⟩,⟨⟨Z864,(R (R (R Z5103 u20 20) u84 84) u100 100),Z864,Z864⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6891,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R (R Z5117 u20 20) u84 84),Z895,Z895⟩,⟨(R Z1759 u100 100),(R Z5770 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5256 u100 100) u124 124),Z1124,Z1124⟩,⟨(R (R Z1948 u46 46) u54 54),Z6042,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7300,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4548 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z6326,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z7766,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,Z4985,Z679,Z679⟩,⟨(R u127 Z1588 127),Z5614,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2267 u12 12),Z6682,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z5139 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1808,(R Z5805 u124 124),Z1808,Z1808⟩,⟨Z2610,Z6974,Z2610,Z2610⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1167 71),Z5314,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,Z6110,Z1971,Z1971⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7525,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z491,(R Z4652 u112 112),Z491,Z491⟩,⟨Z1401,(R Z5474 u112 112),Z1401,Z1401⟩,⟨(R (R Z2162 u46 46) u58 58),Z6406,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7824,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5021,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1634,(R Z5641 u124 124),Z1634,Z1634⟩,⟨(R Z2344 u125 125),(R Z6760 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1054,Z1054⟩,⟨Z1829,(R Z5843 u112 112),Z1829,Z1829⟩,⟨Z2659,Z7063,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),(R Z4286 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5353 u100 100),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z6178 u75 75),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2914 119),Z7603,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,Z5512,Z1476,Z1476⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,Z3321⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u1 Z1672 1),(R (R Z5678 u100 100) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2439 127),Z6843,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5204,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1902,Z5974,Z1902,Z1902⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z7200 u75 75),(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),Z4408,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5395 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,Z6246,Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z7737,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z637,Z4953,Z637,Z637⟩,⟨(R u126 Z1545 126),(R Z5589 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2239 u75 75),Z6586,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3384⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5086 u20 20) u84 84) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5732 u112 112),Z1724,Z1724⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R (R Z5124 u20 20) u84 84),Z908,Z908⟩,⟨Z1763,(R Z5777 u124 124),Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6909 u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4072,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5273,Z1128,Z1128⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R u126 Z2815 126),Z7360,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4567,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7792,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z685,(R Z4992 u100 100),Z685,Z685⟩,⟨(R u127 Z1594 127),Z5622,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5145 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1816 u100 100),(R Z5817 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2623,Z6978,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4171 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5333 u112 112),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7568,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4660 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1421,(R Z5481 u112 112),Z1421,Z1421⟩,⟨Z2171,Z6422,Z2171,Z2171⟩,⟨(R u127 Z3256 127),Z7844,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5036 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5648 u124 124),Z1640,Z1640⟩,⟨(R u126 Z2380 126),Z6788,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),Z1064,Z1064⟩,⟨Z1833,(R (R Z5848 u112 112) u124 124),Z1833,Z1833⟩,⟨Z2668,Z7078,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z4299,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5361 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2021 71),(R Z6194 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2923,Z7613,Z2923,Z2923⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R (R Z4919 u20 20) u84 84) u124 124),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1496 u125 125),(R (R Z5530 u100 100) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2209,Z6522,Z2209,Z2209⟩,Z3351⟩,⟨⟨Z774,(R (R Z5068 u20 20) u84 84),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5689 u100 100) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2444 127),Z6849,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5215 u112 112),Z1105,Z1105⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7250 u75 75),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4444 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5400 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6266,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨(R u121 Z2962 121),Z7743,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,(R Z4959 u112 112),Z649,Z649⟩,⟨Z1554,(R Z5595 u100 100),Z1554,Z1554⟩,⟨Z2243,Z6614,Z2243,Z2243⟩,Z3412⟩,⟨⟨(R u65 Z847 65),(R (R Z5092 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R (R Z5736 u112 112) u124 124),Z1734,Z1734⟩,⟨(R u57 Z2522 57),(R Z6884 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R (R (R Z5129 u20 20) u84 84) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1779,(R Z5786 u124 124),Z1779,Z1779⟩,⟨Z2589,Z6922,Z2589,Z2589⟩⟩,⟨⟨Z269,Z4107,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5285 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7451,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4594 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1389,(R Z5448 u100 100),Z1389,Z1389⟩,⟨Z2131,Z6366,Z2131,Z2131⟩,⟨(R u64 Z3090 64),Z7801,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z693,Z5008,Z693,Z693⟩,⟨Z1600,(R Z5630 u124 124),Z1600,Z1600⟩,⟨Z2323,Z6732,Z2323,Z2323⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5151 u20 20) u84 84),Z969,Z969⟩,⟨Z1821,(R Z5826 u124 124),Z1821,Z1821⟩,⟨(R u119 Z2644 119),Z6995,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4183 u20 20) u84 84) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z5341,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z7590,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4668 u112 112) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5490 u112 112),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2183,Z6450,Z2183,Z2183⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z723 7),(R (R Z5040 u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),(R (R Z5656 u100 100) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2393 126),Z6813,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R (R Z5183 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1837,(R Z5860 u124 124),Z1837,Z1837⟩,⟨Z2677,Z7135,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R Z4308 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5373,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R Z6210 u75 75),Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z7650,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4930 u112 112),Z609,Z609⟩,⟨(R u126 Z1530 126),(R Z5549 u124 124),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2217,Z6542,Z2217,Z2217⟩,Z3357⟩,⟨⟨(R u76 Z785 76),(R (R Z5073 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1703 65),(R Z5699 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2460 64),Z6858,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3586⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1112,(R Z5233 u124 124),Z1112,Z1112⟩,⟨Z1922,Z6006,Z1922,Z1922⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7263 u75 75),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5408,Z1322,Z1322⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z6294,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7749,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z4966,Z653,Z653⟩,⟨(R Z1577 u63 63),Z5604,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2248,Z6634,Z2248,Z2248⟩,Z3420⟩,⟨⟨(R u65 Z854 65),(R (R Z5097 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,(R Z5750 u124 124),Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u84 84),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1790,(R Z5797 u112 112),Z1790,Z1790⟩,⟨Z2602,Z6939,Z2602,Z2602⟩⟩,⟨⟨Z291,(R (R Z4128 u20 20) u84 84),Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5296 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,Z6090,Z1963,Z1963⟩,⟨(R u119 Z2857 119),Z7484,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4642 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1393 u75 75),(R Z5462 u124 124),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2151,Z6382,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z7813,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z702,Z5015,Z702,Z702⟩,⟨Z1614,(R Z5635 u112 112),Z1614,Z1614⟩,⟨Z2334,Z6743,Z2334,Z2334⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z5163 u20 20) u84 84) u124 124),Z1046,Z1046⟩,⟨Z1825,(R Z5838 u112 112),Z1825,Z1825⟩,⟨(R u119 Z2651 119),Z7017,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4248 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,Z5346,Z1217,Z1217⟩,⟨(R u7 Z1995 7),Z6158,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2898 64),Z7594,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4716 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5501 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2188,Z6474,Z2188,Z2188⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z5057 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),(R Z5666 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2402,Z6832,Z2402,Z2402⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5188 u20 20) u84 84) u124 124),Z1079,Z1079⟩,⟨Z1879,Z5958,Z1879,Z1879⟩,⟨(R Z2690 u20 20),Z7148,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4383,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5384,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,(R Z6226 u75 75),Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z7707,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z629,Z4942,Z629,Z629⟩,⟨(R u126 Z1539 126),(R Z5568 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2232,Z6558,Z2232,Z2232⟩,Z3375⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5079 u20 20) u84 84),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1715,(R Z5710 u112 112),Z1715,Z1715⟩,⟨(R u64 Z2464 64),Z6864,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3864,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1118,(R Z5240 u112 112),Z1118,Z1118⟩,⟨Z1928,Z6022,Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z7273 u75 75),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,Z5421,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z6310,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z7757,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4980,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1582,(R Z5610 u112 112),Z1582,Z1582⟩,⟨Z2256,Z6654,Z2256,Z2256⟩,Z3427⟩,⟨⟨Z873,(R (R (R Z5108 u20 20) u84 84) u112 112),Z873,Z873⟩,⟨Z1755,(R Z5759 u124 124),Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5118 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1760 u100 100),(R Z5771 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2563,Z6897,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3903 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5261 u112 112),Z1125,Z1125⟩,⟨(R (R Z1949 u46 46) u54 54),Z6046,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7302,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4554,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1346,Z5434,Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z6330,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7769,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z680,Z4987,Z680,Z680⟩,⟨(R u127 Z1589 127),(R Z5615 u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u76 Z2272 76),Z6690,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5141 u20 20) u84 84) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5809 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2611,Z6975,Z2611,Z2611⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4164 u20 20) u84 84) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1169 71),(R Z5320 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨(R u119 Z2863 119),Z7529,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z509,(R Z4654 u112 112),Z509,Z509⟩,⟨Z1407,Z5475,Z1407,Z1407⟩,⟨Z2164,Z6410,Z2164,Z2164⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7825,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,Z5643,Z1635,Z1635⟩,⟨(R Z2345 u125 125),Z6764,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1056,Z1056⟩,⟨Z1830,(R Z5844 u112 112),Z1830,Z1830⟩,⟨Z2663,Z7072,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z327 71),(R Z4287 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5356 u100 100) u112 112),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u71 Z2016 71),(R Z6182 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2916,Z7605,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4912 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1484,(R Z5514 u112 112),Z1484,Z1484⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,Z3323⟩,⟨⟨Z758,(R (R Z5063 u20 20) u84 84),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,Z6844,Z2440,Z2440⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5205,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1903,Z5978,Z1903,Z1903⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z7217 u75 75),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z5397 u112 112),Z1282,Z1282⟩,⟨Z2055,Z6254,Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z7739,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4954 u100 100),Z641,Z641⟩,⟨(R u126 Z1546 126),(R (R Z5591 u100 100) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2240 u75 75),Z6594,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R (R Z5088 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5733 u112 112),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R (R Z5125 u20 20) u84 84) u124 124),Z909,Z909⟩,⟨(R Z1764 u100 100),Z5779,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6911 u75 75),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z247,(R Z4076 u100 100),Z247,Z247⟩,⟨Z1129,(R Z5275 u124 124),Z1129,Z1129⟩,⟨Z1955,Z6062,Z1955,Z1955⟩,⟨(R u126 Z2816 126),Z7393,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4575,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5441 u124 124),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z686,(R (R Z4995 u100 100) u112 112),Z686,Z686⟩,⟨(R u127 Z1595 127),(R Z5623 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6715,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5146 u20 20) u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,(R Z5819 u112 112),Z1817,Z1817⟩,⟨(R Z2634 u55 55),Z6987,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4172 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5335,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7578,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4662 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1423 76),(R Z5486 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2173,Z6430,Z2173,Z2173⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7849,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5037 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R Z5650 u124 124),Z1643,Z1643⟩,⟨(R u126 Z2382 126),Z6808,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5178 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1834,(R (R Z5850 u112 112) u124 124),Z1834,Z1834⟩,⟨Z2669,Z7097,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),(R Z4305 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R Z5366 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6198 u75 75),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R Z2930 u128 128),Z7623,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4924,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R Z1497 u125 125),(R Z5540 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2210,Z6526,Z2210,Z2210⟩,Z3352⟩,⟨⟨(R Z779 u12 12),(R (R Z5069 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),(R (R Z5690 u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2446 127),Z6851,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5216,Z1107,Z1107⟩,⟨Z1919,Z5994,Z1919,Z1919⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7253 u75 75),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4462 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5401 u112 112) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6274,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u121 Z2963 121),Z7744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4961,Z650,Z650⟩,⟨Z1564,(R (R Z5596 u100 100) u124 124),Z1564,Z1564⟩,⟨Z2244,Z6618,Z2244,Z2244⟩,Z3413⟩,⟨⟨(R u65 Z849 65),(R (R Z5093 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5741 u124 124),Z1735,Z1735⟩,⟨(R u57 Z2525 57),Z6885,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,(R Z5789 u112 112),Z1787,Z1787⟩,⟨Z2590,Z6925,Z2590,Z2590⟩⟩,⟨⟨Z270,(R Z4114 u124 124),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5290 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,Z6078,Z1960,Z1960⟩,⟨(R u119 Z2854 119),Z7461,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4596 u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1390 u75 75),(R (R Z5452 u100 100) u124 124),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨Z3091,Z7808,Z3091,Z3091⟩⟩,⟨⟨Z699,Z5012,Z699,Z699⟩,⟨Z1606,(R Z5632 u112 112),Z1606,Z1606⟩,⟨Z2325,Z6733,Z2325,Z2325⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z5155 u20 20) u84 84) u124 124),Z1023,Z1023⟩,⟨Z1822,(R Z5830 u124 124),Z1822,Z1822⟩,⟨(R u119 Z2645 119),Z6996,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4184 u20 20) u84 84) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),Z5342,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),Z6146,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2895 64),Z7591,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4686 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z5491 u112 112),Z1447,Z1447⟩,⟨Z2185,Z6454,Z2185,Z2185⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z725 7),Z5043,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u128 128),(R (R Z5661 u100 100) u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 Z2394 126),Z6814,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R (R Z5184 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1838,(R Z5864 u124 124),Z1838,Z1838⟩,⟨Z2678,Z7141,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R Z4342 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5375 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2041,(R Z6214 u75 75),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z7683,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R u126 Z1533 126),(R Z5552 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2220,Z6546,Z2220,Z2220⟩,Z3359⟩,⟨⟨Z787,(R (R Z5075 u20 20) u84 84),Z787,Z787⟩,⟨(R u65 Z1704 65),(R (R Z5700 u100 100) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6859,Z2461,Z2461⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,Z5236,Z1113,Z1113⟩,⟨Z1923,Z6010,Z1923,Z1923⟩,⟨(R u119 Z2757 119),(R Z7265 u75 75),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R Z5410 u124 124),Z1325,Z1325⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7751,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z654,(R Z4972 u112 112),Z654,Z654⟩,⟨(R Z1578 u63 63),Z5605,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2250,Z6638,Z2250,Z2250⟩,Z3422⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5100 u20 20) u84 84) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5754 u112 112),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R (R Z5135 u20 20) u84 84) u100 100),Z935,Z935⟩,⟨Z1791,(R Z5798 u112 112),Z1791,Z1791⟩,⟨Z2605,Z6941,Z2605,Z2605⟩⟩,⟨⟨Z292,(R (R Z4130 u20 20) u84 84),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5301 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1965,Z6094,Z1965,Z1965⟩,⟨(R u119 Z2858 119),Z7491,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z483,(R Z4644 u124 124),Z483,Z483⟩,⟨Z1394,(R Z5466 u112 112),Z1394,Z1394⟩,⟨(R (R Z2157 u46 46) u58 58),Z6386,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7818,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z5016,Z703,Z703⟩,⟨(R u64 Z1616 64),(R (R Z5636 u112 112) u124 124),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2336,(R Z6756 u75 75),Z2336,Z2336⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1049,Z1049⟩,⟨Z1826,(R Z5839 u112 112),Z1826,Z1826⟩,⟨Z2655,Z7032,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z4259,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,Z5348,Z1223,Z1223⟩,⟨(R u71 Z2007 71),Z6162,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2908 119),Z7595,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4904 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5504 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,Z6478,Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u71 Z745 71),(R (R Z5058 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5667 u100 100),Z1659,Z1659⟩,⟨Z2423,Z6834,Z2423,Z2423⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R (R Z5190 u20 20) u84 84) u124 124),Z1082,Z1082⟩,⟨Z1893,(R Z5962 u75 75),Z1893,Z1893⟩,⟨Z2693,Z7153,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z340 7),(R Z4395 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5387,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2048,Z6234,Z2048,Z2048⟩,⟨(R u121 Z2951 121),Z7713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,(R Z4945 u112 112),Z631,Z631⟩,⟨(R u126 Z1541 126),(R Z5569 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2236,Z6562,Z2236,Z2236⟩,Z3376⟩,⟨⟨Z811,(R (R (R Z5081 u20 20) u84 84) u112 112),Z811,Z811⟩,⟨Z1717,Z5713,Z1717,Z1717⟩,⟨(R u64 Z2471 64),Z6865,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5241,Z1119,Z1119⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R u126 Z2800 126),(R Z7278 u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4500 u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1338,(R Z5424 u112 112),Z1338,Z1338⟩,⟨(R u57 Z2100 57),Z6314,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z7759,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4981,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1583 127),Z5611,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2259,Z6658,Z2259,Z2259⟩,Z3428⟩,⟨⟨Z882,(R (R Z5109 u20 20) u84 84),Z882,Z882⟩,⟨Z1756,(R Z5761 u112 112),Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6893,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R (R (R Z5120 u20 20) u84 84) u112 112),Z899,Z899⟩,⟨(R Z1761 u100 100),(R (R Z5772 u112 112) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2564,Z6898,Z2564,Z2564⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4059,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5266 u124 124),Z1126,Z1126⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z7322,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4562 u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1347,(R Z5436 u112 112),Z1347,Z1347⟩,⟨(R u121 Z2119 121),Z6334,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7771,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z682,(R Z4989 u124 124),Z682,Z682⟩,⟨Z1591,(R Z5618 u112 112),Z1591,Z1591⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6694,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R Z5142 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1814 u100 100),(R Z5812 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2612,Z6976,Z2612,Z2612⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4168 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5325 u124 124),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u119 Z2864 119),Z7559,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z512,(R Z4658 u112 112),Z512,Z512⟩,⟨(R (R Z1415 u12 12) u20 20),Z5476,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2166,Z6414,Z2166,Z2166⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7828,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5027 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5645 u124 124),Z1637,Z1637⟩,⟨(R Z2346 u125 125),Z6785,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1058,Z1058⟩,⟨Z1831,(R (R Z5845 u112 112) u124 124),Z1831,Z1831⟩,⟨Z2666,Z7075,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4288 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5358 u100 100),Z1235,Z1235⟩,⟨(R u71 Z2018 71),(R Z6186 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2917,Z7607,Z2917,Z2917⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1487,(R Z5519 u124 124),Z1487,Z1487⟩,⟨Z2207,Z6514,Z2207,Z2207⟩,Z3324⟩,⟨⟨Z762,(R (R Z5064 u20 20) u84 84),Z762,Z762⟩,⟨(R u65 Z1692 65),(R (R Z5687 u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),Z6846,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5206 u124 124),Z1103,Z1103⟩,⟨Z1905,Z5982,Z1905,Z1905⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z7223 u75 75),(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z387,Z4434,Z387,Z387⟩,⟨Z1288,(R Z5398 u112 112),Z1288,Z1288⟩,⟨Z2056,Z6258,Z2056,Z2056⟩,⟨(R u121 Z2957 121),Z7741,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4955,Z646,Z646⟩,⟨Z1547,(R Z5592 u100 100),Z1547,Z1547⟩,⟨(R Z2241 u75 75),Z6602,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3386⟩,⟨⟨(R u65 Z843 65),(R (R Z5089 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5734 u112 112),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6876,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R (R (R Z5127 u20 20) u84 84) u100 100),Z910,Z910⟩,⟨Z1765,(R Z5781 u124 124),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6912 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4086,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5278 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1956,Z6066,Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z7409,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z473,(R Z4582 u124 124),Z473,Z473⟩,⟨Z1376,(R Z5444 u100 100),Z1376,Z1376⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z7799,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,(R Z4997 u100 100),Z689,Z689⟩,⟨(R u127 Z1597 127),(R Z5625 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6716,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5148 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,(R Z5820 u112 112),Z1819,Z1819⟩,⟨(R Z2635 u55 55),Z6988,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4180 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5337,Z1182,Z1182⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7588,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4664 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5488 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2177,Z6434,Z2177,Z2177⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z720 7),(R Z5038 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,(R Z5653 u100 100),Z1646,Z1646⟩,⟨(R u126 Z2384 126),Z6810,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5180 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1835,(R Z5855 u124 124),Z1835,Z1835⟩,⟨Z2671,Z7103,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5369,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6202 u75 75),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2939 57),Z7628,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z4926,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R Z1498 u125 125),(R Z5544 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2212,Z6534,Z2212,Z2212⟩,Z3353⟩,⟨⟨(R Z780 u12 12),(R (R Z5070 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u112 112),Z6852,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3583⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1108,(R Z5220 u124 124),Z1108,Z1108⟩,⟨Z1920,Z5998,Z1920,Z1920⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7255 u75 75),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4463 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5404,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6278,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7746,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z651,Z4962,Z651,Z651⟩,⟨Z1574,(R Z5601 u112 112),Z1574,Z1574⟩,⟨Z2245,Z6622,Z2245,Z2245⟩,Z3415⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R Z5745 u124 124),Z1736,Z1736⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,(R Z5794 u124 124),Z1788,Z1788⟩,⟨Z2592,Z6927,Z2592,Z2592⟩⟩,⟨⟨Z272,(R Z4116 u124 124),Z272,Z272⟩,⟨(R u7 Z1143 7),(R Z5294 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1961,Z6082,Z1961,Z1961⟩,⟨(R u119 Z2855 119),Z7463,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4614 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1391 u75 75),(R Z5457 u112 112),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2138,Z6374,Z2138,Z2138⟩,⟨(R Z3095 u58 58),Z7809,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z700,Z5013,Z700,Z700⟩,⟨Z1611,(R Z5633 u112 112),Z1611,Z1611⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨Z1032,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1032,Z1032⟩,⟨Z1823,(R Z5833 u124 124),Z1823,Z1823⟩,⟨(R u119 Z2646 119),Z6998,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4208 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,Z5343,Z1210,Z1210⟩,⟨(R u7 Z1990 7),Z6150,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2896 64),Z7592,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4688 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1458,(R (R Z5492 u112 112) u124 124),Z1458,Z1458⟩,⟨Z2186,Z6462,Z2186,Z2186⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z733 71),Z5047,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u128 128),(R Z5663 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2396 u112 112),Z6825,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5185 u20 20) u84 84) u124 124),Z1076,Z1076⟩,⟨Z1839,(R Z5869 u124 124),Z1839,Z1839⟩,⟨Z2680,Z7145,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),(R Z4362 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5380 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z6218 u75 75),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7695,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R Z4935 u124 124),Z621,Z621⟩,⟨(R u126 Z1535 126),(R Z5557 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2223,Z6550,Z2223,Z2223⟩,Z3372⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1706,(R (R Z5703 u100 100) u124 124),Z1706,Z1706⟩,⟨(R u64 Z2462 64),Z6860,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3862,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R u119 Z2758 119),(R Z7266 u75 75),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4486 u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5413 u124 124),Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6302,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7752,Z3018,Z3018⟩⟩,⟨⟨Z657,Z4976,Z657,Z657⟩,⟨Z1580,(R Z5606 u124 124),Z1580,Z1580⟩,⟨Z2253,Z6642,Z2253,Z2253⟩,Z3424⟩,⟨⟨Z859,(R (R Z5102 u20 20) u84 84),Z859,Z859⟩,⟨Z1744,Z5755,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1803,(R Z5799 u112 112),Z1803,Z1803⟩,⟨Z2607,Z6955,Z2607,Z2607⟩⟩,⟨⟨Z293,(R (R Z4140 u20 20) u84 84),Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z5308 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1966,(R Z6102 u75 75),Z1966,Z1966⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7508,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z484,(R Z4650 u112 112),Z484,Z484⟩,⟨Z1395,Z5469,Z1395,Z1395⟩,⟨(R (R Z2159 u46 46) u58 58),Z6390,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7820,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z704,Z5017,Z704,Z704⟩,⟨Z1623,Z5638,Z1623,Z1623⟩,⟨Z2339,(R Z6757 u75 75),Z2339,Z2339⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R Z5167 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1827,(R Z5840 u112 112),Z1827,Z1827⟩,⟨(R u119 Z2657 119),Z7058,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z324 71),Z4263,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5349,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2010 71),(R Z6170 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u119 Z2910 119),Z7598,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4905 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5506 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2194,Z6486,Z2194,Z2194⟩,Z3318⟩,⟨⟨(R u71 Z746 71),(R (R Z5059 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5670 u100 100) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u63 63),Z6840,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5195,Z1088,Z1088⟩,⟨Z1894,Z5966,Z1894,Z1894⟩,⟨(R (R Z2713 u100 100) u124 124),Z7154,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5388 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,Z6238,Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z7728,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,(R Z4950 u124 124),Z632,Z632⟩,⟨(R u126 Z1542 126),(R (R Z5570 u112 112) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2237 u75 75),Z6574,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3380⟩,⟨⟨(R u1 Z814 1),(R (R Z5082 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z5715 u124 124),Z1720,Z1720⟩,⟨Z2472,Z6866,Z2472,Z2472⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5243,Z1121,Z1121⟩,⟨Z1937,(R Z6034 u75 75),Z1937,Z1937⟩,⟨(R u126 Z2803 126),(R Z7288 u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z440,(R (R Z4506 u100 100) u124 124),Z440,Z440⟩,⟨Z1339,(R Z5429 u124 124),Z1339,Z1339⟩,⟨(R u57 Z2102 57),Z6318,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z7761,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4982,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1585,Z5612,Z1585,Z1585⟩,⟨(R Z2264 u12 12),Z6666,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3430⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5113 u20 20) u84 84) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R Z5766 u124 124),Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6894,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33330 ok33330)
