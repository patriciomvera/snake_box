import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7453160222693544607756) (lf 90117)) (node (lf 12148056227) (lf 1117004865827602443) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 7379535399074901999670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1103486371706159116) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3383707) (lf 7453178241490100633620) (lf 1400971)) (node (lf 26941055082509) (lf 136348502524016) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 963872582355566650) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833871) (lf 1130500273828397082) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 96767089967126) (lf 46732801187861)) (node (lf 169328347856916) (lf 9150395794262824747036) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647172) (lf 1117002667207360584) (lf 186922681647172) (lf 186922681647172)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1053942377691824182) (lf 127554355527716) (lf 86322065875085)) (node (lf 35738356244535) (lf 918828890439909420) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1117015860944175200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 81372987424776) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7010501415318493364236) (lf 1597575)) (node (lf 1324114369164140550) (lf 1008923970718318603) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15638077641) (lf 8043681236124437119030) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1130493676355878932) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 98965106622488) (lf 7674584206371291693076) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 810742494416699416) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1116994970223247418) (lf 14966989007) (lf 14966989007)) (node (lf 7584161873) (lf 1130496975696117792) (lf 7584161873) (lf 7584161873))) (node (node (lf 47830836387863) (lf 954857688331354156) (lf 6493974574551758274586) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 9150503880653881835548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1540295949585891350) (lf 9150566961834990714964) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1126034063100707004) (lf 1103496269726875696) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228128799) (lf 1053944574500093963) (lf 7453277332776530870314) (lf 4228128799)) (node (lf 105565935550638) (lf 94566456623148) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338129) (lf 1117021358502314090) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 87970057289736) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 104463000387596) (lf 2483200005)) (node (lf 15637733513) (lf 119855828156506) (lf 15637733513) (lf 15637733513)) (node (lf 120410416455883) (lf 8634103147273783115830) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241481) (lf 1130525562193559572) (lf 15638241481) (lf 15638241481))) (node (node (lf 927837190414745734) (lf 119855827861528) (lf 7674728321559367811092) (lf 927837190414745734)) (node (lf 16040452263) (lf 105561572507672) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755400) (lf 981890280339488832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 1261025489527668744) (lf 819754097556504628) (lf 114359544709146) (lf 1261025489527668744)) (node (lf 16711688373) (lf 1116978477548830748) (lf 16711688373) (lf 16711688373)) (node (lf 16711950537) (lf 116556689178708) (lf 16711950537) (lf 16711950537)) (node (lf 14167666968140198969408) (lf 16443277380) (lf 14167666968140198969408) (lf 14167666968140198969408))) (node (node (lf 10625756967207516225564) (lf 105562445316160) (lf 122057602613296) (lf 10625756967207516225564)) (node (lf 1597507) (lf 9150485879449511854132) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130494775062216712) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 96766150443016) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3408241) (lf 5903633724897170210836) (lf 1237127)) (node (lf 10994736881380117200906) (lf 1117018061242564708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 7896071256936496496698) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234498218) (lf 1130507970141470742) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 9060728856) (lf 8191075027137100775446) (lf 10134659219)) (node (lf 864788446912544912) (lf 1117018059967332376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1130500274633703462) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983818403978) (lf 98965107228724) (lf 127554087092256) (lf 981886983818403978)) (node (lf 9224227824150620029082) (lf 8633913990591875072044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 1130525566220091472) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1035937874786959432) (lf 114362765934666) (lf 11476967587)) (node (lf 55531042054213) (lf 1008905280094470196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 1103509461182251016) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 8781695088973470040072) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 6051225687487578062860) (lf 286739)) (node (lf 12148121765) (lf 1008922873824018516) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 8486340043499488362550) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 1130514566540247052) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 42334217805837) (lf 112159246352395) (lf 6493974571253223391252) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8456634379) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707800064226900869260) (lf 8634058113476532584506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877774) (lf 16845586458) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525670547) (lf 1116978478823964700) (lf 7674728322658879438870) (lf 117108525670547)) (node (lf 12148170901) (lf 7527091322972686172188) (lf 12148170901) (lf 12148170901)) (node (lf 186922681532436) (lf 9150566957436944203852) (lf 186922681532436) (lf 186922681532436)) (node (lf 2056427) (lf 1103496269324222506) (lf 2056427) (lf 2056427))) (node (node (lf 88521223348365) (lf 1116992772475125814) (lf 93469628776486) (lf 88521223348365)) (node (lf 34638576148511) (lf 9150566939844758159404) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938719) (lf 9150621013826612281444) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490073) (lf 6051207670890045292552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3408215) (lf 8781388846397831544844) (lf 1335443)) (node (lf 15503581351) (lf 117656804786262) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249731208) (lf 9150503894947532996662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 1130496974890811412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647175) (lf 102263909990424) (lf 8781397857995132813332) (lf 647175)) (node (lf 8707655931444491223180) (lf 1116987273641295896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 900825486107148352) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488242360368) (lf 1103489671583268896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517438318590189256710) (lf 981879286095626284) (lf 90170288537626) (lf 84023517438318590189256710)) (node (lf 12819292311) (lf 954848891365916700) (lf 12819292311) (lf 12819292311)) (node (lf 16577716439) (lf 8486529211176512684116) (lf 16577716439) (lf 16577716439)) (node (lf 69826438225983) (lf 1130531061630828592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596059) (lf 1116994971498381370) (lf 7674728333653995716650) (lf 6375596059)) (node (lf 4362592305) (lf 8633895980591412068404) (lf 4362592305) (lf 4362592305)) (node (lf 15101321437) (lf 1103458883646619656) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 6272631650169745866760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 7674728317161321299980) (lf 13221568645)) (node (lf 1908901) (lf 123154362925152) (lf 1908901) (lf 1908901)) (node (lf 120410416439491) (lf 8634112154473037873206) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 1130534358286712852) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 123151744958475) (lf 127553281785876) (lf 14026940557)) (node (lf 62126769446957) (lf 112157702848536) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 1026926275673751616) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 1103486373316771876) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 900818886352863243) (lf 91270202834976) (lf 50031738740763)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 136354475983048) (lf 9150566962934502342742) (lf 136354475983048) (lf 136354475983048)) (node (lf 3219847) (lf 16443375696) (lf 3219847) (lf 3219847))) (node (node (lf 123705863938193) (lf 105561572507659) (lf 107764890763326) (lf 123705863938193)) (node (lf 14161584323) (lf 918833288486420532) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 1103486371437723656) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 107761266884616) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205143286557491204) (lf 3473779) (lf 7010438369321756573716) (lf 9740205143286557491204)) (node (lf 102816082649251) (lf 126453166243942) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 8633941019886220738618) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726117) (lf 1103492969447112726) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403111059) (lf 810733698323546123) (lf 6493992586751244533782) (lf 10403111059)) (node (lf 3959873587) (lf 1117021358502264856) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 981894678385999944) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 16443031590) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 864791193073483830) (lf 7010528450110397169700) (lf 18143888236565)) (node (lf 12953559227) (lf 7379562415175108132908) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 1035947768579670106) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 1103509466953613406) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1117002666804314123) (lf 122059750096976) (lf 12013854883)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132963) (lf 1103464381473275916) (lf 130307766132963) (lf 130307766132963)) (node (lf 3506487) (lf 6272559594774731063308) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7010456379322219577356) (lf 1106053)) (node (lf 15369281669) (lf 116557561593940) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 7379562420672666271798) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365787996386) (lf 1130531059214909452) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 9887797121271134789642) (lf 136348770959367) (lf 7674566191972782178324) (lf 9887797121271134789642)) (node (lf 103915460059301) (lf 136348771008632) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1008908579568877626) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 810733704834072708) (lf 810742500255236140) (lf 114359276273686) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 7527109337371195686940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 1053954470507790412) (lf 14832803989) (lf 14832803989)) (node (lf 2056413) (lf 1130531061228175402) (lf 2056413) (lf 2056413))) (node (node (lf 6936696433977169445004) (lf 864793392365174842) (lf 107763280150566) (lf 6936696433977169445004)) (node (lf 11732696719620923899934) (lf 8634112148975479734316) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 123710025195735) (lf 125352782200932) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 7453160220494521352200) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3391835) (lf 6494019602851450667020) (lf 1089541)) (node (lf 11879637157) (lf 1117010364661170262) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 8412679167994082541622) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642313) (lf 1130507970007253012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187975) (lf 109960491499544) (lf 7453250299084138692628) (lf 1187975)) (node (lf 11879702699) (lf 1116991671687872536) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 954868681635692608) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 1130514567882424352) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 1026915282369413164) (lf 8560036932408750424090) (lf 117657878806662)) (node (lf 105015642742935) (lf 1026906484464451612) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 8634112170965712289876) (lf 15101255893) (lf 15101255893)) (node (lf 1040481) (lf 16845881406) (lf 1040481) (lf 1040481))) (node (node (lf 1318945) (lf 954868683179196480) (lf 130853293113386) (lf 1318945)) (node (lf 12953575601) (lf 837768494254080052) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1103464381204840456) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 91268592222216) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 130851279847436) (lf 11074183301)) (node (lf 1908873) (lf 1117015860944044043) (lf 1908873) (lf 1908873)) (node (lf 8634004080183119200394) (lf 9150639002936354357302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245323) (lf 1103472078725873686) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 126452897726488) (lf 6272586621870053474326) (lf 11879587985)) (node (lf 1369155863667154988) (lf 116555749425176) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 941365585509941392) (lf 1035933475868033088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 1130514568150859812) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 954862086377865268) (lf 96767761055776) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 8043600165833586163756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 1026938370301657174) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 16443572328) (lf 3350935) (lf 3350935))) (node (node (lf 123156108116112) (lf 954873077803057163) (lf 127556100358206) (lf 123156108116112)) (node (lf 1017928978064244931) (lf 954862085505450036) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 16442785800) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 8781532959386884407304) (lf 3260721) (lf 3260721)))) (node (node (node (lf 900799099506311300) (lf 3408249) (lf 7674521155976508391444) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 128650377510923) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 9150485882748046737466) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 864776894657298439) (lf 91269531746326) (lf 14161240211)) (node (lf 12550856883) (lf 136347898544152) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 10477894764999764770828) (lf 954863182198259723) (lf 7010555471708161441828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 864785693971841068) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1053962168028708954) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 1130534363923857512) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 1008918475777507404) (lf 130856782774366) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1035926878798266420) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 1103472078054785036) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 81373255860236) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 7010483400919983849484) (lf 1597573)) (node (lf 8412526040113556504708) (lf 116557293273172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 8486367065097252634678) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365787996326) (lf 1130488178797658132) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 95118293049477) (lf 85771235328024) (lf 6272631656766815633428) (lf 95118293049477)) (node (lf 130303739125901) (lf 1026906483658555416) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1035930177333149754) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 1103472079396962336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 864785695783780396) (lf 7674755344256643710998) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 8043645193033766928412) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 112158642667596) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 1130511270421233712) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 981886982408585274) (lf 127554489745446) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 1053936878321745964) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269373646) (lf 1053968765098475622) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473693) (lf 84671522357256) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 8191120057635816423436) (lf 4630585349)) (node (lf 11879637129) (lf 1008926172627337306) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 981884781841825846) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 1130514567077117972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 116553869885451) (lf 7674638249566820237332) (lf 1695883)) (node (lf 11745452199) (lf 1116994970222805016) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 963875881829974080) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1130531060557086752) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 1116987273641295883) (lf 7453250302382673575962) (lf 13745439023113)) (node (lf 1581239) (lf 1035913684658733084) (lf 1581239) (lf 1581239)) (node (lf 16711868617) (lf 1053958868554301524) (lf 16711868617) (lf 16711868617)) (node (lf 991297) (lf 1130525565012131902) (lf 991297) (lf 991297))) (node (node (lf 53330676293661) (lf 1053947873035026443) (lf 104465416306736) (lf 53330676293661)) (node (lf 12953559201) (lf 864790092018352180) (lf 12953559201) (lf 12953559201)) (node (lf 1013431976714698912) (lf 1130491476527284232) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 93467615510536) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457387) (lf 8191291194421656813580) (lf 73735)) (node (lf 58827831861283) (lf 125351842578443) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 1116992771602710582) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 1103475377260806166) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 7516389387) (lf 7231844335302459260950) (lf 1204243)) (node (lf 12953460909) (lf 1117012562409111576) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1116998268758130752) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1130531060825522212) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 1008905281637974068) (lf 8781532972581023940640) (lf 120409073885339)) (node (lf 105015911276715) (lf 819749698637578284) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1117010363386036310) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 1130517869235929162) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 1008916276754251848) (lf 114362363281476) (lf 2885984291)) (node (lf 55530236715075) (lf 963869284760207412) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 1103496267042521096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 127552476479496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3187075) (lf 6051225691885624573972) (lf 352267)) (node (lf 1417261) (lf 128651921178730) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 918836586081779770) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 1130491477735243802) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801122323) (lf 954848892238331932) (lf 93468555034646) (lf 46732801122323)) (node (lf 12550824083) (lf 774704905331245084) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1035937873914544200) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1103512761730449446) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305586188) (lf 1008906378532012043) (lf 107763145932836) (lf 1279039888305586188)) (node (lf 12685058205) (lf 8043699245025388494892) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 76974940848136) (lf 3178773) (lf 3178773))) (node (node (lf 10773132750418740527108) (lf 1053954470104891403) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1116991671688364084) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 1103475376589717516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 6272568601973985820684) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 7674521151578461880332) (lf 155653)) (node (lf 15369281699) (lf 1117004867103031372) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 7527109351664846848054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 3277185) (lf 8191048004439824875540) (lf 1663115)) (node (lf 1351106279510458404) (lf 136347495825419) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 9150548933142830039098) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1130507970409906202) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83417800140907063963435012) (lf 85769423388683) (lf 104463671476246) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 810733703289798684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 9150539935839179931724) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 16443064362) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914386186389) (lf 100063074762763) (lf 130852890460196) (lf 103914386186389)) (node (lf 69823350956091) (lf 9150539918246993887276) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 123153758945376) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 7674512142180183867400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3490133) (lf 90169349013516) (lf 1204363)) (node (lf 10847144912192639614982) (lf 1026938369496236043) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399305) (lf 9150485880549023481910) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 1103473178103300116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 98965375057944) (lf 6272640663966070390804) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918828887084204056) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 102263038017594) (lf 16040730831) (lf 16040730831)) (node (lf 7584161841) (lf 1103478676466827296) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447000599) (lf 963864887317676076) (lf 87971265249306) (lf 47832447000599)) (node (lf 12819292339) (lf 8412670146501176623132) (lf 12819292339) (lf 12819292339)) (node (lf 1540295950055694358) (lf 981901275455766612) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8523735135) (lf 1130517867491098672) (lf 8523735135) (lf 8523735135))) (node (node (lf 6375612447) (lf 1053944576715079738) (lf 104465013653546) (lf 6375612447)) (node (lf 105015844192430) (lf 1116987274044571692) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 128651317084266) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7674566185375712411656) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 7453340366678639755276) (lf 9463472261)) (node (lf 1450149) (lf 1026943867054456843) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 1026920778115612726) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 1103509461987557396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940489) (lf 119852807421963) (lf 111060607123476) (lf 9731940489)) (node (lf 16040583343) (lf 109958679560216) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1008911877164236864) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 837768496066019380) (lf 130852219371546) (lf 1269787)) (node (lf 2039989) (lf 85770363600924) (lf 2039989) (lf 2039989)) (node (lf 123159665344712) (lf 1117009264277127252) (lf 123159665344712) (lf 123159665344712)) (node (lf 3162371) (lf 16845930564) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516225560) (lf 1116998269764829248) (lf 127555160834096) (lf 10625756967207516225560)) (node (lf 5033730115) (lf 900818889976905780) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 1130496974085505032) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 104462731952136) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3482023) (lf 6051207677487115059220) (lf 1368199)) (node (lf 102816082665643) (lf 125352782102539) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 8043645209526441345082) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224444023324234301610) (lf 1103489670912180246) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 9329164312) (lf 8560009908611962896406) (lf 10403094675)) (node (lf 1466419) (lf 125352782102552) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 963880278936961096) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 1103486373450989606) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 98964502642699) (lf 130852622024736) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 837764096207568940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 1008926171754922074) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 1103509466014089296) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 109958679560203) (lf 122059347443786) (lf 12013838499)) (node (lf 55531042086981) (lf 1008905281033994292) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 1130531058946473992) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 6125012663782550487052) (lf 548883)) (node (lf 15369347237) (lf 1008922871206674443) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8633913996089433210934) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 1103496267310956556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652997285959254020) (lf 117656804573195) (lf 7010483405318030360596) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 9329164400) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 981886980865081402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1130514567479771162) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 85770967695388) (lf 8560172038198548529174) (lf 99516339626117)) (node (lf 99517816152213) (lf 819740901605031964) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916741) (lf 9150611993433217990732) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 1130517867088445482) (lf 2056411) (lf 2056411))) (node (node (lf 103914654638229) (lf 100064618856502) (lf 7453250308979743342630) (lf 103914654638229)) (node (lf 69823216705591) (lf 9150593961442522431532) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1035953267077333092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 6493929528659879837704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3424599) (lf 6494001588452941152268) (lf 1597587)) (node (lf 15503646887) (lf 117655261069323) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 918834387998048310) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1103478675661520916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647199) (lf 105562176487448) (lf 6494019607249497178132) (lf 647199)) (node (lf 8707709976289488486540) (lf 94566456066072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 900825487046672448) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1130511269347491872) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 1008900883591462956) (lf 7453223280784909303834) (lf 84023517546408279781031942)) (node (lf 16577454263) (lf 9150548916650155622428) (lf 16577454263) (lf 16577454263)) (node (lf 14967038103) (lf 1026937270790029396) (lf 14967038103) (lf 14967038103)) (node (lf 14093884494345342271550) (lf 1103512762401538096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4228112407) (lf 102263910547514) (lf 111062083518506) (lf 4228112407)) (node (lf 4362592289) (lf 819754095744565300) (lf 4362592289) (lf 4362592289)) (node (lf 15101321425) (lf 1130480481410842632) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 6493992579054663139336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 111060070252556) (lf 10000375941)) (node (lf 15637717129) (lf 123152819290123) (lf 15637717129) (lf 15637717129)) (node (lf 129207314800843) (lf 1035927977370370102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 1103466581167652886) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 125353386082328) (lf 130851816718356) (lf 10805715081)) (node (lf 167130062790700) (lf 1117004865827602456) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085524113) (lf 9150611986836148224064) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 1130507971080994852) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 900818890849321012) (lf 8781397864592202580000) (lf 50031738707987)) (node (lf 34638576050203) (lf 810742498443296812) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354475966664) (lf 981902374967394390) (lf 136354475966664) (lf 136354475966664)) (node (lf 3252619) (lf 16846028880) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454621) (lf 105562445430848) (lf 8560172060188781084734) (lf 123708011454621)) (node (lf 15235326147) (lf 8412670159695316156468) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 7453367386077380771848) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989884648439812) (lf 3506547) (lf 7231799298206673846292) (lf 1188989884648439812)) (node (lf 129204361715875) (lf 1117019160754192486) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920055308) (lf 864793390553235514) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726093) (lf 1130514567211335702) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 810733704162213916) (lf 90170020102166) (lf 12013723795)) (node (lf 3959840787) (lf 128651317035032) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 16845684774) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 864791193341919286) (lf 93469494558756) (lf 18143888236557)) (node (lf 12685107381) (lf 7527136367765052981292) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1035947769519194202) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 1130531064717836382) (lf 3293453) (lf 3293453))) (node (node (lf 15235080355) (lf 1117002668079775816) (lf 127557308317776) (lf 15235080355)) (node (lf 125907840311491) (lf 1026919679543509044) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 1130485979237498892) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 6493920523659648335884) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 84671790792716) (lf 1138821)) (node (lf 125906229502117) (lf 1117009264881107028) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857751474244) (lf 7527136373262611120182) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9076870068535266394278) (lf 1130534357749841932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136196747268) (lf 136348502523915) (lf 8191075026037589147668) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 774704900767711256) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8634103149472806371386) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 1103509462390210586) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 819749699509993516) (lf 122055857782806) (lf 954848892909928580)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 9150639015030982262860) (lf 14295802005) (lf 14295802005)) (node (lf 2056381) (lf 1103512761998884906) (lf 2056381) (lf 2056381))) (node (node (lf 8117288054694580748428) (lf 900822189384204346) (lf 111061815083046) (lf 8117288054694580748428)) (node (lf 11732696719070832541726) (lf 1035922479812231212) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123710025195727) (lf 1117018060370149476) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 7674521149379438624776) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7010528436916257636364) (lf 872488965)) (node (lf 1368229) (lf 117656804900950) (lf 1368229) (lf 1368229)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 1103489670777962516) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433745) (lf 112159246352408) (lf 7674611227969055965204) (lf 1433745)) (node (lf 11879702695) (lf 98964502642712) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 9150539929242110165056) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 1103496268653133856) (lf 811059) (lf 811059))) (node (node (lf 963870385950048390) (lf 1053936877918584843) (lf 6494019610548032061466) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1026906485403975708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868629) (lf 1035944470044786772) (lf 16711868629) (lf 16711868629)) (node (lf 1040449) (lf 1130514569895690302) (lf 1040449) (lf 1040449))) (node (node (lf 35736342749213) (lf 963875882433953856) (lf 8560199070791429079082) (lf 35736342749213)) (node (lf 12953575585) (lf 9150422829054728552500) (lf 12953575585) (lf 12953575585)) (node (lf 15101304993) (lf 1130485978969063432) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 8560036922513145774088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8191264172823892541452) (lf 13221666949)) (node (lf 1044931881714614408) (lf 1117015862219309152) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8634058124478226456714) (lf 1053942376819408950) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 1130493676490096662) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027071633) (lf 126453166161944) (lf 84672461881366) (lf 14027071633)) (node (lf 11879702701) (lf 1117009263874179096) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 1053947873438023744) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 1103496268921569316) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 963869285364187188) (lf 104464342564896) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8633895976193365557292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 9150611998930776129622) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3416479) (lf 16846225512) (lf 3416479) (lf 3416479))) (node (node (lf 123158188531856) (lf 954873081494143048) (lf 130854635290686) (lf 123158188531856)) (node (lf 1613893) (lf 8043744285419708792884) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 16845438984) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 111059801817096) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3449251) (lf 8191029990041315360788) (lf 1138699)) (node (lf 8633913991695816810634) (lf 128652189499498) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082829) (lf 900822188511789114) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1103509462121775126) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 900805692213133323) (lf 8560036930209727168534) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 6641602571436743295004) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1026930674659786824) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1130525563401519142) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 963870381587218443) (lf 96768029491236) (lf 1279039888305635348)) (node (lf 12953559213) (lf 900814491930394668) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1117012562409291866) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 6051162634893771505672) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 1008918473160097803) (lf 130857453863016) (lf 1351717)) (node (lf 117111478853765) (lf 1053941276368257076) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474179749) (lf 1130493675819008012) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 7674512144379207122956) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 87970325725196) (lf 1138823)) (node (lf 1368103) (lf 116556688949259) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 8633941017687197483062) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365720846502) (lf 1103469879568367636) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479093893) (lf 94567060045848) (lf 6493992585651732906004) (lf 112710479093893)) (node (lf 97318390243469) (lf 85769423388696) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1053944574903140410) (lf 7449731147) (lf 7449731147)) (node (lf 7584211025) (lf 1130493677161185312) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087519248516) (lf 900814488306286603) (lf 8781695096670051434518) (lf 954862087519248516)) (node (lf 65424633159703) (lf 8633941003393546321948) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 1117004866230616140) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 16443113520) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615890572) (lf 981886982677020730) (lf 130853024677926) (lf 8117414157133615890572)) (node (lf 864796144299327662) (lf 9150638997438796218412) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123160269340878) (lf 1117019159479058534) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490077) (lf 6051252706886319079432) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3293535) (lf 7010555458514021908492) (lf 1409392645)) (node (lf 15637815463) (lf 119854284357643) (lf 15637815463) (lf 15637815463)) (node (lf 58829979607107) (lf 9150566945342316298294) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 1103496267847827476) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 116557561364504) (lf 104463537258516) (lf 1433735)) (node (lf 12819226795) (lf 102263037575192) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292552) (lf 8265123235300205346880) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768329) (lf 1116987274916986924) (lf 96767358402586) (lf 18143619768329)) (node (lf 16711688375) (lf 1053928082228723740) (lf 16711688375) (lf 16711688375)) (node (lf 15101239497) (lf 9150639019429028773972) (lf 15101239497) (lf 15101239497)) (node (lf 925793) (lf 1103509464806129726) (lf 925793) (lf 925793))) (node (node (lf 53330676293657) (lf 1053947875249963072) (lf 107763951239216) (lf 53330676293657)) (node (lf 106115557105825) (lf 864790092957876276) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7453250292487068925960) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3506539) (lf 8560226075896518934540) (lf 188423)) (node (lf 10994520700901422022666) (lf 125353654616164) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921925) (lf 7379562422871689527354) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 1130496975025029142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 9329049624) (lf 87970996813846) (lf 1543675923)) (node (lf 11879686289) (lf 119855223881752) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 105561572900928) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 1103512761596231716) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868947) (lf 98963563118603) (lf 111061412429856) (lf 120409073868947)) (node (lf 105015911276699) (lf 7084387488397454164012) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 117656200806486) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 1130525565817438282) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1008916274136809483) (lf 122058944790596) (lf 2886000675)) (node (lf 46734412128323) (lf 981883682330198068) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 1130517864806744072) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 130851011411976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3219847) (lf 6272586620770541846548) (lf 614411)) (node (lf 26941055131685) (lf 128651317035019) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 9150503897146556252218) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574827) (lf 1130493676758532122) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004497941) (lf 963856087935844363) (lf 7453250300183650320406) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 9150359765465805717532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 9150639012831959007304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 1130534359494672422) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 1008906381418037302) (lf 7674728330355460833316) (lf 88521223397525)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7453115184498247565320) (lf 3195157) (lf 3195157))) (node (node (lf 10773348923200854310916) (lf 1053954472319729740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 98964503134260) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 1130496974353940492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 8191029985643268849676) (lf 286725)) (node (lf 125905692565667) (lf 112158642372619) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 7822257256844736544822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012188368994) (lf 16442818572) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1155085) (lf 9059893259) (lf 8781343814799604269076) (lf 1155085)) (node (lf 1351106279510458380) (lf 136348770959472) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132676) (lf 8265123232001670463546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411994831) (lf 1130511268944838682) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142599) (lf 107762206408726) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 6863008536317934354460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 9150548943038434689100) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 16845717546) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 100064887177270) (lf 8191264186018032074788) (lf 103914386186381)) (node (lf 35738356211743) (lf 9150548925446248644652) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 1117015861346893920) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 8191020976244990836744) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3539285) (lf 7453223273088327909388) (lf 1335435)) (node (lf 15503515811) (lf 1026938372113596502) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 900819989488533558) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 1130494775867523092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980976582794) (lf 100064618266648) (lf 6494001592850987663380) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 954857684640038936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1116994970625966138) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 1130500274231050272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832446984211) (lf 963864884028997643) (lf 6272631660065350516762) (lf 47832446984211)) (node (lf 12282388631) (lf 954848890426392604) (lf 12282388631) (lf 12282388631)) (node (lf 14967038163) (lf 1008922872280514644) (lf 14967038163) (lf 14967038163)) (node (lf 8523735103) (lf 1130525564072607792) (lf 8523735103) (lf 8523735103))) (node (node (lf 2080595991) (lf 102262098051083) (lf 7453340383171314171946) (lf 2080595991)) (node (lf 1581121) (lf 8043600170231632674868) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1117021358905032810) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 8191075019440519381000) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 8560145011103226118156) (lf 10000343173)) (node (lf 11879620745) (lf 1053965465221333003) (lf 11879620745) (lf 11879620745)) (node (lf 129206375243971) (lf 9150611981338590085174) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1130531059751780372) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 119856096296984) (lf 114359142055956) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 109959619084312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1008911878103760960) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 50029725442067) (lf 864790093830291508) (lf 6272631663363885400096) (lf 50029725442067)) (node (lf 2040001) (lf 1116978477951549468) (lf 2040001) (lf 2040001)) (node (lf 136354475983060) (lf 8412697199984778100822) (lf 136354475983060) (lf 136354475983060)) (node (lf 3187075) (lf 16443326538) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207516209176) (lf 1116998270033264704) (lf 130853695766576) (lf 10625756967207516209176)) (node (lf 11880144581317376901187) (lf 918833287546896436) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 7181459523) (lf 1103478674856214536) (lf 7181459523) (lf 7181459523)) (node (lf 3457325) (lf 7674701293364533772296) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3359091) (lf 6272568606372032331796) (lf 1122313)) (node (lf 102815948431523) (lf 1053968765970890854) (lf 102815948431523) (lf 102815948431523)) (node (lf 12248998395249496195084) (lf 8265006138411358617658) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224435015574619766954) (lf 16442900502) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 8781370837496880168982) (lf 12013707411)) (node (lf 3691421747) (lf 126451354222616) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 963880279876485192) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 1130507971215212582) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983751221386) (lf 98965375664180) (lf 8781695102167609573408) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 9150422824656682041388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 1026940570264436826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 1130531063778312272) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 109960491827272) (lf 127556905664586) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 8486529193584326639668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 1130534357481406472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408183) (lf 5682263784414951669772) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3440973) (lf 6272586616372495335436) (lf 548899)) (node (lf 12148056197) (lf 1053958868151468043) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 837769593765707830) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 1130525561656688652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887797112474035109892) (lf 123154362793995) (lf 7231844334202947633172) (lf 9887797112474035109892)) (node (lf 97318390292621) (lf 136348502573176) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 981886981804605498) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1076488969238724782) (lf 1103496268250480666) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670533) (lf 85770362912779) (lf 8781532967083465801750) (lf 117108525670533)) (node (lf 12685058197) (lf 819740902544556060) (lf 12685058197) (lf 12685058197)) (node (lf 14295916693) (lf 1035940071998275660) (lf 14295916693) (lf 14295916693)) (node (lf 2056379) (lf 1130525563669954602) (lf 2056379) (lf 2056379))) (node (node (lf 103914654638221) (lf 100064887291958) (lf 96768163708966) (lf 103914654638221)) (node (lf 11732417495893935570974) (lf 8634103141776224976940) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 105784551419033653416149022) (lf 1053967665586847844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 7231799291609604079624) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3490135) (lf 91268860657676) (lf 1597603)) (node (lf 127005875298467) (lf 117657073221718) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 9150539923744552026166) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227529) (lf 1130500273425743892) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1216014782356865030) (lf 105562444922904) (lf 7010528441314304147476) (lf 1216014782356865030)) (node (lf 8707709974640019669132) (lf 1026919677798285336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 8265060184905422045248) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 16442982432) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 1008900880973791243) (lf 6272640667264605274138) (lf 118209782145171)) (node (lf 12282290327) (lf 9150566931048665137180) (lf 12282290327) (lf 12282290327)) (node (lf 16577650839) (lf 9150611997831264501844) (lf 16577650839) (lf 16577650839)) (node (lf 1040505) (lf 1130534360165761072) (lf 1040505) (lf 1040505))) (node (node (lf 6375596055) (lf 900825487650652224) (lf 114360618450986) (lf 6375596055)) (node (lf 4362477601) (lf 9150404814656219037748) (lf 4362477601) (lf 4362477601)) (node (lf 15101321377) (lf 1103463281693196296) (lf 15101321377) (lf 15101321377)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 114358605185036) (lf 11074117765)) (node (lf 1450121) (lf 123154631360608) (lf 1450121) (lf 1450121)) (node (lf 129207314768067) (lf 1035927978309894198) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 1130488178931875862) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456905) (lf 125351036649483) (lf 8191264177221939052564) (lf 11879456905)) (node (lf 167133284016172) (lf 112158642372632) (lf 167133284016172) (lf 167133284016172)) (node (lf 1008921229322191048) (lf 8634112159970596012096) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 16443015204) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 918833285130780683) (lf 93469226123296) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 9150395803058917769260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 8412724221582542372950) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 16443490398) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454609) (lf 918844280247222283) (lf 111063425695806) (lf 123708011454609)) (node (lf 14161633475) (lf 954862084565925940) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7674728314962298044424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989885655097350) (lf 3252619) (lf 82473304375316) (lf 1188989885655097350)) (node (lf 129205167022243) (lf 126452293746699) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 864793391492759610) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 1103496267982045206) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 819740897712504843) (lf 7674584207470803320854) (lf 14161207443)) (node (lf 12282405043) (lf 136347495825432) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 900819990092513334) (lf 7453250307880231714852) (lf 15944730714125)) (node (lf 12685107373) (lf 8043645201829859950636) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1053962167089184858) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 1130534363252768862) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 954875276826345483) (lf 130855843250256) (lf 12013887651)) (node (lf 125908377182403) (lf 1035926877858742324) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 1130488178260787212) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 7010429357724455305228) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7453178237092054122508) (lf 1204357)) (node (lf 125905692565637) (lf 1117009263874179083) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077006856) (lf 7822284278442500816950) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1071984270166999206) (lf 1103464382010146836) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 95118293082253) (lf 85770966892568) (lf 8560009907512451268628) (lf 95118293082253)) (node (lf 130303739125925) (lf 819740897712504856) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 8634112156672061128762) (lf 6376005711) (lf 6376005711)) (node (lf 7584211049) (lf 1130531060154433562) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087519248530) (lf 837764092583575559) (lf 127553416003606) (lf 954862087519248530)) (node (lf 34638307680295) (lf 837755300114546716) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1053954471447314508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 1130534359763107882) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939732) (lf 954865384912748602) (lf 114360350015526) (lf 8117414157133615939732)) (node (lf 106115691405495) (lf 9150620983040286703660) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025162959) (lf 1053968764158951526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 8191029983444245594120) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 93467883945996) (lf 1409359877)) (node (lf 11208532105) (lf 117657073336406) (lf 11208532105) (lf 11208532105)) (node (lf 50033081278531) (lf 963870384271835190) (lf 50033081278531) (lf 50033081278531)) (node (lf 13282196226605860044872) (lf 16442884116) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695889) (lf 112155286503435) (lf 7010555462912068419604) (lf 1695889)) (node (lf 12819243183) (lf 981884780365135896) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 954868682575216704) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 1130525562998865952) (lf 679987) (lf 679987))) (node (node (lf 117659959222406) (lf 1053936880133685292) (lf 7010528444612839030810) (lf 117659959222406)) (node (lf 12953510069) (lf 8634112140179386712092) (lf 12953510069) (lf 12953510069)) (node (lf 15101255881) (lf 9150621005030519259220) (lf 15101255881) (lf 15101255881)) (node (lf 991345) (lf 1103496270666399806) (lf 991345) (lf 991345))) (node (node (lf 35736342732825) (lf 963875882702389312) (lf 8560226092389193351210) (lf 35736342732825)) (node (lf 106115691323553) (lf 7379562419573154644020) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 1130488177992351752) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 6494019600652427411464) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 8560199054298754662412) (lf 13221798021)) (node (lf 1400875) (lf 123153758814219) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1116992771199991862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 1103473178237517846) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 128652189450264) (lf 6051252714582900473878) (lf 14027202705)) (node (lf 106114751783085) (lf 116556688949272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 9150639008433912496192) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 1130525563267301412) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 963869282075574283) (lf 107762877497376) (lf 102814874558611)) (node (lf 105016045559963) (lf 819749697698054188) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224209946) (lf 1026938371241181270) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 16443621486) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 963880280480464968) (lf 8560226103384309628990) (lf 1335331)) (node (lf 42336097181763) (lf 963869283820683316) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442819) (lf 1103492968507588616) (lf 15772442819) (lf 15772442819)) (node (lf 3326257) (lf 114358336749576) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106507) (lf 3473785) (lf 8559964871516177481748) (lf 106507)) (node (lf 8633913990596238000266) (lf 1117021358502264843) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 8043699252721969889338) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1130531059885998102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 918820090991050763) (lf 8781397859094644441110) (lf 1220629)) (node (lf 12282388627) (lf 6862963500321660567580) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1035937872975020104) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 1103509463195516966) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 981884783653765174) (lf 104464611000356) (lf 1279039888305635340)) (node (lf 12953559197) (lf 7822338316140471222316) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 119855224062042) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 1008918476045942860) (lf 8560289160376162697290) (lf 29140078338083)) (node (lf 125908377247941) (lf 9150639001836842729524) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 1103473177566429196) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244351) (lf 5682272791614206427148) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 6125057699778824273932) (lf 1204359)) (node (lf 1324087979878400006) (lf 981902372551442443) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13490495625) (lf 864791191529979958) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1130491477332590612) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 94560952975371) (lf 90169885884436) (lf 112711552966797)) (node (lf 103915728511117) (lf 1116978477548142616) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 9150639005135377612858) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 1103473178908606496) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 918828887084204043) (lf 6051252716781923729434) (lf 1237015)) (node (lf 11437512784544503578662) (lf 864776898818342940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1540295950055694418) (lf 9150548947436481200212) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 1941693) (lf 16845766704) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 1008908580441292858) (lf 7010555475006696325162) (lf 2214846491)) (node (lf 105565935583414) (lf 1053936879261270060) (lf 105565935583414) (lf 105565935583414)) (node (lf 122610177982670) (lf 126452293828710) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522845) (lf 6493974564656153624584) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 96766418878476) (lf 2483134469)) (node (lf 1368201) (lf 1117012563684425818) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 981884782781349942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257865) (lf 1130517865612050452) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695879) (lf 117656804573208) (lf 8560145015501272629268) (lf 1695879)) (node (lf 16040452267) (lf 105560632983576) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771788) (lf 981890279399964736) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 94566456066059) (lf 107762474844186) (lf 18143619751945)) (node (lf 2039991) (lf 9150638988642703196188) (lf 2039991) (lf 2039991)) (node (lf 16711950549) (lf 1053958869493825620) (lf 16711950549) (lf 16711950549)) (node (lf 925761) (lf 1130531062570352702) (lf 925761) (lf 925761))) (node (node (lf 10625612834976808796184) (lf 105562176880704) (lf 111062486171696) (lf 10625612834976808796184)) (node (lf 12953460897) (lf 8043681235024925491252) (lf 12953460897) (lf 12953460897)) (node (lf 6913040483) (lf 1130493675550572552) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 8560054936911655288840) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3539307) (lf 8781695091172493295628) (lf 319495)) (node (lf 10994736873683535806474) (lf 1117018060974129252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388921869) (lf 7527136375461634375738) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 1103478675795738646) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 136348502523928) (lf 7453205264187376533526) (lf 1812111379)) (node (lf 106114751766673) (lf 1035953265466703896) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1116998269160849472) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1130534359360454692) (lf 2007253) (lf 2007253))) (node (node (lf 837755303000948874) (lf 98965375549492) (lf 114359947362336) (lf 837755303000948874)) (node (lf 105015911211163) (lf 7527109346167288709164) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1117010363788755030) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 1130531063375659082) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 1026930672914726923) (lf 127556503011396) (lf 3422871587)) (node (lf 46734412161093) (lf 9150566944242804670516) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264581) (lf 1103503963624030216) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 7674755336560062316552) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3416479) (lf 6493947549655459119124) (lf 1155211)) (node (lf 26941055131661) (lf 128652189614186) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 9150539925943575281722) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 1130494776270176282) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190542357) (lf 981870486713761803) (lf 8560054944608236683286) (lf 46731190542357)) (node (lf 1482805) (lf 8412526031313100505116) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1117002666804641864) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 1103478677137915946) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 1026920779927552054) (lf 111061680865316) (lf 88521223397517)) (node (lf 7084401006900703232156) (lf 918828889500385324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034775) (lf 1026943868799320160) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 8190984947447971807240) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927598900822020) (lf 112157702848523) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 1116991672091082804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 1103478675124649996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 5903651734897633214476) (lf 548869)) (node (lf 125906229436579) (lf 963886877550231636) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 8043618185729653817398) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 16845471756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42333143932933) (lf 100064618266635) (lf 6272613642368306118676) (lf 42333143932933)) (node (lf 1351104630041640972) (lf 9060728944) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 8412697184591615311930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411994799) (lf 16442933274) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840614172431630340) (lf 1116978478555529244) (lf 7453367393773962166294) (lf 83418980840614172431630340)) (node (lf 169328347742228) (lf 7084369465202851627036) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 963882478899740748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040041) (lf 1130514568553513002) (lf 2040041) (lf 2040041))) (node (node (lf 121506572230797) (lf 1116992772206690358) (lf 8781559996377811468324) (lf 121506572230797)) (node (lf 69823350956087) (lf 963864886713696300) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1035953266137808996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408153) (lf 8559955857719852957704) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3359063) (lf 7674584201973245181964) (lf 1597579)) (node (lf 12282355879) (lf 1035945571368353878) (lf 12282355879) (lf 12282355879)) (node (lf 15638012041) (lf 918834387058524214) (lf 15638012041) (lf 15638012041)) (node (lf 62129454243913) (lf 1103475377126588436) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046286980775231620) (lf 100064886702104) (lf 91269397528596) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 94565516541976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 8043681241621995257920) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 1130507970812559392) (lf 7583965233) (lf 7583965233))) (node (node (lf 84022336846697872777953286) (lf 963864887586111532) (lf 6493992588950267789338) (lf 84022336846697872777953286)) (node (lf 12819292327) (lf 9150539909450900865052) (lf 12819292327) (lf 12819292327)) (node (lf 14430134423) (lf 1008922873220038740) (lf 14430134423) (lf 14430134423)) (node (lf 8523604031) (lf 1103509463866605616) (lf 8523604031) (lf 8523604031))) (node (node (lf 4228112411) (lf 102263910432826) (lf 107763548586026) (lf 4228112411)) (node (lf 35738356162593) (lf 8264961099116549947444) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510223393) (lf 136347898544240) (lf 6510223393) (lf 6510223393)) (node (lf 3293473) (lf 8560009900915381501960) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 107761535320076) (lf 11074084997)) (node (lf 1351817) (lf 1053965467436007520) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 1026920779055136822) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 1103512760522489876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 123154362794008) (lf 122055723565076) (lf 11879456909)) (node (lf 1450033) (lf 1026932871938015256) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 8634103152771341254720) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 900818890580885556) (lf 90170691190816) (lf 50031738724379)) (node (lf 136352328237236) (lf 7527082324569524437036) (lf 136352328237236) (lf 136352328237236)) (node (lf 136353804878024) (lf 981902374027870294) (lf 136353804878024) (lf 136353804878024)) (node (lf 3195139) (lf 16845979722) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893777) (lf 105562176995392) (lf 8560226095687728234544) (lf 106113677893777)) (node (lf 13624713411) (lf 9150503893848021368884) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130500272620437512) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 8781505937789120135176) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188963496369373188) (lf 3424627) (lf 6493929535256949604372) (lf 1188963496369373188)) (node (lf 129205167038635) (lf 126451354222603) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104460) (lf 8486367067296275890234) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9224444022773874507946) (lf 16845553686) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161191059) (lf 774704907143184412) (lf 6272631657866327261206) (lf 14161191059)) (node (lf 3959857203) (lf 128650377510936) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 9150566955237920948296) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 1103489671985922086) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 837769595577647158) (lf 91270471270436) (lf 1286173)) (node (lf 9224227823600260169882) (lf 837764097147093036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 8634112174264247173210) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 1130534362313244752) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1117002667811340360) (lf 130855440597066) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1026919678603984948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727093284) (lf 1130484879725854732) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424567) (lf 6051198665889813790732) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 6493947545257412608012) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 116555749425163) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 9150422830154240180278) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 1103509461450686476) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797121270128132100) (lf 9060614155) (lf 87970862596116) (lf 9887797121270128132100)) (node (lf 130304007577771) (lf 136347898544139) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 8634085135074296856634) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344681134) (lf 1130517866014703642) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 117110136348821) (lf 85771236130844) (lf 111060741341206) (lf 117110136348821)) (node (lf 12148056213) (lf 7084387479601361141788) (lf 12148056213) (lf 12148056213)) (node (lf 14832804037) (lf 1035940072937799756) (lf 14832804037) (lf 14832804037)) (node (lf 2056429) (lf 1103509463463952426) (lf 2056429) (lf 2056429))) (node (node (lf 103914386137229) (lf 864793387331960839) (lf 104464745218086) (lf 103914386137229)) (node (lf 11732696719620923932702) (lf 9150611975841031946284) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105785658228184424664121374) (lf 1117018059967430756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 82472499068936) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 8560036924712169029644) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1117010364392734806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 954863185017077814) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738633) (lf 1103486372243030036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 109960223064088) (lf 93468420816916) (lf 1187979)) (node (lf 8707709976289488437388) (lf 98963563118616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 9150503900445091135552) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 16845635616) (lf 974899) (lf 974899))) (node (node (lf 100065692762246) (lf 1008900883859898412) (lf 91269800181786) (lf 100065692762246)) (node (lf 16577388695) (lf 981870489130188828) (lf 16577388695) (lf 16577388695)) (node (lf 1108007568553951382) (lf 1026937271729553492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040497) (lf 16443228222) (lf 1040497) (lf 1040497))) (node (node (lf 6375858207) (lf 918839882200645643) (lf 127554758180906) (lf 6375858207)) (node (lf 12953575613) (lf 8633913994989921583156) (lf 12953575613) (lf 12953575613)) (node (lf 123710025113761) (lf 1130484879457419272) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 90169080578056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 127552744914956) (lf 13221601413)) (node (lf 1908913) (lf 1117015861950873696) (lf 1908913) (lf 1908913)) (node (lf 8043708269824413548682) (lf 1053942375879884854) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 1130491477466808342) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 125353654517784) (lf 8781695095570539806740) (lf 14026940553)) (node (lf 167133284139057) (lf 1026937269984591896) (lf 167133284139057) (lf 167133284139057)) (node (lf 8265082710607389065360) (lf 1035933474928508992) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 16845668388) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 954862082686615563) (lf 8781415878990712094752) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 7527091331768779194412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 9150593984532266614870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 16846143582) (lf 3318163) (lf 3318163))) (node (node (lf 105563922071696) (lf 954873081225707592) (lf 114361960628286) (lf 105563922071696)) (node (lf 15235375299) (lf 9150539922645040398388) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1130511267736879112) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 8560172030501967134728) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490069641) (lf 3375481) (lf 7453160227091591118868) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 126453166358630) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 8043681238323460374586) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 1130517865746268182) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 837755301926486044) (lf 8781388851895389683734) (lf 12013756563)) (node (lf 12550840499) (lf 8456634392) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1026930673720262728) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 1103496269055787046) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 918834388870463542) (lf 8191120070829955956772) (lf 18143888187405)) (node (lf 12685107357) (lf 8633941012189639344172) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 9150639022727563657306) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 1103512766159634536) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 963882476215304203) (lf 127558247841886) (lf 15235113123)) (node (lf 125907840344261) (lf 9150620987438333214772) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 1130491476795719692) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 7231790286609372577804) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 6272613637970259607564) (lf 1335429)) (node (lf 125906229436549) (lf 1117009265149542484) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 8043645207327418089526) (lf 14027399365) (lf 14027399365)) (node (lf 1108013067185963174) (lf 1130485979774369812) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112710479126669) (lf 85763786211339) (lf 6125057704176870785044) (lf 112710479126669)) (node (lf 103915460059277) (lf 837755296490422296) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1035930176393625658) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 1130534358689366042) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 837764098019508268) (lf 130851950936086) (lf 954862087049461892)) (node (lf 30239992635415) (lf 837755301054070812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1117004865827897420) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 1130507971886301232) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939724) (lf 963872584167505978) (lf 122056931524646) (lf 8117414157133615939724)) (node (lf 106115691405487) (lf 1035922480751755308) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245099727) (lf 9150639029324633423974) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440925) (lf 8559964864919107715080) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7453250294686092181516) (lf 2483101701)) (node (lf 1450151) (lf 1008926169741606923) (lf 1450151) (lf 1450151)) (node (lf 58829174300739) (lf 8634058111277509328950) (lf 58829174300739) (lf 58829174300739)) (node (lf 136904835916005) (lf 16845537300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 116557292929048) (lf 96766955749396) (lf 1433739)) (node (lf 16040468655) (lf 102262098051096) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 963875880890449984) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 1103509462792863776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619768341) (lf 94565516541963) (lf 93468823470106) (lf 18143619768341)) (node (lf 1499317) (lf 1035913683719208988) (lf 1499317) (lf 1499317)) (node (lf 16711950551) (lf 1035944470984310868) (lf 16711950551) (lf 16711950551)) (node (lf 991329) (lf 1130517868430622782) (lf 991329) (lf 991329))) (node (node (lf 53328528777241) (lf 1035933476740448320) (lf 8560289142783976652842) (lf 53328528777241)) (node (lf 12953559217) (lf 8633941016587685855284) (lf 12953559217) (lf 12953559217)) (node (lf 15101206689) (lf 1103469878763061256) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 7231889363602151653384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3441003) (lf 8781559983183671934988) (lf 1105927)) (node (lf 58827831877675) (lf 1035953267949748324) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 100064014762038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 1130494776001740822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 9060614168) (lf 6493974572352735019030) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 119854284357656) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229187940496) (lf 1053947874377547840) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 1103509463061299236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 981883684142137396) (lf 8560172043696106668064) (lf 120407060603027)) (node (lf 103916399583387) (lf 9150404810258172526636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558295504352788506) (lf 9150639020528540401750) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 16846274670) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 963880280748900424) (lf 111063828348996) (lf 2617548835)) (node (lf 46734143692867) (lf 9150548929844295155764) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 1130514566271811592) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 122054918258696) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3539321) (lf 8781325800401094754324) (lf 221195)) (node (lf 8633913991695749628042) (lf 1117021359777448042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 8412634134196832010298) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 954848888546885643) (lf 6494019608349008805910) (lf 29139004465171)) (node (lf 12550824099) (lf 7822194192156302082076) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 1130531060959739942) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 1008906381149601846) (lf 7453340379872779288612) (lf 1279038238836817932)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1117012562812010586) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 6493884492663606050824) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 1026932874555457612) (lf 8781695136252470034526) (lf 55528894341157)) (node (lf 117111747289221) (lf 1053941277307781172) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 1130494775330652172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 6272631652368769122316) (lf 1335431)) (node (lf 1324114368157466630) (lf 1008923973335646294) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 864791192469504054) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243941) (lf 1103472078591655956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 94567328481304) (lf 7453223277486374420500) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 85770362912792) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1053944575842664506) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 1130494776672829472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830433718291) (lf 954857684640038923) (lf 6272613645666841002010) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 918820093407363100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672278) (lf 981901274516242516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1810621) (lf 1130514568956166192) (lf 1810621) (lf 1810621))) (node (node (lf 2214846487) (lf 1053944574500093959) (lf 96768432144426) (lf 2214846487)) (node (lf 105565935583406) (lf 1116987273641852972) (lf 105565935583406) (lf 105565935583406)) (node (lf 1843297) (lf 1117019159881777254) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7231844327605877866504) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7453277316283856453644) (lf 4630618117)) (node (lf 1908903) (lf 119855223881735) (lf 1908903) (lf 1908903)) (node (lf 99740291233317385855918090) (lf 8634085132875273601078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016101) (lf 1103503964429336596) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695919) (lf 117653515730955) (lf 107762072190996) (lf 1695919)) (node (lf 12819226791) (lf 1116998268757737496) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771784) (lf 9150566950839874437184) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 1261025489527685140) (lf 94567329153068) (lf 111061009776666) (lf 1261025489527685140)) (node (lf 1581237) (lf 1053928083168247836) (lf 1581237) (lf 1581237)) (node (lf 16711852233) (lf 1117009263874408532) (lf 16711852233) (lf 16711852233)) (node (lf 794689) (lf 1130534361105285182) (lf 794689) (lf 794689))) (node (node (lf 10625756950164884652056) (lf 105560632983563) (lf 114361021104176) (lf 10625756950164884652056)) (node (lf 869299194305052832) (lf 900818889037381684) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 8781415865796572561416) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3285391) (lf 5682272796012252938260) (lf 1122439)) (node (lf 90068884532266470469812234) (lf 1117018059967332363) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 7822284280641524072506) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498250) (lf 1130500273559961622) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812127763) (lf 136348770959384) (lf 7674566193072293806102) (lf 1812127763)) (node (lf 12953460881) (lf 125351842578456) (lf 12953460881) (lf 12953460881)) (node (lf 5704933443) (lf 9150503904843137646664) (lf 5704933443) (lf 5704933443)) (node (lf 2007221) (lf 1130496976098770982) (lf 2007221) (lf 2007221))) (node (node (lf 981870491076804746) (lf 1116991672963498036) (lf 122056528871456) (lf 981870491076804746)) (node (lf 9224227824150620029098) (lf 8043618180232095678508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 8412724223781565628506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 1130534361910591562) (lf 3260681) (lf 3260681))) (node (node (lf 6644097059) (lf 1026930675532202056) (lf 130855037943876) (lf 6644097059)) (node (lf 55530505183301) (lf 981883683269722164) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1130525561388253192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 8781559980984648679432) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1269899) (lf 3359103) (lf 84672327663636) (lf 1269899)) (node (lf 24741897609229) (lf 136347495825415) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 954865384040333370) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324327) (lf 1130496975293464602) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801155093) (lf 1008892087498440732) (lf 8781415873493153955862) (lf 46732801155093)) (node (lf 169328347856932) (lf 810733702350274588) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 109959619412040) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 1130500274902138922) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914654638235) (lf 1035927979182309430) (lf 114360215797796) (lf 103914654638235)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1053965466563592288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 6493920521460625080328) (lf 3211543) (lf 3211543))) (node (node (lf 11611185315) (lf 112159515082828) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 7084387493895012302902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130500272888872972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457347) (lf 82472767504396) (lf 3457347) (lf 3457347)))))))
set_option maxRecDepth 524288 in
private def p32905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e13d8df2a467011491952dd8e12314c627867d18913bde01a80669d7f3d5c9678f1d0d024b7476f86470e261c3c384930f1d3e0ecc77b8249054e3afc13d8b9d0e662dba77bc7090d961b0c3098ef70d32368c39992e4a61f3d5c9678f1d0d024b7476f86471cae016c24d807b0e12067c9878ef70d322e4c13d8ebf048e370409d8ae6a61f067c12882491b824b5c75f52dd9cae016c24d807b0e1a1c2404082bb04e609dc13c802903fe49cc75f8e7d034a4acc74f92d71b822e4c12886991ded1a0698792cf0d023baa952d2ef011d4a1e43d876697274a1c1664681a5162e4c9528e891e0a4b740ed805d1e3a1c347a393290d024c7612e87b70f721d143a487cb0f5e4a34189839d074a0b2a340cf570d0219e433f8f1d0e1a1c2c6ba931d19454ca67ab8f1d0e1a09f4703929d1e96125c34f93290cfe095c651532983b60174386870b0e1235b464d932902921d1405687cb0ee20b3c3a583a50f620e74995c31325194a969458e89259e3bac7ab8f050c8e126c94592dd17263c74384805d03b64a9499487450f961a7416787331b454ca63b687b7015a052413052ff8e5a3272952c70b0e124bfa421c6b7254a210a993c04d013d4c9603c805d03b64c0c12e93238f5e4c8643d87b8a5c34b843d8531f80ba4c0a980c70d0e124c046ca531d82924b4291cceed24724c0a5c8c70917222e5c33d92f6a63702b404693198eda21e43b2531785020b3298ac07d0086027a988c70d0e12326433d8c94a60f01840388d678e261c44021804503312e4e6b392c1252a3c146b392c1259e1b0c365861b1eae3c743848e0704fa2e445cb867b1725359e96786c30d96186c9458f1d1eae4c3c96e9311260e359c94ec49f2539359e6b3931389363d1a6b3d3090e1a1c2c3848eeb1d123d1c98186470f6232546b3874b02924a7a3a8c0ad0ea21dda988cf05261f1c3415d930d86520e8a985c2bb1e094c1e98486c30d96186c983530980ba3baa983c0790e1a1c2c3848f4b092e1a7c6ca8d69192e095c16687cb0e8a1db43d680ad2606052473e5305843e075413b530383b6087a94ec07d0e161c2494e530184ae325a97fcd710cfa35b2948c70d05764a4297ec02904ed4bee06985b703a54a2e03f928aa5f316b40e952f78e122e4c5cc867f17414bd606c80df24e639fa979c0670006049a978c08b05964bbe3b392ed90f61f32975c08325d3127c06052dfa5be02b2973c86d0f014b963848cdb19a619fc66752e38f024b864368770a5bf1dcc91881268e9f1d3c3e952dd80ee01e473f52cf857e1c3496752db9cfe069472d527f80fa062493f52d990f21df296bc05b006e04ec96ac067250702b494187588f23217c3c852d38e1a1c240f38276a5a3017438680ad25121dc41d2874b073a1ec4189821ca59f0c9c1d152aba5561eb2966c1a5024d4b2e0be92b6a59321e43d652c78e1a4a42962c87b0f194b06389870f0e1a1c2415582af01020aec96052c3855e4b060f08276a57f21ec3b752bd8b5a16621dac70d056a0ed41cf52bb8f3e06fa95cc0ad25061e7a95bc70d0e164ad603f8160a5671c341d9839ea56308743c1885f0f654abe0938067255b1df4955c8790eb14aa63d092a790f61dea914c04324514a964408864a52b1c34384808125294a8e0ed92a1a52e087294fc77101594a762398452a5371e140ed821d25331d3c3da52978f6a02b43a78774a5171c34385928aa52b0aec139529380fe4a2a948c39f251f0ce41d1528d83b60872945c0e902c94a261659287815a4a163e5928390f21db2940c70d074549fe025809ea4fb1c3493dc0b3074549e62898116a4eb49d493bc72d24d149d65d1872f173d49ce386870b24e301fc0b252698e6a2e820f5d2690fd507a60f481eb0dad493e1ba8579249d025e04b848ea4df051c0b9526d90e21f6643e87d8a4d748b401747e391021f8a934c8810fad499e26e8502a4cb048c18f486790ce1ada931c797103f21cc40f478982461d4e2a988310ea620a428f47578eae1e22417c81b105722044174755905615443aa8832a4c3147492fc81b104f2204413525d86021f7c3ab88230a05496e18092598f2e1f6e43987daa4af13842a95255805200ac2ec52538af2025c0e48196a4a307bc15e8270a49f071c04b8196a49b1bcc925c1230a3d482e36586bd241549261ba8720a48f0aec1375245857209c226bc5750cde0fd424244cd899a02d426b524389b61402920c01500560ffa91fc1e303c248da91ec361246e02040f082bb04e148ee0f0829104dd0c2e18580e5022131de63b8c7b0c5631e291cc2cd0f5a21e43e543658e1a0db41b252378e1a0d9291ac3730e4148ce02f80cb00e148c642f8782a45f02e405e802ea45b078c0f286d6a4570c3c088522980be034c913c42300e1489606581cea44712a406052218ae2122a90fc0cb243b017c20e8070a43715c424752198ce61c8290bc7090e1a327a90ac2b70d2116d62da8720a427375c2a78dde842f020c1e38216a42316bc25085988833017c067841900e1085e236849f089d081e10b8207005d483e2bc837b0e41483636686bf24170dd4904c5790e41481e0f3826ea40b10cc326520390e2211643e8844a40315c439051ff8866155a265c4c50996030243fc88110fd47f627684ef005d47ee1748381069947e60f382b9045d) (ReplayFast.packedGroup 6 0x3a547408059251a09f43da87ad1bda20f443c807d009a1d843e582cf0d4a3a3c06480a308fa3a14207803900d54d1673d827b1d023b6635d86cb0e1e1c2412785f91db2306c62081f717513b6619c8337176e07dc6634e198d761b2c387870918a6386473d827b1d02093c19b8bf70bf207dc6c64e198e12090c19c8e8119ae0b246d14aeb99aa0dfc13c87130d761b2c387870906260e2c1c08a7d14f2335c76c82330492090c19f8e7d1d020efc5fb8aeb063209f47268ded025e0314026927f0052028c70c821901fe17dc1fa8d3c9db31aec365870f0e1239ec19f827b17ee3a040fb8d8d049e17e266ac37f0e120d441c5838119ae1dec66a4d7f83ee18ac76c4cd58e122bac19f8bf7251601fc38986bb0e161b2c387870d02ca038c3d983bf049e17e46c681f71c423a6a3d9c255077a4b2c77b8dff04fe3b1a3bdc07f0e261c2c384870d04860d141df8da502c2072c39b8d7e86a30bac1c182eb0e120d4460d83450e5a31421a8c70906720cf43968cd485d71c246298339067a335c39c8da4848b0d3c1a882eb05d20b9c118c231258e09123bcc24d048e3a0413d8e7a848b09e47418dcb251639841228e0301864c549a3817d1c623a9c09b928b1cc2030c98a817d1d4e067c9a38e3100b6049c3be878310f2217c3bc87b302064a340208ee5046a3b2a122c27f04fa3b2c1228f1684631c2c38693451d0601fc9458e6102ca038c71881392692016403387590eb621e443d87ad0ef64a3477281031c0609fc13e8ecb04623c5a081c07f0e161c349a38e310206059c0b0534780fe1c2c3869346a69301fc385870d006600d47018e31268f038c0c08162a68b1c349a1839f0e122ea619c833f17514b1e963934385860ad4340534185d20e2c1a7527f818a49fa6f3c13b027238749658de6a67f1c24161933d89461a3a99dc77b10f61d6a99cce7f0c8e3a2a909d2131b694cde5c4858717094cd6254868ea6671c24347533189460302997c6010d154cb62548598a61b1c34986532981c649ca710ce21026e394a987c061261d4c761638680a61f0ca4097528185ce4a02985c0ad257e1ee2980c8790f6d3bde77b930f1bf54bde04082bb0e1a1c24139827704f2075496852f5874a0b3a976c70b0e12114c6ca84590066023296dd2e125194a5643687b0a523396c7148dc3247304e40934ef7850209f47614e118f462e46436875c8e97017477b47498c8e3bb23a2c05b015a4b8c0954681a59e3bac02e874b0e921a047ab8f1d259e1b2c36187450492091c3098b911cd6375c7ae86990c062b9409d8eb125660aec783930124712e4612481f300ba1c34385837f1ea638445c892c104124a747888d9d14ce35a464b8bed0d062e4c173814925030bfc0f5834e9ecb22043f54f118d3e1a647b24e119ea64a4470886992622095c7884f538c063d4a708d3011e091d163a58f1d259e3d5c389870f0d961b0c3a286131c223b6494886990c060a9c761930117213846387871325220a9c70886990cf23c4413d8b908e8b094476787491e8e3d5c78e86811cce4b3c36186cb0c361d2c3a286790cfe374c389870f15de04ec75792b305760a9c708cf0504f64bda3a2c08303ae0174388870f0e161c2410f87ad0e8a1d646e9803700ce04ec09c8eaf1c6e4acc1d980b3017e073c0e9845708a606242db83c7091d37ce13d93248e974b3c77592cf0d861b2c7ab8f1d1c224a0430d874b0e1237ca940d30b1d7f1c341cf4e7985760e7a708ce1106724c2c9404e119e3a4b3c7ab87090d961b0c3a586131dd637ce9948f529b2b1c2c384808308a6381c2398f4a8e974b3c7758f1d049201e494a827b1d9d1d267ab87490c8e4bb475f849b00f63c74967874b033e069494a827b04fa39e41d98d95049239ec9658df29b2b1c2436586c30c264b6c1648d950c0638449658e94a5b71c2466692e50cfa335a73cce7904923a6a94ac1db00ba1c3498e4e798e121b2c361861326523ae23a5c05d0e1a02b43b687710e8a1d2c3e587b1251a0c4c1ce83a50d3a0b3a3a4d2ed1d7e01747ab849b00f639e494a87491d42067c05687710e961ec496d8dc304a2091c7888ec30c06075c10f52db80ba067c05687710e961ec43b687450eb24b5c09d8ec300ce09240028f110c06087a3a4cf571e3a1a0403d849b1d7e4bb473c932d252a4bd402e92cf0e1a1b2c36192b3076602cc05f839d0626073c0b38749259605ec6fd8e2905023b0c12482470c263c446e186990c0604e4572474980f61c2c96d8e7f015a1dbc3b887490e961e343c0814f0256153c28b859d1e194cb694a932f033e4b6c9968ea0a65f01749688b9303ae1a6476182491e214cb694a927301c638a495b816700ba1c3438483b325960e746fd83130076022c3b287670e8a1d243d687cd04420b3433c867d173939e69768ebf00ba3d5c24d807b0d023c74389870f04f24b0473c82a704923c4434c8b93033e4b6c9658ea09cf34b0403e827925da3afc7ab849b00f63c743868709057609dc959802903aa49cc968819f034a39e2976cebf1eae126c03d86811e3a4b3c386870925da396c04082bb04e609dc95982790052075472792731c9a067496852ed80f61c4c387870904aa191c0ed932d0492394c153827b264a09745ce867d0f724bb4166532d8e121b2c36186131cea4ca634c86031b29)) (q (ReplayFast.packedGroup 6 0x5ac6ca47778eee02b2993c34b0e121c34993534f9ce2153c735534d8cf6322a9a5c72907254d26056876d10f21d6403553478a26152a9a2c059027604a299dc10326723a5a597c70b0e52153c59753278c8e1c9464f400d8696002c00681530876098260dc13b18354c4e9898f56a6331db40564b5b874e0d2c5ad5285a50a0b3a94bd297043d2dbe0458b6f0f694bfe0ed834b04f2096a61ec70b0e1a30f41c083871919305e385870d182e33041c58c62a457014491552c180b24b02979c34b07194b865c887cea5a704ec036c05900d94b0601b8066a57f04ec90b52b98c021a4a957c033006a37dc9a38e24a4db0e9c167521780b23b6441e87b5043a002400292ae9db301643b0878525e53b0e24e8f569d7f4b841104c3d8e161c3461e8383180d3a5642f87f69d0b12640564e839e2e0c6472f4e7b801e02b495f87469cc31dd412d883d0f7d35fe0f08d7e9c9b018429581309c6303849874e1980fa1c24386828d04e5380e15b868e9bdb49b453c4de7a63202b26c6c081134135fe384870d01020a2c13a4cd79c2206f266ac72d1b213336625838b1b39331e5c88768992b037c0934c938696096a647c57d1af9312603c825a988324d40564c3fa4e6038c0cd4c37856209da4d0c7090e1a26823f6c87d0fd9306e02c819f037a049c5d7d2e70f450586389807f0e161c340b0871124e6038c0cd80852516379c70b813d1c9d2e763df8b6f907a1daa5a9c72f19ad268e03e80c705364c9a3a8c751103126860f382b904ed1d3641e874c933f4ae40e0493590be1dca418c87d106120763ba80ac876b0ed496047eb90fa20721a8c2e706010b4e173834e8207040c16992c71d120d44798477b9e2e1c4c385870d074a0efc0b281612596038c0b38e031c6201d401d92f086a34a2c49a87130e161b2c361870f0e121c341a887eb13422d4c1df834502ca0584965802903960aac15782770466092410580bf057a184c2cc877b133e1c2c384838b186e314461f8c4118924b742bf862123ed267e38587090e1a485c6448c9d191e324c64a857f0c423daa3f5c9350e261b3c361870f0666089c969823306720a9c5b74351926a1c4c36786c30e1e0e945b783510666089c96987ea86a30e94384870d133e0d4490b47b784ba268c3db4b538e121c345a94b8d8d3e326a5b7c7090e1a2d845ce838316dd2d4e4cf8c6893431c2438689a116c124d6389870f0e12020403e82ab1269268e43c87cb05951fae11982a685a7040c16983b102060b4c175d3431d7d0b4e16987090fd63a0c4d182d9133e0bac1c18da30d761b2c38787090486093c19e8e950bf236943158d8c85d71fac12782eb1d29268e3f58e8305a61c245ce838307162dbc19c8b528fd70b4c36786c30e124a2c11b83330fd6267c16c89a1973a0e2c5a9499f8e12267c1c0838b19ad267e3848c530706306a3f5c24f1e7a0bac38487b38e661cf46d142eb8e121b2c35d82430e1e093c2fc82eb046e1b0c6638cd30c3e185c66642eb85b20d145cc8b8d0c562e6a169c7090e1a2d8416c82d3193631a475f82eb25161c343848c9b242e1aec36786cb0d861c3c11b8243049e0ccc2fc8c0b19260e1c79e861f0c2e3252175d2170d761b2c38787090e1a3a0c1c38c0b0486093c19e8e950bf232743158c92848b21b43d8928c8207091408182ea86a30e1c60542eba42e1aec365870f0e121c34121824f0bf2324c3998c69068a0cfc64e8baf1afe326a122c103242e1aec36786cb0d861c3c384870d258e091494582eb1e2e0d44634838718160ccc19b8233047e2ebc76385f903ee324a1a8c279176e3bfc9458e5f1e2e1c4c384870d06720efc60587b3063208cc77042eb8e121c3490b82eb18d20d1497f42eb8e121c341648c9a848b3a0408192c71d061c2438689a3242e09e4389870b048a02cc05f82eb1cf609ec1408e7f1bda09d415e80171d2e027c3948e910b32326c1648c6903960efa175c103258e3a0412287090e1a268c13c823319aa39f405f870d0e1226844cf8e7f058a076c13087bb10da1ec498186010d1109163868709020626844d1899f04f209cc73f827b1cf608cc1248e7d1d2a076c13087bb10da1ec498186010c061a2c74b42318e6a368a081d2c702060d4417582311e2e090c76587331db108c608183511d064a2c7308279176e3c0412287eb11021f5c13d827d1c064d1c71880db046229e617382fe82070d4412287eb11021f5c13c831305d229e45758bb71e02040c7728233046e3b2c13d8f1682070c4c5758279176e3c0403c810304f609fc78b8e03049a372c063928b1cc201fc38587090e1a0594965801d00563a9c0cf92d70922030422b82b71e66126c79f4bb780fe1c243868bb6820701fc13c87090e1a3b2c17f82470486372c78b81031c0609f47808cd583c209d2081d349251639849a38e3101b604e43a5933b02052bae386877894f30c4c1a8870d1d061de69a183a286a309e4384870d0ef20d44189838b070229f453c8cd715d639fc13a802903ce39f418c812f1c992bae3848a7d06fe09e4386928b0ef60cfc5fb8aeb176f09d45d4c02924e52bae35d86cb0e1e1c2472d8ec3063207dc76f8d8d047e17e2122c2450ef20d4c17482e705d60e0c3848ba90e122edc19b8c1a8ef309e466a8aeb1c320e0c9a28779046609241218db51cfa) (ReplayFast.packedGroup 6 0x4d6e9ad8d70801b3cc40488059001a4d9604893618e161b2c36187091e9e3d5c30d87291ae235ac9adc6791ae900360d38491017e02e403b87090e1a129c7a38eeb015a1db43b7887910f61d943c687b9100e3d0c21e8007001a4bfe782823b04e6381c13c808e9e8702d405c807708b2116c22e8f431c0e08ec0278f0525fe028a9acc5990b563d2a0a2c70b2609024604881450d024d4638682b526c14cfe05692e302510246048814526231c249864145828a3cc295cc70b1e6e48447534e198e161c2464bc08308ad02460a2809109523cc434080bf0e1a05149b24b678e1a4c4464b4b3589423d2a58ac063056603023aec70b1d4a4844791414581221c4c385870f0e1a051412a834b1c3212942cc93590eba4d6c78e88171b2a3b3c99f808504fa3d5c34182ab16cd205e384849725723d5a3aec0830e161c2404884a508ae0f1c7a185990b3e114c22c825502861c4c388870f0e1a2c5459f8f1d0eba36547a5808504fa48441558eaf032e05ac57a475d80720164206806b0eba21b440b86a709812c5638584a502861c4c38886cb0d861c347ab861b092e36547a5808524224d440cb8b15166a2c5a9acc70b0122386425285990b3e020c3848457078e114c22c8145034e01dc02c80ad0eda21e43b288151e8600e49ac8eeb26b63c749b38d9504fa023a9b3c40d09754d6e041870b0e12115c1e3802108a61c3c15983310182031c90d53599c321c2c04884a50b3a145c9abc4310a56399a70ccf470122051470c834b092610e4248933f167e4c4a99fc37f0e261c2c384870d1e963c749088eaf077e4a961d38c689c33051470c93271e8d386604883a91eae3864767c7092571386604883a9028a01dc0d387091dd6076c7ab8d7f8d12268602c93588863069c03b8430875312a47ab4145834e024403b870b0e121c340a28083094a114c22b8459005a0f1c1d48f0526b609dc13a82b104f23d5c78e8f43092e00e46ca92a51afd0ea638584a501061c2422b8021005a01643868f0513424d6c13b82b1015a3d5c7678eea828b024470c931326c64cfc0d38f05028a02440d380771dd6016405683a901763b3e040877110da1ec43b688790f960164384870d1e3a35fc13c82750052075410e8313063204bc7334d7f8e160b2c16683a70d3e3abc9088f4a87530204384870d04e609e43b688790f963c741d482ca828b020403b8059015a1c2438682b11afe08ec139827704f207547a3876f10f61d1c3b688790eca01dc02c8ecf1c0e00dc0a2533f812238647ab53058b56166270cc7090952386495cc2c10d1d386695c8e18a5db0c6490b52b99e8e3c1424993571e95386625481a71c0701dc02c8709015a1dc443687b11e0a326c15e92b899370164384870d1dd63c1404082bd26092cfe3848e028863037c18c8744812302447a7438f8cfe326a11dc2b11c31052613080090299051659c808b0862051400740918122052499f8b3f04764b3c798423b835201dc1a582551d860164389870f0e1a02b43b9885f0fee08ec7ab8729071e4bb49b3929d0556328c5b382c91e394d9e3868f23194608fc78852ed8e1a328c34f8f1c84773d5c394823a967f052404892ed167e3cc415a9368967f0d2c36186cb0c361c243868b3ea5db0524976936726d31a047985367a5da1c349b2cf3126c30ec41cf433181061c2c3848330a5db052436187090d96186c048870d06962cfe7ab8729167d1eee1e380c7091d0cc624f80d50662115a048d36301223c143dd82bb1e611eee78281491eae4cfc385870901061c3413b802d08aa116422b849f04e609e436186cb0c363b0c0d4807700b202b43b688790eca205459c8e0708ee02743dd857f166a12f47a54b358e1219ec33e9311028e2cd2048d363267e020c3858709012202fc22b802d0e1a3c1413a81490d861c24385933f0d96186c0418457078e114c76181a90e1a3d5c39487bb09562cfc03b8059015a1db443c87650106051c97647bb8e221c3c384870d091e02749b087090f75024604893639b1a3c12048c1490d861c24385933f0d96186c0418ec3035201dc3868f570e523c141398277005a11540489361828e2cfe64f8c990cf2328a59cc033011d024622c827900b202b43b688790eca1b0c365861b0e120244703809d0f772d0c59f8679167108ee384870d193e1b2c3618ca3047619e43088c9882972e443dd41499e9e052c1618f3102960af416082b7017e06a40a480771e0a01647758f1d03b61c2438686890c02087c94b87b10b1621b465187bb0fea096c164838ea6bf3824155935d84fa2d6a0a5c14b267f153c7a352d18a2e04c20a4c1491e9d0cc601080c082934d740a482c31e6105260a4814b894e4cca0a4d35d0a9e05240a581470e1a4d3c79982c307460e7c18983a518364acc75841499e9e4d74798933f26ba3cc4161854f029201dc38492d126be3d6424a8330a5a34d742a7814925a23c1424a935b1eb14d7e253868e866301643868f3305860e8c189833125463bb2986c2c30d1d4b46968935b1e020b0c98652d180ee1c243868f071e66020415d89a104e60e7c13b8eed04f2075496882d91e3d4d762a7834b1e0a3d1c9adc70d01021c2415e8277005a1c2c2538456a6b3180494b535789464d563849353857a1a3a79fce771e7e037c1a58152a6a33d5c7579313092e))) (q (q (ReplayFast.packedGroup 6 0x38c06c928b25be4a6a229d2391ced0ea6384870d017e205a095c4531d9e114c97e928b0f76114c97e807f25161c2c386816501c64ccc15e80d900b235fc2ce851702563b7c72b8e251dda01e409c81290efa1e0c43c885f0eb21dcc1d480ac8257114c384868908a61c2c6bf859d0a2e4bf403f928b0e1a05940719333057a036402c86011c7a4c0c03c81db0f6a268441e87610f0a0ea4735831902550ea636786c306660cc400381030e261c2c24984390752305c90883be9aff3bac22992fd00fe4a2c385870d02ca038c99982bd1c7a390471b8d7e9c831c243444e3783b601e402c860113424c0c24c87b51ce2390441e831902723b6264dce67193638da71ece291936396a71cceed1aff39ac71c8c9b863204e490b47bb800e1c2c0d581a103524af47274453800e0164385870d0172124425481a925fa4a2c0b280e31e8e399c71b807b006a04e496a43a99de239bc71e81390e950cc67988c9b0e221c2c387870907524ce46c682b31afe0cc474b84ab0106114c22b87bb16294ce61d480070e161c2438693390106115c744802b02c94ce664d83a9000e040c385870d25fa01fc94581651afe036407182b125364d9c9458f071cb606ac96f529b80b239dc78a8efb03560c6494d9290a5bf1c2c386807f02ca038c06c928b000e040c02c807b0936191c76f8e2925be396a971c773015935fe38987110e161c346bf4e97800e4cea644ce5b18363a82198c00702063a3c74b83312671205e13b8c88875308dc00383a903524b8a1d4c0bf0172001c08183a9094a4d9c40b52e3892202fc05c80590e161c2438692fd2516059401480d901c609dc7828eeb1cce38dc03c92df863204e496f4c898922001c0818059191201e4056877110da1e0494886471dda39ac7a18e38a523016473b8e491e863bea644c491017e02e402c806519123b7c72d807b063202b49719290a5fb001c74452b9835639dc73592398c8e396a7a1c3192471326e64d8f309aff01fc95b8165003a038c6bf80c099371c2415b868f000e12a40d484910172326c03c8059015a1db443c8759000e0164385870d1d124a2c0b28e6701c638dc701c0351b2b04e40334d7f818e03440cd4b3f89462cfa64dcb3f056e02e440bc0070e161c243868e89102e3c12644c0070e161c243868e8b1e0e205e97e8164835306ac0d78e7125163a42048c24f0c2d001e00380910d0202440d48491262110fe1d38c6281233cc46448e03087e001c04887130e161c341a5881724220efc63183a71d5d205e40b8f4e991b059c0e748178122001c40b81a9092210fc7018c890696323412a87130e161c3c3868d95253a09f41558b5e991b06a424c8f46991709f45af4c89902e3d2a60bcc3d182d10fe0d48817087e3b0c7a14c6f874e305a59ac70b260a3db23a4c49126a906a6003874903521a023a4ce03102e024403b805918de1d246c680ad0ede21ec3c687b91afe326c7988b3518de01dc38587090e1a0d2c644899b02a60544646800901ba059c12d827904fa09ec6ca936719153cfe28b859c991739247098edd00a2322a646c70d0e1632343848c89269a3d9a64dd3630e91266634c8d748e93205c6378e0300ee016464d80ad0eda1dbc3b8887910f621b43e5878d0f721ec49ac8f310122205c12a8b3518de01dc38587090e1a0d2c64481530012096c13e8d9513321d2477d4999902e31bc03b80910696054c06c870d0e1626646468059251a4c0c18992b9025e3cfa9accf311dd6205c637807700b2326c056876d10f21f2c70180910e161c247828ee51eae4d6c95cc70b0e121c3433f867d26c23222772c081015a1db443c87cb0e121c3475f92970626075461e827504f20b2a645c0c9013d10fe40b843f26aa3c12637c1a7033a4ae49ac48179dca124424b8f57102e4c4424b8f570e12124434782bd1e0a1a24048870b0d961b0c3868f310c2e0d2c64584b10c7a31ba772c00703521a04772536187060b3a772ce031dca3cc46c681a901221c2c3868f571e0a1a7c1a58c8a9dcb380c0d480911dc94b6e385869f0e5235d2772c6cb0d863d5c30d93689c07001c78e41a98e1a35fc16183a3064e001c78e93110e1a0b0c1d1831300ee01642548eeb1e9e06a497b80ad25b63c126bfc0910e161c3464d8d8d1d9e12a49b04c9ba6ca326c03b87091c063b949aa8d7f1e01380e03b8059015a1dbc43d878d1936024438486891c060d2c0a9800913423baa701ce03193701dc02c8709017e12a49ac80ad0ee221b43d8932f1dd601649818c9a9aff076c6bf53698d3e35a638587091aea35b433f8d689e873d0c7a74b35966a3c149b48f311e9e4dae385870d06961ca46465369887e3d5a9b3c6471e8d2ebe5d781c2a6cb069c7984007846e001a9b0cf311e0a4bfc7a75359834e06a479c4007a6a2001a75fcebf0159001e0038f309e871c2c2489358800f3d0c0038b350e164d627a1cf4326c14d5e20484d4965f05ac5974f439e864d9297fc34b0e4e32327a1c007087f128c7a5400d8e124cba003cf31000e124424b8b3f1ead001e0068007087d201e04082b1018110fe385859d0a2e4d5c775443d8106114a003c00d1dd601dc0d38059015a1dbc43d88070f721db443c8765094a02fc05c80910e121c341d48f471e8610fc21e8647000e4bfa006cf31001a4d860488b3f26c1) (ReplayFast.packedGroup 6 0x3a7c02f80cf06960e9c4c78c6918c610cc21c854f18ba02b4779876d0b3221e42cf84c70f3e07040b4816b1c4a37dc025807095eb06e4251870b260a0022023c05d034e01dc38987110e1e1c2438682ab032e2d741a581db15ea2c4c0238def04fa2d8412d84392615011e605834b16261c4438787090e1a0e9c5ad8c691dee10cc0238c5d08321232605c0070e1a36e49ae8daa95eb0d2c003870d1b8e3a946ff816b15ea09fc1238ec696bb069c03b870b0e123bfc6fd8ea102d60e9c58cc1c116362c643d284391881002602e871308a60efc0d380770e121c3420f843f1e0a0d2c5ae87f70a9e3ad41d38c69087202b43b7887b0f1a1ee4004827b048e3b523fbc0430e260efc35d870b0d961c3c3868c63074e106412382510bfa3aac74d87f71d712d7602186bb0e161b2c387870d1e4a153c20c824704a23c642fe8ec71e521fde2ef8c86887f1c4c388870f0e1a0aac0cb843f06961fdc589854f1d6a4d747064b138e161c346318b5f074e09f46f747f78e161c347528dff1e4a05ac2a78b12887f1c2c77f8dfb1d423c340b583a70a9e2c6220fc0070e161c346e18dc71b72484c1a5843e8373114c389870f0fee306c76f834b03722cd42548b5d083e091c1534b5d9dc23b7c77887130e221c3c38682ab091637dc22e827d16b906e660d8edf0696114c77087f700be1c4c385870d077e06e474f80c300860e9c631854f18163bca60dc4530fee1c2c60d8b3509524af220fc04300fa032c02f87110d961b0c387870901461214038841f16f3185c3444b3596f2010c03e80cb0e261c443878247054e2cd40514b798e261c44385870f0e1a0aac2458b79069630f463a8f231ec209f42a78b5e987b1c4c38782ab0e161c346ff8e0d0a9e30f45af4c758e161c3422e8b5d18ea09f42a78f2496f31c4c38782ab0e163bfc6fd8f0d1e16153c22e8b79187b091c77b4c1b88a61fdc02f87130e160efc0dc80c300862c44605c4a90b321674603c53500e12c46061805d034e01dc587834b03b6300c3b7887b0f1a1ee412d8279262a2c440b38151029a037c9a74c03965e3a147b04b2f892602b2588c043018601f4388870f262a028c983841d09092c3e38885b90e163bfc7508f0d1e162c261d3854f0b4632ea0dcc71308a60efc388870b0d9e1b0c387848b032e06e4254859d0a560ccc58441b98e261c3c15587110e161c342dc8b0f06962c442a78b1318ea32146318b5f011206e46f74b0f8e2216e477f8dfb1d423c34785845d074e168c65647f7834e01dc0038dc11bb6370c6e3805d09260d2c0ed80ad0ede1dcc43d885f0f1a1ee43fb825b04f209f413d8dab1b7a01f40268b0f24fe03146d7809f01ba059c0a64b0f8696069c003870b1b722c141d384a90b3a4bcc18c852b1b6508ee00387130e2237949098ddf1b724dac6e1823b032e2cbc6d543a98a9e4dac1d44b098e261c44387870d0916065c584834b1342300c18c8ef11d3e2c3c6fb4c038e1a393c7378b0f1bd52c267858ea11dbe37ec72d845d02d60c645844b35a43e1212588c70d1c1a3ad47b08b0f82d611745884b058e2216e4003870b0e1a484c6ef8ddb1b72168c64249a18e161c243868c0b180e10cc60148178e6a35d23ddcde7011d1e0e5828387161d1df69938efa87533db438883a888af0b5c06043a98b720ea47b34453849a0cc21d4c70b0e1a0d2c9b58c850b463aea198c0071ba5091612287f482c3153c003870b0e1a4bfc6e541458c2e1a2a004c25b0012076c0a98eed0a9e3bca095c24d1b95001e97e833102561a0409587090e1a0b0c1cf83a325660e9418993350e161c3403f816501b24adc0b3928b000e051460d81ad1d69051672781a31ce1001e003833102560ea4340400782564b3c198812b0d02001c24893110255001e095800726861c2c386807f02ca036401492b702ce4a2c09580590e120e7c1d192b304ee0e941898161191201e4056876d0ee221e4436879f0f0206f40938e4e800f0cc40038e811d1639f422984910932124c74881451d1d114e0038e8b00f604ac02c870d015a4bdc3b88e971cfe21b416187b126560e8a198d351025704ac79841a989523b3a095c331000e1c2c09584531b1a1df40d487090e16020c00380590d861c343668f571e3a3a24782928b02ca01e4015845708aa124424f84a508b202b47a58f4f0a5e1db434f92db0e5221e46ad88150afa12f23bec4a71d9d114e385812b000e114c0d4c1a9094a167429587ba88a71c2c0958083000e1c347448eeb251605940718c9a8753001c2538e19005649cc744412b800e040c09583a91b1a3a5c94592b91e8e04ac1d48d8d1d2e1c2c386807f02ca038c945805900f6114c98980ac88a7001c0818d8d08a601643b688790eb21df43238e031c511df63b688790eb201647018e4887534bf494583a90356399a1d4d2fd0e161c3403f816501c64a2c71c812b06624bf403f928b0e161c340b2802901b2038c1d486cf0d860ccc3be87830932126c2498b351ecd1e0e5db807b0e161c3403f816501c603649458059015a1db43b8887910da1d643c092910f06205c9578e571b2a389240bc07b00b202b43b8886d0f621db443c87cb0eca09e40038103059a4a2433c8c3d252e0884219800503ae0c640478e53052637aa3c1c0591cbe38b47a18ee08efb1c2c386807f02ca)) (q (ReplayFast.packedGroup 6 0x1a7c3ba80c525f11dd60038ddb0e221c3c3868dab0916117463c83831a31163e36586c30b1e09443098f1125c91d964d0838318551d760d380771e5a3bec7b3805d092602b43b68879102a001c6f280cb00be09440e781d31ee2359c2cf86a50e9301c420484be871f1c2c90881a700ee1b2c36183a51eae126c21f858f04a2184c788838f1de20b3c3e9883d0eea4c24597438f84a20ce41c78f531b390e3e384870d0e920e2c1c78b668e93312c33f92dc8b1f001c6e08ddb00ba02b434f9284887f06c400386cb0d86371c770875d04a2184c79486030d2e1c946ce425b800e1c243868dc31bb60d2c3238b8c82c30514229800702c2375c7af8f5b0e5209447af8f1f1dda1b2c361876482c31d24004814508a6001c3be8f1d04b605846ef82511de61b2c36186131ed61a6430192e516ce0e0c6ce41618936069c36586c30a9e1ca421f8077000e058406281cf03a6059c0c4859f1b5e163c06e883f029e1fec3ca41618e1628fc0b080b3015a074c3b9859f10be20e42c747f7800e370c909936b1bbd1df60d38077000e1b3c3618de51df63db402f80cb00ba3b0c2a78c17048e0c4c1998edd244a075c0e98167043a167c3da883d0f2620ec0a7858d01b24b423a4c14508a6001c36586c30e92375c7768f1f1ebe3d6c39482510ecb184c7ae86990c0636723a4c453028a001c36586c31eae1d246e08ef3087f0944309843e8e933d5c78e86cb0d860cc412883390c2610fc7b586990c0633345b3468385024a2221fc70b0e12153c3948d691ae219e46b5425b8012096c229833124522cd212dc4530012096c48a8f04858b09ec5af425b800e371c77f8765166900263898453077e05140d38077000e1c2c0048dd71dda3c7c7af8eb100ba0e9c12d843f1eb61a0c02180c3131e124416246839d6201dc38987110e161c24704819702c205ac05f8b1d16361664341859f133d10fe0038dd700be3ac47af81a700ee1c4c388870b0e1a3b0c39480ad198231b43b6814710f22c743cf8d67032e070406185a3244e3d6212dcf1f1d620e9c7af8713077e1c243868f07069631a463680478cf631aa004c71308a60efc0a280091e3a011c12d8eaf000e1c2c1d387491b82010c061898f1df61b2c36184a11de2186c21f4749874e069c03b870b1eae126c19880430186263c162c05d01021c2438680bf04e609e4944425b8e261c44385819702c202fc2cc859f1d5e069c03b83a7058a37dc0b588f104b50b160d3807700ba096c0b58e0684b71c2c3848b18808f1c4c22983bf028a096c16280471dd50b163858ebb1d6a153c394825113323ae2023c713077e0b1402e849b0e260efc0238f4e858b01740d380771eda3b0c2a780ad18de1dc4189886d0f62091c10e81d71db9096e003870b1bca36e49098ddf074e1ca4660424b80ba087a0b0c0810e261c3c384870d258609ca023c1a700ee1c2c2a7872919822b6c0dd858f015a24d441c40098e26114c1df8145034e01dc36586c3058a058400483a900be011c03e80c301821284984861b0e920d2c7a58b2f0ede21ec3dc824b03b61df2125c70d04b6098413d86471dba3aec1d3824b18d61a947b847499e2a3a8478583a7087f1a7c972404788a6051438983bf02c21c44387870d0556065c21f8b1300121c4c22983bf0e161d2425085990b3e011a3a4c453028a1c4c1df81610e22065c21f81db00ba069c03b874910f61dbc5978f4a8e930d2c03b87b9264e096c13e8e12887f3b7c7508dfb00ba0e9c0b58b5d0e622c721d4c0070e121c346f28dc31b72191c1a592a48013114c0a28713077e0584587841f087e0d2c1d480090fed0ea621f841f16220ea477941619dfe4c9c79641458e1e1c4c229870902c2020415e870d04e609dc0f082af1612031400f81a700ee1d2406084a9261205145ad8251057a1c240038dc124264cbc7724b5b800e09446e341458d961b0c38481449613058438682bd0e120204139827908a6069c03b8b091dda3c7c758805d074e1d249444b0988a6058438787130e12020415e870d04e609dc0f082af03aa007c13c81a700ee001c3a48b09095203040618b791b8d2c2638983bf034e01dc388870b16b62de406180c1094616e49848c031de23a7c5848ef2980701dc0d38c030ee221b43d88709265e087a5bcc0071b8236e402e83a725112d6e00387110e161c346e38ea51e4a030c2a780c1094616e479185a3197632141c18d6296273a7c9ae8df68fef3bcc2a787f6961f1c4c22983bf1dbe0024587416182c23d1a57ac4950159263e2cc859d00be301a212c70b0e1a318c63680071bae017c7ad85870afe31846038c6483733c1c78f87130e1e1c349af416188a61c2c0dc898f242210943b2891524521c2c908800702c2377a48ac34b08a6069c03b87130e161c3c384870d05562bd461e827d16be24545b0854f08723bcc05681db1cc12bd6003870b0e1a484c6458daa8ecb0d2c3859211000e1c4c387870d1b8e3c942a78247054e3b1c5af827f245237fa212c0d30e16484425181a7000e1b2c36187091b863bfc76f8f0d00be017424c854f0eca010c038842516f11d960038dc301a601dc6fd80ad0eda1dbc43c887b0eca1e3457a85b703a12bd603b8167029e091c0018ef70115263e0dc84a308a6069c03b80070e261c2c384870d077e2bd46e08edf1dc2) (q (ReplayFast.packedGroup 6 0x219435b43c58ffe0f12007c747001d1d0e3a1800e8833016420c478d80ba4a323c5c0df00b64b321d4c19d07511e0604092508efb0204922477b8102491a185c05106151dd6040923a889f020c22740a780fa029a051c07d014517e636d85f886231b7c18844518106114222ac08308a919863848660845f018c1174277810209da137c08104dd09c6040827084e7020413947738102481a13ac08104e90d8638683608abf1c2c2af46658e1219922b0c70b0ac1158e38585628abb1c2c2ae413580c204d2038c05f00e1028603e80a0813f01f404f40a580fa0292099c061026504c603081308bef1b6c2fb45ff8db617fa2fdc6db0bf517f636d85fc8a2b1b7428a46638e12198a333c7090ccd197e384865e86cf1c341b343638e1a0d8a1afc70d06bd057e03f815e82bb01fc0ae416380fe058a2b2c70b0ac906a604081a88ee3012490f476f80c647e23b6c0071bc91dae0038dde8ecf001c6eb4765800e373a3aec0071b8d1d360038dc28e93001c6de458f800e36e2229c0071b6510fe0038dae8877001c6f141938312064a21cc2a10e4110961619330883f172c1e8441999ae019a1d4c07701ba05a40a643938baa00ba1c7c0e1025d0b16335872085671f7412dc8630f890916390866f067e08620c9c0c500fa028404f81cf032619cc1b982a6848319bc3904193818a01f4050809f03a219cc15092008323064c38f8190825f0184097423b874e0b2a11cc25d0f721efc43d883d0f9a1dac165808b074a32320a4c0790f4a1e8442f887b0f7a1e340a44235834e017418c8c94843f2bd424a85a30eda21e43cf881503860b2425e41d58b5a07420dcc5990b3613c42b14165907a1fe2056c05d034e09149794093834e0d2c94683930f6221b43fa404790f21e2a006d28d04fa2dba004c00d00124a2c00380471bae3ccc78f8e6b047a091c02d8eed1da20c640eb821d0f6a20f43b5809325964adc704816700ea0a0401e808a812700240068047000e375c11e8eed048e3b440eb8f33251639ac02d8319043a1eb443c87cb0d9e1b0c1998f1f0286040c389870d077e3ac41d38bff0596095c13c8bb71e0d011e0a18103251601fc38986bb0e161b3c361870f0e1a01ec0dc805f047a09441238333008e02b496580cb256e0594157816702f600545db831100e207540498ef7043e0e940e5877b00f61c2c0d592890922126421c85991de60c645a8421f83a615041a340938e1e1c4c15780470d9e1b0c199807b0e163b847168dff1d8e3bfc741804104fe075c10e8b510f6a10cc41e876b012507560238e571cbe39d47298deb1c2e3bdc0eb803b01161da43b3886d10f61eac3d887cd03f6087c30f82cc815b3cc438983bf25161b3c361833300f6050c0818c17087210ec945804703aa01fc385870d02ca036407180ad1d3e3a6c70e831903ae010410e800f0e9a1ed2056c70b0e1a01fc0b280e3256e059c0d5928b008e08d41d380ad25121db413c8879176e1e7c0de81371c4209ec7144235808e3b847168ec71d06075c958816083ab4a2c7278e5f1ca606841d3928904f209ec5db8e5a8373001c6e581b900f64adc0bd816725964a2c003870b1b8e36cc6d58daf00b606ac01d81d501161d9c43d876f165e02b46ed84992422377a0eac00704f209f45db8dc283734a2c0038dc71b6636e40d583a7265236bc06d8137000e4a2c6d9805b00f61c2c95b8167037a1e8c3d2886d10be1e043b98129015a145c24884990b3a377a0b0c0db026e049a006c237001904ae0158404801b002494580070d9e1b0c199800d025601fc385870d02ca00a40d492cb0286040c94583bd049a05820d4c7090e1a30da0b0cc17000e1c443878dc11bae36cc6e183190866191c0b08de5167e122a006c00702560024126800c82c31d94609404780b6017472b400d8286040c945807f000e1c243868dc11bae36e46d981a1063200346f286471b860ac45d48276801b01ec02e80070e121c3415b8b3f1bb6124c056877110da1ec4006822303aa076c13b8dc2801b0adc0064009800e0024023823d1b69011e0048007008e08f46e54047801208f40dc834b02c2011c0048d8d046a06a411980071b8e1c4c385870f0e1a36f415382c48353001c0d49212846b001c6e38dd70e1637943fb921104b506e69b1800882c308dc0044047801236340b080471e663c040dc8f570c8e3d5c6c68f011e2e001c6e587130e1e1c2412082351e7a3b2c153869904f62e620dcc70905824cf47538713077e1c443858f371d9e12a42dc8f390a9e168c6b187331975011e3898161077e00246c680070e121c3411c8dd71e3e3ac478381b9074e0d2c02180c318da31a421281a9008e3d7a11cc00902c21c4c1df823d1b1a001c6e3841f03520ea20b0c009000e0e3c00480070476058400482391b1a001c6f293271b85058600482b30e124cd4004800702c20e3e11c8dca82c300240038161047708e46eb41618012058411c823a82c300246c68b3f0472001c6e1834b160900260048e88828b012420c40099e6201dc22980070e16069c0a2800902c248441c78dd71dda3c7c7af8f5900ba125c34f80ad0eda21e43e58815087e032c02f81cf03a6359c2cf8748887f4bd478f438f80ee069c229814500121c2c0b09211071e1d7424d843f0b1e1dd406592f88eeb1c2c90880071bb6) (ReplayFast.packedGroup 6 0x3b44845816d2031243e396890e86e31b7c1b84eeb83863b9643387a29dc3020c03f84f10ac53b7e37382e906023b76427831e9db31cd44d34ed58e6e2672768c16902d63fb2767c04f01453b2e35586b10a393b1e0f681ef0dad3b0e36b81ef246d3afe03c881c9d77385c1bd80a09d7316b42cd4eb581aa134a758c05d03ae1d0a757c451192e15ac7104eab80f612643fe4ea7835e4a7a0fcc1d703f13a961ae815c88eb15c423a8720842f085c2af850f0b62152a145c2b105163a860f0826e9d3f0ef41d991b89cff39fc66e4e9b8e5a3a6a67ac62f0c5633d274dc7351b3933be31286290c4233ba74bc7350e5a33fa66ece9119ba1cbc3998cd899bb369c39e8cdc9d231cd4396873919b53a3e2788de49d1716fc2f24e8588ba116c7f74e83a22a445c30190f09d03014408b4e7f8a6e074a73ec1a501be053273bc8670ed1331e663808a9ceb020415d80c09ce3016c99f4e6f84fa39ae0ed8c489ccf01540174e6183b209fc6244e5f8ba2396e37d86d69caf02d4059868e9ca71a7c1674e4f81d204ca724c35d0ef5359e044846b1ace05da720c29f1c7b031c0514e39872a0bc41af4e378af202740cd4e2d89524852714c5bd0bc5389626d85029c4313c42af411b81c6057208ac11b002a045270ec2bb07411dd62c98450880f0af43ba43fd87fa00642034e178192028a536c7e105fd299e536872f14cd384e2238c789c1b0bbc91b4e098fd621142f086b10a01381e27585149c070bbc1884dff87ea14526fdc6fd0a5d0dc61b887209bef0fd42fe41eb83d60d426f7c67b0c9937ae2e4865e9bcf15b46f2c1590abd378e2e6802e9bbf01dc03d8d6b09ba376e419881f0a05375e08685149ba717342e5802e9b9f13ac2ae4dcb86da1c826e3c1c90181370e08783109b8304040bb4dbd8f920a1a6dcc2670cc136d62e485f89b67099c1af4daf8fa620d26d5c2e706a536560f08270896f01ec03a84b69b1b01ec03c8d7e896f12dc2334d7f8b7e193a6b5c4dd0aad35a615d835d0745359e3e987989ac701f406280c099af15ac2b14ccd887a325c1e3921a997705bc0454cad8072103c0354c9b8b9e197a64ac3a7103a05941c64c938ae6066a646c5670ae2057c00a80a0991703a40974c898b2e13c42ae4c8781d2057242cc0b50166263c26fc5cf0d1d09860d58319024d041e42c81db00b201e401a874b01b61d643ad874325924c04953878d263e098437883170632170c940834f020e1fbc26f8810990b17cc20d840098f313c42b385910ab931d6071817b02b92c463348b1098df057495a80f10ab931b605f84d098d71d640354b5181a22d42634c07700ba069c9504b5183122d42632c03700d50e4e2eb839298c7478c24a91e098c3176436b4c5d853e0b82625c5770e412d9e18c8b6687770eec3904c41831a1c8261ec1170aee065a61bc8111066154260dc25b0505305e3ff87de982703445a84c0b83ae4b04955821c980f1d6424a87fc9807008c0974bff8e762a125d4c3b70e412e6615b82e0971b19ac3324b79a5b24aea5b7c5c90bed2cfe1cf83a106de2cfa5b3c0db024e1e1494c878c96374a5458d4b5f80c2030220cc3a508312d762de85e496b70d2c0d3814c96a30ef40e74b3f85e248da59cc6910d1e2cd62e78664965f0384099442580c2109258dc3130f192c660df808d250e1e823cac4a9131d0f161e2879496270b0c9114b118b921992587c5cf0c2d2c2670881be960b11840464af586260e6a56dc4030cde488251fc02d0801268636c8720933f00a410c49998b5613524c7c2c30d2124d62958134922b19942e485d7043108e603c827d006608e2478c5750e41220e9168218910301ac43ed2ab0f19216613d885890f71b7c36c834690f31d1c3eb42a9817e0e8a152c2a90e3a0a92439c2c3074121b61f7866f241617da435c5f3080521a640186b690cf2e440334865833a05a401a841890c7032423e80a290bf012c08d8111013e029c01480c909ae086242cc1d9006e09740a5c14b00cd20fe13e8079107e00143db48558cda0aaa429c07904f607643db4851859a1cf416543cba55a019a1e4c3cb07921b5a21cc2a30871213e3f187d6909300f4140883e908f4a0c3a5484181c248aa3c5c13b0f15064e0258192907f01d4978400d80ea0032341c0750d051eee03a87ba907b017494b483b80ba3afa41cc19f25ad024e02e8092906f01e4649482d8e1a48f20b0c19f02c1208e0cf93449033067c95f481580ea2ce2035c05900d5019e02c806680d30164034414d80ee053210ec05d0439023e03a808e84bf01e412f425d80f209720a7c077029d054e03b8152811701d4045415180ee0542111c05d0445088602e82208253016c094412780b6049a046c0750119098603c8260902321cc43347e790e61f9a407c873108d202e43e880a8f5721b43d547fd90f24c623a1c8790e851f863fe87e08f931ff43e4479d8ffa1e72402c841106d200e420882c9003210441147ff908220423fdc84110091e6e420879a878b218c1e247f990c621623fbc863109d1f4e431880e8f9b218c40147cb90c621223a3c8810e8d1f1644088548f7f1fec42947b98ff620fa3dac7fb10311ec641e88508e83217c3a047a590be1e92007c87b001d1eb643d88008f5321ec3d4474191061d0235bc86b0d6d1e5643486b68e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0d6881c964713cc57ec3cf0dad046e0c0811a95b7076c41e4acf839a13242dc4aad894e195c1e784509533371c4bd4a738ff21922536c7f9106929363e287d6948f0da471c45dd8fae1f843a388770bba1c0a51cca39148e2a6407f8b22948f03ec0808ace94732ab457e80fd179528460308131004603024fdc70d06d21c82274c4e913eb1bf436b499d87c2142441088250f961f842f286b30605266e1f089958b7e17824c0c6ad0d5e49724bdc5730b71101e2e48b11080e197a4bac37b0ce60274155412b802a04aa4b7c04f014d257604180811669255e2df85e312a329b4426421380fa020433882130559082603e808105b2082415249439036209c28f4941810601f4013801315b6121a497c0fd1c4924a607a85028cc7020c0408663017202dc041808116712486041807f0ada1582488c9112006116c7fe491188ba117c88448eb8e5a1cd454548e78d6e22464008500848b15e4245407398060d14039824511d62504489833f11ce24442bb88909223244444f82e90046004c040807f1242045c07f83010fae1f7c3f1880112a2255c28148e7867e244444f82e911ce24844ae8f0691cf250c448c8f912520cfc488889f00fe239c44880fb028e417c09189270e6e14c4497495d810601fc26c84dd0ac624a24abc4dd124e1cdc779494391463bb24a0c2d906e601f404082ab054a19cc336867103e61cd452d8a7313fe16fc19f895d14f21f743e585e30bca1cdc31783e3149a279429d8a10921f178c477c7cb0fb923ae1a28ed900e5235610582a4918b0b9407d8300914f0b9418048918046004c19f8110848b0d140398c03048a22444b348a386ea01f403f8a3891231b9c04180230026020419f88a912860b94448811111de03ec18087d70fbe209c4008737133a228c4ca88f9133614c44cb812309c2147c832906f0a9e3c92451c0830a06389426e899718f2266a448c375069e072c76a4245868a01cc5238c0311460cfc1ba834f077a0ecc0e5889100fa020412290350502467a122c33f06ea0d3c1de83b303962244040916b0e6e020c04082790026009410c8b110db608cc1ba834f03960ecc03e802300fe229c122819913ea045c47c897a914f15e42b6897b13e9224613c808300fa004c040802504ae22441a58f1d114e3c52448c25704f2020c0098081004a3c5c44888a79de20862451c33f04f20d140398a47180602bc041807d0046004c040802500fe044445183bd07660ee40e8890f11aa095c45388c51e4a3c5c45d88910dba15bc1198219048a3c8c588808913f523160118013022201f40a3834b118a3fb413e90b4914f095c13c808300fa004c04080251282229c4c080fb16223c9410c897d069607dc78a48d5815e07441dc83b3077a008c009811104f201f4040802500fe23544a088a701f6389c83d8fe92156051c044828112ea25bc84c8567048923560118013022201f4040807f11aa051c78f88c51fd20a0447548c5917623e446280fb12ad23ae47590ad21320c6411990a291ab40348689133226a0c64140912d04664492451c34500e6243c0118013067e044413c8c03010601f4040802500fe3bec12b8f2d1e4a3ca47fa9007026e23544518b110432233c0fb90089e5b0cfc011801302223bec05b807d06960e8c7684f2984fa09fc0b7912104864472792c07d00fe3f9413e827f20fa090c83c4f239fea402c18c90109e3f01f4040903102da42aa78ec27f04f640ea78cc37f077d3bc65888ef09e2f01f403f827f04f6403a78ad02104fa45c2788c5bf0bc53bee0408efb1e2205ac0b690869e233bec03e80811fd205a480b4a47816e020c1d18008947315cc0e5819692f7020c040897b14723c445234f0d88661922770c5bf04ae192a5ffc4330aa125461748f0c91f3020c03f8569071123ae5ff8ee1076641a245dc8eb11f2228c08088ba91f303f407d895091d7226447580ff11f13c36379812317fe0c7a770d05f1fc605ac8304bffa0ca0d2c82f48df8de64992039c9a900e63c344848147147a237c2b38bfe91bf26a40398f0d1212051c51e8989010601fc77085610ac628c42bd84d909d6285c46f86f3024603f428f925f0a053c3603e807f06ea3c5478681969e2b15cc5ff4f1184ae10cc8d290fb0632462a786c1cb17fd3c2e219864e9e0f03fc92e4c3d860210be3f08824869f01f4011801300fe30f2039c07d0046004c03f807312120dd419f895f085e0d3c49d8f07077a30f661e81909e0f020c03e808100fe22440fb8a61162229dc12b900d050244ca448c07d010201fc804912504fa449a217c33f12be26240f9928107162a421c4c4eb0ac50d3e1ba807d010201fc15282ad077a1c6c0cb407380e60d3c0b3807d0046004c040807f067e237c088895f01f63f9483c827f20f50d3e0b3807d0046004c040807f04860cfc46f811112be03ec7f2907d04fa41ea039c98905d224ec1a78389127601f40408f0711be24ec1b9816711220e94041807d00e6008c009808100fe090c10482ab0222257c336867301f629dc501908120fa10bc944434f80fa02041a787ef0fb60b6415281f314f20cfc4af4f0785b20a92782c57b0aa53c0630386d697ff2ffc5294eff8f96178277dc07d010201fc806911f02de41ea77bc38b13953bce041892918f224ba778c737148d3bb639b892e9da3) (ReplayFast.packedGroup 6 0x17c05e80bb003a00440a98fc30b3a14c408b8337067e0e820a9c37f017a018c030801d002216742988529022e0c24199872d1315047e28e805f1fb21c1c5278fd70b2228cc02f851d00c23e3c0318fb1149e3f5c2d68fa1033e3f6438390090a9a02ec08f81230be2261c19c89c3036a241c12782491f823ebc1d381d71f8608741cf87af0692056496281531f3117c602f851d00c23e3c4f88a4f1fae16b47d08fd90e0e164480481230812151c372870310e221bc3ec88271f4a1cb4180898b12c2043c19a890b036a271a28eca4f13e23ce420480610be2103420788cb0dba14c429e856f0a1a14748f491110b5a403c8ae451d800e01842d585b72226457c09d88dd117a1b94381887110de1f644138fa50a3a1384460855d1d961c84186830111413b2e05e80b108e21342465c40d000e102405e80b100c23b2c2d585b70b62444c8af8f4d02763d6c45b872107c2134433788ca9d97018400e801123d244442d681170226457418781670276067c7ac917e8be327c45278f3920ca16ac2d6907b0b523ccc003801d0022421c36e85310a7a144c45e88dd0be21c84186811106ea22ae39c88aa8be323748ec86e508224774381887110de21144138ecb0bc2232c2f89048a10f001c2048061003a00447ad811702261b7c18781670e4242048829179033e3d62824c0bb0162004400f866f0ce219a445988d70146226c13884b5209246a413f917aa103008400884030cde0ffa83dc007081200840088f8522a941960038409004200448ed8f858a263e12805c02100223e1620183ff0cde402a7accb0925813cce0038409004200740088f590a26100c1ff811702261b6c3378f329eb301848ed91050b5a3e12794c6fd1e51293e79c81bb1493293c39a8a4893e33ce483290c520f63d644f884b514913d6683d805f1f024194862841121921c1c7c98e3500c241b421f8f39081202c42a588c70a1e04ec8478249049e07447ac81d3213a42dc0b383a510921c842418ff0a0fb12c4524507b80be3e0483290c50822017c7c0806120da431c2d6908f0276432483cc707201141a645984b511ad077e83f908f0322077c7f85065a18e266620480bd01622662830c16b1fd9077e0b5889483bb077c0ee8746946728bc3968a329e73167c79c8f1f00be167c204903b9de63f52810c01d00221c841b883750221405e2e385f8a0170074008811702261b7c79950078ab6166279ccf1f0812401c8059017017a02c479c84d522ba093c7fe81d1031246fc1d281671092413280cc06100ae20647ff9101001a43e279cc1bb017a02c403084d51e72444280bc40920163c7c12480bd016213548bf50118e622a32807c13b2013402446e500ba00e3c7c204900b081e06ec9a38ef323b1402e2048ef323d53ce609d8f38a0131cb447046199eb21c8230ac6190d8a1852803cf1f081202f405884d52189400e33992349ffb02c40e9486b804200444354ff588123bca7f7c18f013d3fb60198e77011905b67f6912302da406a7f6c16f02d2404a7d2c6b50d5e14727c2c13b22a93db68e4843122793d0e03090db0272423a6ffc5751bfd3ce639b88dc9e4b19cc04e848e9e3f12e40dd85049df7075c41e49b186de0e7a4a9c30d06ea0d1a282c737150106ee383834512a63c940dd85390a663bec05881d3003a00447f68fe51fde04dc7a78f84837706ec792850502460d144bb873f0e62271a4bbc33d12ed14161a28f1e83773db47fa834501623c940e989530956017c0dd8fa51e8604f429f842913620f4c79c86f309b6250c2824fa5817a01847d241bb868a02c479281d3017a01840dd8fa58b3643827b6cf6d068a02c479281d300be3e940918f391f413e961a280b103a602f402f8ffd0b363e927fec34503763c927fac34501623c940e989531fda3f9479c8fef024606ee19e81ba9fdf018402f8f8e9fdb01842089115027645827f2c05f1f413c961a28f2492d30dbc4b443e587ca1eb43ad4fe38b7a17827cac40d22093e4e7c2840d217d3e1602f8f809ee31cec5434f6d817a018402f859b1f293dae33887209ecf03fc284487990f20bfa7b0c9511c513d2e97082cc89bf185c26f86189e4704f409c90da92a73c8c4a98f4a9ebf04dc7c74f5d9f2604dc7c14f5b803a004418681169e973d2c7798f5b22ba018409d91109eb7017c7ea4f5981623d4e0e9837503a13d2e0588a07868a074a4a9c0bd0a72166c0309113017a14e42cd8f230a7e017c00e80111ea63d6419d83411e96045c0918f85140e03fc4a94f59817a166c058805f003a00440e98fa5026e3d3c7c24f5381620074008813902760d140e990931e9f0d0c08b4f4b92ee1cc44c54f4794661cc450f4e3786f638da4b4c56d02b206520ddc977037625a27a1c9d9115e06ec4d64f259e4a231a79ec13b027a41c279cca1f037626ca79bc8d11e2e232a799c3792411200e1b483be8fd3200c3f44f318ada1c82796c0ff1dda10be21783509e530bc419949b1916e28240dd89b09e4b1cfc4554f2391ae1cec4634f1f943e1cfc4d94f1780c63c1e2e386169df7276439f89ac9de702f405884d49de3136c776925f24993bb607f8e248cbb196c32e86109db3075c1254ed58086030c0384e398d0a173c3084e2788ee31e61e3844e8ab315649384bcb86de482259ac54f02a506be0d7934a903b)) (q (ReplayFast.packedGroup 6 0xf64976816b21760d5483f458d80c241b409d8e35000e02ec91a836d10324bb4189839b2175054e383800701760074008801f02a61c841868923022216a4127816706de254c13783132031160e00380bb00ae0074008801f211e458475687070e420c3449181110b52093c0b3836f12a6406c8a8826f062600348a6451b817a141405893568a0b000c0ee840f081a001c0bf811f0af6102405d8061218a44444b091eb0e0e0494282854b0a92143429786fd204218641d0915d239e146618c88188a0b001c2dc818b83161c821ecc13b043f2c240334125803a004428881130ae6152a001c1dd081e103408f8409024a000c0ed81d707b2087c124917e87b302ec008801f235e460414a830f04e219a410c421f817a02ec058801f09a20924339866b04e245aa092c06120da43148648ecb0612430c847807b093209242c6400383ba00e4207840d023e10240308057003a0044001911523d606b477983090b3e458409d888500ce1d6c3af87a90f4a06fc0b38113022214c417e830f066e22f48c088a5024a07f41ec800e80071c1c0ee8039081a047c20480bd01620184124824f043e000c76584d108b219bc23f8643047218042829101237a06b424c883c8a0b018412587af25924a64943875900ce1414875808f1ffd141640e813b0932456a001c71b0af6018402b911122ba16e40d6813b0a92221446385170006160c470421f83ba1034204830922fe46fc0ee840d00c2102418491110072047c2bd80bd0042087c300824b0f5e4a649438239103a126424e8c6323da1944228845908f24134047c281011d0c262db8ef28473223c39a8892843f02f405d80b10042004400f86430cde19a433884d108a21a3413880a323c247b48d6823920990776003817f023e1024058806300c242fc7a09105232206b410f91d9092a10448ee87070a0a1d448aa818b0b661c840ee851b049e46ec28c821d04960c6430091c90c860ecc3388e7f0611146e031851b2321077608f817f217e087c282840923b210443a891550b66001c7a0818b0e42477424a8061220a06b4031919103ba048c28c821d0a37075c12491788a33015c94a9299253e3afc03a91a7208e0a6493f42398c8e08e20eec17f00c2441408f85190a3642fc10f850508124764208875122aa16cc0038f4103161c848ee8707092a06b4031919111ba1c0c43781dd110a10448ee80632322102446b84b5116620f433787778c02190a3a8d1dd0e0e42fc03091050af606c409d87510a2e151c28885b88ea315ec00e8011117a14c44bd81128a0b476420891dd0e0e125403091050812152428b850522aa168c09d88c68a0b018c8c88061220a02c40e981d1076605ec7b6421f88123bcc0bf90bf00c2441400e80110b6e455409d821f097a237429e8f4e897b18c446b421f82fe018488285b722aa04ec83c91dc83bf1d4425e417f823e017c0ef89b3218a3e0420890c90e0e05fc25c850482ff017c7c0841121921c1c030906d035a125403190a70812015c0bf89f1253e1eac94a821f0c861804124824b03ae427210fc5db0be6427401b81d703fa20e410e82fd211e0c4c18c8347076642ea0bfc05f1f021044864806120da10240bf908f0276087c834458d9072427210fc06120da017c7c0813b035a15ec02b84590ad6087c7f884772186157475584eb0eb221ac960909c843f0184836805f1f0204ec0d6849500ae01d401987bb043e284a0bfc54d00be3e0420890c90e0e018483681ad092a0cc420481b50af602c402b8a19253e1ddc94a87b90b1a145c2a385490ade142c2ae855f145e11d41dc817f039d28be02f8f8108224324030906d00c6429c010801120d23214091909d1453075c10e4a198162004403a807b00ee3fc4861907f02fa11dc0504a13849e42da4f8c0bd00ea01ec7f88e27218526ce02f8331081226ca0efc05f0662047c2048ff503be26ce289900a83bf16c402f8331036a241c39085b70b3e02c40308021003a00447c0906d211e06b409d89b31d760ffc7f8853d03be22cc4f8889502ba02241b6889a93e3017c7c0806120da04ec03190a70176007c0b3836f06f60dd41bc81bf04de0d1c3d18b1b215d270e1b7815e9367017c7c0806120da04ec0d6859f0af61164236847d21863fc403d8499006626cc83f89c318de059c58c49c380c241b403190a7017602c402b834906d20db41aa82e1217642dc18c8c94936704ec830498b904a1f8418340038ffa39c43ac800300cd261e02f83310e4125867a4840d1e81248e00e801106ee0dec088490b83ee0c1c47785e6920f02f4058847b09a1232e0319167205a205601b82811cee2052450c1ab25d9062e00e8011061a062c08845f19f3217a61b6815c8b5302c40088fee8a3b0e6c7e14309945226cc1648922836b008400886dd0db6100a08fca4f00be147408f85ab1fad054e00e80110dbe1b7408b411f8a3a27c4204805f004200441988fd5023e102c7c28fc8823f017c28e8fd713e2008400e811f036a054c286852509f506d608f851d00be3f5c05e8f3e82a7147402f8fd90e0e293c7eb85a913e237441988409003a00440a98a2f0a6214a47ad811714261c8418490810dae3f242f483e114b9054e08f851d00be293c7eb89f100c63ec40308f8f017a054c18d870310e21fac396859d0a6228649338a4082a7) (ReplayFast.packedGroup 6 0x5fc0c541858162007400881850bd2027a0c5c0bb00c2007c0b788ff06de0dec137892b21f209f413f9101048643aa08fc11f033e01840d189992225047e20480bd0162047c26a4153806a219a08fc0df000604f401a8ee5023d04962d88582823f167c06f8003027a018c030801d037e059c0b7811f205a05b47ff815d024a0d541ab904116ce40d2092c167003a000c06f811f02da057c2b3816f00c23ffc06d8063205a04f401a8409024a241c823840f209e1c1c76582492096019c811823907863ac43ac41259c0a261a08fc16902ce02c400e8011014215c423e8473023e04940af80b100220284239857100be0cc40a986bf0b5615720a9c0b1002202842b884090b05049602f833108123a1c2c1411f8162059c008809f02d204f401a806300c2015c00e829705420db40ae913f225244dc89e912f21a60f0c96080db02421d6a06fc05f0006037c08f8fa1024a167c02f80611f1e067c06d813702524b9c3d18dd1066202c400881bf02a6059c0b781691ef23e64050809f191a4862092c05f00c23e3c00180df023e3e840cf80db026e04a497387a308123bcc7ea817f037e059c0b781251ef105fe2d18f1e824b017c0308f8f033e036c09b81290f0a1d3c91880b100ae004404f827902fe3ee409284b909622234971417f80be01847c7819f01b604dc09492e70f461dfc99080631f62007403c81db1ce231242578349037e05740b48f98824b02c4008809f04f2017c14682cd1f81048603c81db001d047e02f80611f1e036c204812120763ff402f80611f1e0ecc7e181ab00c63ec418c811f024a1d1421880751f3205f47bc4125895e41f2090c05f00c23e3c06d811f039616dc2d68fd51fae0484445805f00c23e3c0d6849500c63ec405d874506260c641d08fc28243017c0308f8f01b6047c0e580b11cfd047e031805f1f6201847c780b1003a07540e781d11fae0ecc2db81ad1f863f5418c849508621d147cc888711163ca40ae40df80be047c7ea80df000601847c780db00c63ec46e8833108120084008817f024604dc0908fa10b6616b47eb84950316063439081af0ce619c420081250472190c300883a835f12540ee806300be3ec405d8057003e4b8c94f87911d2a4a543c68fb904de09c41a486550ca63f4c7ed8b35035e3e641ae8fc283bb02ec02f801f00f201ec7dc8fd30caa09c20c6c06300be3ec405d80b100ae007c1dc81cf031a0dbc1bd8f7904de01d49518fb88317017c7ea85ad1fae12542d98dd106621024058805700420044383853d024a42041ff872108b20ee40e78167031a3de403a803b263505fe02f811f1faa037c2cf80611f1e102402b8021002222140c585ad1fae06b424a90090e0e1c1429e8fd9024a05fc20184591e2e234431381de8317017c08f80df0b3e145c0018fa102a6062c0c9c53d2011062e02f8dd1066210242a3817f0e0e15c409290810e41054e02f80611f1e067c06d80631f6202ec02b8153037e1e8c3d092e7258a058413083131f860ebc1cd834906aa0ea47cc415380be05bc7bc80b100be0074008816702d217c404f411f81be017c0308f8f000616dc7d08137023e017c7ec815311ba1c1446b86270c5a3cda0bfc8b70812017c010801111660ffc1ee8fc882a7017c25e8fd8823f017c06f85b71f42000c02f80611f1e04dc83c41138da2145206fc0030a2e017c0308f8f081202c42a481bb1de63f5406f8a071f41037e09b85a3118d000e05e80df0162102426a817f0006049406f811f00be1c1c0898fe51faa168c524412580be3f247ea840b1fb1044e001817f0a0a037c05881d303a206240b383bd074a092402f8fc11ef221247d740df800605fc08f80bb00c2017c02b801f0b3e037c0ee811306623f247d08f8f1f0216dc0c581ad1faa049424a840b1ef23f6403a803f08c2093c7e081df0f761a7c13c827d1fb63ee43298270824b2d4493f82990325037e092800302fe047c20480bb00be015c00f81dd02263f247c080df1fb21c1c0a98f79007e1634186892306fa093c0b3836f12a63f041378313001a3ee22c6c05f1f92054c7bc803f0662068c0d8857b0b721634390415380be0cc40d8857b02a616e42c1c5830e41037e02f83310812102c7ea80df1ef2160c0a9872081bf017c2058fd500c23e3c19881a3081202ec02b801f00ea00fc2c68721061a3d6c491837d0a7a059c1b7818312a609bc7cc83131f72037c0ed821d0f5e4a1c00783d50119163605e80bb0162017c02b801f09a21164339866b08e209c47e98fb909321eec13e827f1f82090c7d74583817a02c423f84d08a371be430b4113803a00442d8856f0ae6044c282c05f1f263e0a0eec05f003a004436f86dd022e36b20a9c30d031e0df2092c00300c6017c7d84003881202f4058806300c2001c0ee840d081e000c85390f1232a3ba48cc87071de604942db91490276054c39084d10492093c22c847f119646320a9c063124609242d4824f1136459c81682812319000e0ee8039081e047c00185050a3616c42db85830346054a1bec01d002204420a9c5b10b3e001c030801d0022054c7a890c9222a1c84186811102ce0f620a9c5b10b3e001c05d806102a638d483687210276163430c881907b24bb485d831302ce0e6c1b5837c8c330ebc28c90ba86fb02c4008809f1fe20184836813b06fa))) (q (q (ReplayFast.packedGroup 6 0x98474f91b91ffa062c2d68313238206b4093418588120c2409482490e0e049401a80f500c60184878918d01b6018403190f1110a015c033875925b206148c781ab0ffa12b424988b3119611dc8c9418580c2018c87883b303163ff418985ad024e06b48cb40f791ba221430e803501ea01843a587590eb61d8496c92c90f521d3c124818506261b9c38188750fee062c0c681d7049603dc88180db1d62170c30287391ca503de96481d7049622140308057063206bc30285c30b7a3ac40fd81fd01ba0a0407b90d31ffe05f444a41af9ca6125c1c287fc831b0184875917501b609820c5c0bb01620ecc1cd81cf068e0dbc7014185914a0ce445541698006037c007840902a60c24094870711ba18741e98063232a104c3e6887504921c0c8bf86e7181504a605d80b100c6015c0b4813901b622140c283b31ffa073c2d68167031610448ca91e90e9606b43ac921725b2011c3fe8313025216141cd814f118205648a0418b8272018c02b919923d647bc3a581ad180d06160b48063030a466445091d0830b018c20891951142473a0b4c0612222104488a4153801e037c2048153061205fa0a9c0df0006003c0a9870702d204e4804416980c23e54888415388120c22092c16902a6093c0924169877a1024127830902d205fe0bf840d081e47aa0bfd1d9082247720b4c0bb0162008400882e10ce619c42004161848617e20a9c24f077a3ff42d98153077a017c19880bb0162018400f8ffd039e16dc390836f06f609bc1218169082244448bf904d02c246b20b4c061222a46048d7904f02c304e413f889a82a70ef402f833102a6093c092814a82a702ec0588c5c829702c47fe81cf0b663102092c409036a047e7a88107881e3d02007c0df0006041c08f9151001e058414e815302963ab402f8331081202f4058841122ba0494267416181620044051815382c2052e1279160801f018486d80db00c6452407a8f43006a102402b80210022406c03a814b02a61da404684590486451c96081d70eb6003c95383d5020a455427e83fe82a703d47a181528297406c03090db00c6452407a8f43006a059c0b6814b1142454a0a5c01d02ba0d24752914d029609fc12191468297018c8a481db0296312208fc00300c2041c86d80db00c6452407a80df1e8600743a5875926024b641309153023e059c0b4901b02da3a940ae914d069239ba0b4c00301be041c08f816701ea3d0c03191490e961d843a780b10022027c13c885082c31044207915d08fa455208fc06121b6036c07a8f4300c645243a5875925b209848a9875b0f524a9c94380350812041427e811f22ba05848aa840f07ba0f5c8b0808d203609248a38eb100f62224239915a82c3008400883ff08b211f4046901a823f018c8a48409017602c40108011003e1034208915522c221ac1ff8403228e11642ed81d7011a07ec80d827904f6120404f914d04de39241b78194820f000c06f806300c204f408f810702d205840cf90f1222244040bf874b0ebe1e941d681c482c3037c001813d006a10240318061030a465488880db02c21d2a0c2c0df000604f401a817f043d05a60b4817f01be10440838003006a06340c2417f8b3e05fa0c2c061049e44520b4c107023e037c00180612222067c06d813d006a1024033816187b21d643ad859f25b24a9c41181050a2e13f42a14107823e037c001813d01620184008816702de05a40839111209a45040cf809f04f200740ae834900c2444403191950e964bb43ac91cf26023a9473591ac820f000c0b7816701be04f4058806300c2015c008840d0822041c8788fff220a4454050809f08ee09e4127910f220201ec249874b0eb21d843fe874f03660b2a083c01d02ce000c06f840d030a057c0b78161081202c40318011020e40b48c880a10906018c02f8331035e3ba43904107833e000c06d8167003a037c2068411030a05a40b7813d006a015c0c5904f049e40f43a5881925da1d643ad831b062e410496c8ea5104640d403c810702421ff427184370b8a0f120d7c021002215ac28783fe832715ac245418b82c2047c06f818b01620044050809f0ce600740af856b00be0cc423b89610e41062e05880110142027c339801d02be15ac02f8331081212140da8720830b05a40b3813d0162018c0308057002205b489790d3227a02840cf8477227e01ec249884682c3047c06f8003027a02c40308011031605840b38169030a1034208819302da44f4050809f08ee0a8489f912900f6124c41c90d2830b41340c2914082c3047c0b0859f01be000c01a8061035e063488841af81be000c09e81610316167c01a80610822064c033875f0f4a06fc0cf819d21a5064e0c29079209d062e08f871f02c216e438e80df000604f407a840900420074008808502de22541b7819124e2156c910818b081a06bc0c983fe835f05bc09e91d708ba3fb20c5c061035e44420b0c11f0316037c001813d006a02ec031806100ae019c3ac92d9008e07748ca9111228205840b48e7d10ca08d41898349074a0e6c8e741dd81be000c09e81dc8317037c001813d030a062c82681dd82fe231a0c5c00302de06140c5819f01be04f401a8063003a06340bf9195035e05741aa92ed239d06be0319195033e04f405d836f06ea4bb490b8af5239d06360cf83d88317000c03091111ffe) (ReplayFast.packedGroup 6 0x40dc18b800104f219c414a828f14b2409481f8d8d059a216c3e787ff172211a42ef83df20aa278c03584271ef50d4e18d829d050a0f14538831708b21c6c03a8079086224dc33a83d50f3212dc4818353206912de03b807502ea05dc08081b101ea283c258849f0b72292c2d285a720b112c621e845109d60f1c28a435380ee01d41a980bf04e209cc016845502b2404a1a9c43d08a200b41e68de504e90c6e14e8285078a1c6c18d8353019203142dc84af94961cc4544435394e20d4c18b84590e3601dc03d8ecf014a028c02589370cea0f543f88835082626941ec8a3b0aae35ac26c8515141d06fe3af87a50b4a06fa1ecc1590ac10d4e18b871b0e2a1c3c000807b00ea01e413c867108720a7c14c8a5922da46846c6885b059a1ffc3e7846917220f7c2ef806b13c646cc2138fba86370a7414283c514e20c5c22c807700f212bc05a843d08a2006418d83d906a6029a257ca71062e116403b80790862029405180170032115422880bf04e20d4e25689370cea26941ea82e70fe20d4a256c71d0e3610de0ac855f0daa48da218ca7106370c6c18b441380ee01e46d543d9816602d4138802d08a10f161428a71053a0a1418b831b08b20f1433a43d580f601d403c825b0fa61fe414384690c9e07cc1e985bb0b8217ec31d8a66878b01ec03c837d15060f1440487c50c9a193c33b85bb0b82299c37a86370c210f161be8a830af601ec03a846908ce0f1450783dd13c6150429c8a4b11b228ac39f8ef1137e0cec4c143c58a7e14f44f184b314950df63968a88863701ec03a867114b2363442d87ff08d20f8c1ef8a0f13c614ec29f8a4b0e6e2a0a142c29d06360a143978a7a863719a4336829d0636204c3e4872f07a90c6e14e83170cd201d403d8469050a12dc1d48467096a0df41e2831b0e6a28521bec317050a12dc1be83a887af1cbc39e89c8878b0f8c1e243d580ea01e449e8a6303ee0a1a1e2c07b00ea0f144ee84b507ba119c406881f0a1203fc46643c58a820f521bec285062e01ec03a853b0a7a0f1433483d50cda0f5c1ec84b507be119c406880f06f90f6639a89e887af18b431589e886fb179c0fb837c87ab1cd452f43c58e6a29d21d4c3170e3601ec03a8079148a19b4334892d148607dc14387c30f821f1c3ed882b0ffe11a41e983e314160ea428a80f5060d0ea603b807b09b213ac2ab8a3686ab072c4bd430d82b20752142c317050a01ec03c830d1b1a37bc49e867114c50c3618b807b00ea216c3ff8467096a11a439a84b7050a0c341aa89e914be29441f1853b14290d5603d807510b61ffc23384b508d212dc18d8a4313b60f8c29f8a0a8637150429e89dd07c62742186c671123624b42a08938850b01ec03a80790636193442e885b0f921ffc1868284863701d403c831b0d3a0a1218dc07b00ea1f1c3ff869b08cd0c5e18b866f13fa1cbc5024317862e29643978a62862f01d403c8317063627f43358a71126e36340fb8dbd10b90c6e33989fc862f0c6c18b83550cda19cc4fc89cd1b1a215c40f83a90e6a28021d4c53913de14fc4f68eed11690c5e03a807903ee0a1c3e187db062e0e1635982fe862f01e403a81f7050e1f043e28d8d0f86203c2f1862b070a1cf41a28316870b29d43358a0086ab0c6c48d891d0cd624cc6c68857103e0d541bec73512710d5629f891f0a722494776889c86370c6c1aa866d0cd624721aac31b0c5a1cd439d83550ce627e44f98a011b1a215c407899b0a7a27b21aac933127224b46c68857101e266c29e891e863718b403a807903ee0a1c3e187c1101e1f142f38d8d07c21cd439d831b0cd629d4506853d14890c6e4f689f30a7a280218bc9b90cd626ba14ec29d12b50c36353846686131cec4ad429d8e5e258a14bc36106ce0db43c042618da6185a11cc5c90cd217e211ac0c90149087e15e865b0d1907f61f18e8a83f318b431386311b11079e67c83df1a1d077e30f862d0c5633da0eeccf119de33b2078c0f10ab1017e02f80c316250756275855e836b174c01741b387460e841b49236835f196c75741ad83ce1df20d2c1a502762de43c5418d894a401a0c5c0e9261d061634480bf0d1505a613382a682c315e40cd41538ed21eac0fd41298dba1b642a541258aea145207bc6bf0d7214ba06fc4dd0a0102f63d7824a8177093c0b040b189aa018e2d8872080af149436b400f8b621352001c40902a606d400180df001e049401a805f066203d4030830902521c1c12480f70272444488090eb030a440c02b8fff017a02ec0be80dd21a5015e0308063027243c401a80b100ae01d4140814b02ce03ec0ea81f922261eac24a8ea682970a040eb884902d20e943b487ab252a07e410e82fd06260d1a05dc0610812017c19881b5061244440588057002202f40be80bb21a61e4c3c88077034e1d3c97184b109260b34887827908ee028a05ec0b10022073c0e8809f014216cc24192348177018402f8331017a02ec02b801f02ce05f48698077034e2d6c0a7814d21f215341a48e2704de443c13c829909264a241d2814a830b018403190f100be0cc412490eb03ae1c1c0da80b1004200441d9818b039e0c4c0b3821d0f5e4a1c0b48fff029617bc241840082d30a0404540f781be000c00781250812054c184812904921c1c01a80f500c205a4033875925b2061407b910101b6)) (q (ReplayFast.packedGroup 6 0x137492e4a67832a065c531c04b022d297e07f854894bb1bbc26d88e69287136c4a14a5981da04ca527c4a50879292e24f843c948b20ac2a94a43822e2832520ca0d009e066251dc2330c2d28ce91b8e1d06c1229607f88a4945f12942284a2b8b8e17ea50cc2e5063d285637d8616942721c43814a0f8fa62082506c195033203140514a0b89ba47fa503c017005a0ffa502c04904a5280636d85c71cb527f632085f68b0715e4337809b0b050fe62bc866f0032026c1fc87f0915f000c45749478006251a00dc07f0036279a134c01f03e209a406049f98b023bc24f9c07f004a256a4f8c6e10dce1b8c62649ed8c2e1844114868e93d3090c1df49e786c20d8c04089dc93c705544ad49dd85ee0be401749db80fe01f40cc47f18fe212324e8c2b104e1273e1e8802e939b000c4f349c9878e11424dcc1c7077d26ce37d822b0b8e18ec30949af828647fa3d9c5590f660d143d447b38ab226bc1a287b2935f1cbc39683451b01261e36d866f11c11bde37b82f106de0d7c1b081ad02aa261a4d2c2ff13371f644144951878e1152357c6af12a12666025809e8f9b23bc714457f8afe1f324c3c1310665260e37d85d30dad258e2c3857f1a9d256e91b8361057609c24a0c5871a9924f617280fb24b605da49cd2030e0524de07a88a69267173410185f8925b22ac745492b8ad213ac02a892380a2145248fc6c90c2d24761788366923722444ca490787c2266c448c8911095240e26d8d48812f15e404b48ff81fe140a470c70d179523761f18e0891b32d645c381231555235e044817891a303f455948cd8d721af430848cb84aa35fa460c2e50de21d1a45ec5c10cfe181245bc5ff0bf20fe46f148b38006273a455c8ef060d21ae37d886a914b30f477648a18db227ea44dc2e503ee0bfa44ac04d014d224e17282fe886f15b41b78436911f0f3457e4865860221943ef488d8b8219fc324488b83ee0224143488986d20bc41ca8360910f0c7442788a6910b23bc182486b8456185a433c20b054d219640085088bb30f3c2ec485d82020f8c284485b8286388242bc4f902b6157a423c49f08a120ee1f1924290731be430848238202377a40ec70d1b95204e37c861a8f170dcc3c547f1992e127c24747cd8b0235121fbc57507ee375a3e4c37313411f1e07181108f871f0c399872d197d1f0e66087391aed1f0667f8d9d0c4636423ddc7b90e5e1cb469f47b99a821cd46a147b78f521ecc397872d1b011ece3d48d830e6a36123d4c7310e761cdc6d347a38f462f843978be28f471cc439d8bfa8f331cdc39c872d19891e4e014802b04ee02fc64b47918056006408b478b85b20aba3c2c3cf192d1e06400884a8eff171c31d86108efb21c43ec87eb0ee70c0435a85028e972c8c64b46378c6e171c3a54769841617fa3a8c2d904160aba3a2c7451a711d2e37a86108e8b19f4698472790ae1f6c183469b8cf619fc699468b820203fc54f44f589ea1b5a344c4dd1ad619664178500825b13d40968dfa8ca71f6c419464f8d721c82326c807077d186630c8cb50e5e32c230cc7330e7a35022f8c6791a6d17a61c18c808ab317a439e873f0ab117a62f487310e5e330a2f4ccdb0e7633122e2c7b316a6334a2d9c3f9042a17f2118c2310e5e1cb46d04231846236922d4ce3f1c5e1ca472345a78b4e1cbc39a8a8c8b4f2a1c3968a808b4b1694397873d177516965fd87331771168e396873517f516865fe872f17f11636282872f0e6a2ff22c1c3f9091d15666c18733198515264c585088a8718b44cd450f88421852282cbfb0e5a2fe2274ceb71ed2168c7b144e383623c62267c61f1ec1003602e800c897b01e43db41af894e06ba25ccf1d1e2912de02e8ea6852f1b4c14b44ad895605fa02fc07d00bd05a63368168811f00f4047412180ba0482218c5711281101e38e840687b31b7427443d58c4233d21e2c03b19750ea609e886486ef15b41ec430d8ad20c321a9c5791e490c6e30f8e28862f15b474742cd80ee3a2214ac6691bd5084e1bb8212850b19643c0417585721dca000c29d00ee01ec03a8079050a00043368669126e29640fb82870f823d9420989a5052a05d481b90150ca60d7482b82cd208505d614a8001050a19a452c829d062e01d403d80790cda24dc0fb82870f8e1ffc23483df13c60f8c50787c11eca104c4d2882b0c8a116403b831b227245b40ba804d0af6029c2aa815914750c6e14a8001050a19a452c829d00ea01ec03c866d126e07dc14387c11eca104c4d280770ca609b4147918722560d748bb82cd8e4a2a2214ac001050a19a452c829d062e01d403d80790cda24dc0fb82870f8e1ffc23483df13c60f8c50784670f8220ac32280770caa0a5480682cd0af6156c2aa8a3a859b01d403c853b207216841d4429580021954142866914b20a7418b807500f601e4336893703ee0a1c3e387ff08d20f7c4f183e3141e1f047b28413134a20ac322871d00ee05d42bd85551476156c892923f051f013410c417580f601d418b8079126e0a1c3e387ff08ce1f047b28413134a1e6c415845900ee14ec1d48175095a28ec2d0855482eb01dc03a80791206029c0ba804d0b4645ba000c285053a0c5c22c807700f601d403c83c514e20c6c1a99053206e405400089370cea0f543f88413134a0d7482187271511000603a807900f6) (q (ReplayFast.packedGroup 6 0x7c521459787c218bc48d455389ba14062df85dc89f73a4406f434189c2492a0b0c3e31909037e06f83410d821ecc2b9836f0e1a2de417781610f7608c43d982690a6a13ec49484dd15ae0f84483878103ee2e7a27dcbf517f22f745b38bc082c30bc436082e30daa1ecc2b9836f0e1a33740e587210f7611e411887b3039615cc1b785bf09f620bc41488e70e8e1adc40d88050a0603d40b0819508fe050c782835488f30dbc0ac8b090ac50d061a08c808733004c08b89da86831ecc29b83450b8a0d143d982f105de0b8c30c84790a0213742a085530b2e0d041cc87331741165e26e81f70f020f841cc8cff0a871ccc65445018a0215042a18c950681150e0fb859707c23a2c42687e11136150a2cbcce90e66329a280c5410a0111e61b785730e1a268436a81591bce158c23c85ad032d154e26e85bf0aa62f545df8bab0de62d4a2a9c73d120e2ed22a1cc21156a0f8407f86ae8a0316fc5e98bdb174a2ef426d86f31086150a18bc4e10e8d07f633c860481bf07f43268231062e07f406f864d06de14042a985970d122dfc66f83e10f0207dc19f8bc68b2f0dbc18b80df03fa19343d9826910522cd22a9c7b30a6a07f2280c7b304d20dbc59a87c30d121ccc657431783fa037c32687b304d22e0c69d8d031a4210cc18b84ab18de14d467083df08c620344078e8b03ee0cfc5e743179a0634ec1348d21086631bc1aa85950a6a10f41fe8ce107be475a134c591062d037e0fe864d0462140466e82690f6616fc3dd80df098e24a426e8ad707c2241c3c08549973e07dc5fc40df8f6609a40e589e30ae60dbc1aa857b0a5214d47268a67148e050c06f8b8917ba2b642a48ce681bf13742a98833103e037c1f08d011846165c5e04a47948e0e5461e450199ba09a43dd89290dbe1ecc0e5836f13e6169c58c84c9098614045dc4b1989ba1ecc1b783550af6149429485351632050c2a98833103e037c1f08ad79a021cbc67e4929905235da3c0c78101bd193629b87b28a030e5c326835e86832db45b88b6716d107f63d9857306de0d046408cdd03962b5c49481fd1aae344c6d28d6f09b60f8c2c38501103620ac2a981431112314428f8ae883fb0dbc59a833f1486050c5f1868907c62e246a481fd17b92f8e6848d05178e239c2c385531066207c7768aca966b301c6bb4a438f6615cc1b78a4312b524a63d98341190233741b7857302b224a256bc3411902337468e8d431a76340c56b814302b234844738587086647fc41a87f91afe09545238c8c95af1ecc2b9836f1253256c19f8a4283fb136c0fb81fc86830d041188cdd003e13ec49488e715ae1cbc6ac4ad78b7e1ecc0e5857306de1bac2c387bb0e5e2e7c56b858d03ee2cd462a8a4711120e5412a8143077e154c1638c1b10692cd659a82e510661adc2a9880102862f8a56bc7b3039615cc1b7833515da147c62a4929803e20a63978d728f1315ec1aa84c70a8d13ee3d981cb0ae60dbc6ae8d431aee369c26d89071a02131c1aa857b15e2147c62c833511122ff40a184fb1dd9147e26d86f302461e2428f8143105206543f58928905f1bac3768c3286830d141a0465989c21e221a0c3410b8913ee417855286830d043d9861909ba13ec37a8541073219643998ca918ba333a32cccff18ba367227dc61909ba15343d9836f0db213ec0a1854107322b5c3998cb71952161c1f086590aa52b5e2df8ba119fe0f8428088210f960d0c2f28a3383ee2fea1ccc73d0e5e241c65543418732007c19d87b3068235c43978d6c8def02d42ce43418dee28cc61c8d4715ae0d045f08bda94671cbc6a584db120e150467446f79a3e1cbc691401f86de05641b08397003d0e6651986f70732007c1bb4a3394660dde1bb8c958e661cf46ba437799821cbc65e401f86de27cc3d9815912b6494c00f80c10882164c1bb4a3386de05645194c8d985a1e245694c8587c2337a640c7b306de15cc3868675134131be659873d1a7d31761f086231235239e26e84e11a39042e08588e69773132426180c094db29b48ff4afd95fa1452442cbb905fd1abe0fb88851d15174635785e2836b17440da45dd8dce1772624c5d3044a185a620d1fd0d670fa428a42b3901e1f6c18382ff01ea1acc1598514905b0954785426986de27cc0ac882d12b648dc0d68268987b06b4199420d8402083401748118c7a185a2cbc2e50dda2042134c36f02b248dc0f7802d0ada0c5c27885970ac609a4927845098170b1c1414c078d12346a473c20d06211776172874711ce177443782ff0bbe1c0a43cc2e510f11e263798788948b29143eb4be3925206524dcc9b901812f8617288a49797213c1804bbb827a3e423a9c4e10ea52ee64778e8a8f031e0474548919b5e118a0fec89103f92de633a8720933b03fc4ce4b6789ba241e316890693c70dbc01489e28137026c0b04b5387c2239a5a8c2e501fe0c0259ac2e50de62042591c14303290be617c895a963701444cf42b387a61792143c1f7050e0acc1834b198e1a3b0c4ad444388862772584c479032d2bf61fb83e913b92bd631682e5151b07dc4ab4a878fb21e1a53dcd6b14eb29b432443898aee05641c448cb8866118a2a4c3e101fe1522344c43307c6037c344882102861fe446592368a9307dc2a444fb8e1a256c91b8029005a13ec7634a43802e00a45214a7185ca) (ReplayFast.packedGroup 6 0x16e4123850b0a62290a5bfc1211b6a1a32521c0b501661bdc3488e570ac6048422686ab0801070e0cf813702de00ec52181c296fb067c5d7812696f7012490e4b7786f619b43c04b7581d204c25b5c045022d2d1e06581d293b319a44ec41218b8e2e2202dc05b00ba0c8205ec12101791aae2238cd68ba31aac2e84805900a2d1c5bf4b4f9e9601aa5a3c73516f92a8e02a8218900b0d145b5880516ee14dc5de4805976a2d1c5bd8b75067a2a8c5a780ff0de620145c04b7b97b214f45bd480585ca0d145518b6b02462f2c4024bd9868a1cfc5b54bb5976a0d0c5bf4bd381fa14225dec73f16f52ed619f873916d52eae368855f0ac60f3c51742ed8dbe0bb25d2c6b10a412e2631d85f896f301544ba4b7180fe034c9744b6d80b24d225b4c7b50fa92d9e06e819d029d292632d9352943f04f409d9066941319b432085c9041617e24ecc5c90cc107562b481d492ef07cc12941bb803a1cdc7a3801d037600742c08f70837b050c1694069837a384403449598aee49220ddc1bb2021007600e8a48918f04e409b8fa680c300dc7588c6a803b25dc00e800313b214e450f8123118d0076463801d0686256200ec2fd003a000c29f89d8803b256400e80111412045c07f806120d92d4e1b68db2966b19b46dc475186e61d4248dc57b12352c663378df682d30db40b44a478ace291a2a9c56d0aa512260708130842f105c10b448789121c6c24342dd85ba0b540604b09808a01c2582d26f24b20d4213bc2af055a0b5413b4afd80fa020c2464af580fe020c2b1432b86561b5a079c6c70d9203ca00dc36f00fe020405b8b3f00352ba606180a2957f15b455f4ad9827a04dc7c54ac58e662712561c60f0dad2b061ba81cb19252afe64480c089df13ac2779270956b066c0cb80e31d01258e029811690370bd493844f392c6206c6b043d189e60f42176c2ed1cbd293619786d68507095c1414a478b223882325ca4d0c95290e954810494331f8443b870293eb0fb4276851489eb1be427a49f380fe020491b4975810625d22a9c1570aa5278e27889f493b70ac415b8660935b0ac413749a584ae0d3201fc03f160926860f0827489f7352427d8d56933730fc0cb4975878e00ba494c4550b960f1c2fe491b8932318a483ce1900110f361e6844e8a031b54369850092070b0c34945b38ada13e40ab85b311cf28bc2b145b38ada16cc2af845102ae48ba44dc8e71206348243cc6fb10521b5a434c383180120a6179882890c7013c4314843864a1b5a417c52d0a4e1b5a414c2f5005d206e2c08d4885570aac5ef4817813a0912402c38714311f0e0eb8c688f13317c1c58c148f0315cc4d040e781ca039c36b47758cda1c2439046398dc220ba2d9c56d0ab9155e04a81968aa713e42af44798e5a328a0c3c37b0b9219b41338661030e11e40ac836305862cfa23cc9870b9219b413386610cca129c22783c7041617f2222c6db0cda0dec38485730e410aae5ec84e10aad061e33682ab030e1b6c34482670b9219b43328661094e11e42a986c901060dec04e85790b6625d422282ad13ba485478b86390be6135424742ab8db615b44fd418784ce172433686650cc2129c04186db089e0084133837b0cda11e43aa836301821c2416a82ab030e1c823aac39701811a2633687090ae648d22a9c08306f60d941af8159072e03040108987089d11e61bd809505ba0aaa1fbc3f70e7a1ccc57743f7957a1cbc560439980460e6218bc4710e410b8e37c8612841b2b0c3978ac48217338c3978ce481bf2afc39e8aec803f1ecc2b9836f0e1a037c36e87210cea154c19c87b30ae6037c2a981cb0e1a1b741b78721041a14c400f810b0b461c0411885bf0e5a205c93482e30e6a315a171c1f70dce21e439a84e11ab508362758478803f1c343d9857301be1b741b785530e421a2433a83390f6614f4298853b0ae6273400f82e307ee083407a83171ade31446d28d5715d21bb41a0899b06010c5e3aa8775105e2b5c3978b9f0b7e2a34180862d0fae0c5c6ac47758eea340200fc7b30a7a14c400f8781173635bc6288da51aae2ba40fb86ed05ca26941a047818a7614f43aa85bf0a7a14c429d8ad70eea20bc3978c551ab22bb4172834109c221a23bacba31b4e2bd462c47559ae62e2461d8af519cd1a2606f810b0d111ade37984e10866161c3aa83408d131ecc221c53d0b190fde36a83f702b2110a302c6e10dca356a2eec6e10dce315a2e2c6210c562fb22cbc7b306de13ac0ac895b005a15cc18687750ac5110e36a88f90886158a2a9c0df0f6614f466e450187a22772188c5bf0c91083636a836f13b62bf2085c33f021508063118d9a8217037c10682ef06de043c18889e313e61ecc36e85730e1a1c8433a810b040214ec0018739135913ee2198d04841b037c1b787b30dba15cc38687210cea0dbc177810f0622278c4f987b30ae614ec29e810b139a08061008c410419037e27d80df0e0208c21a0c587068113ee06f87350e5a13ec280833918ad140606f87010f761cd439687b309f6072c2b9836f0e1a154c36a86c105de1c845fd86750a0211e426e8d748aa7037c38087bb0e6a1cb427d85970b8a2fec2a98d748b2f037c38087bb0e6a1cb43d984fb0ae60dbc38683710cea007c6ba84dd0bba14d42cb8cfe8bbb2bbc0e585731ab61e2428f45c582b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21247d7821904f20d9441b851c909302047dc81db00fe3e6403e8f79016e09fc7308837069214722ccc023067a04bc7c7834301023ee4057807d046e08cc7e082a51f5e09ec48989310246177c4938fc90a6e21240e98fa08b03234c2cc85809093008c009813724f23e022ccc02310921664011861f13ca0cf409788db130a3e3c0918539145916664ef8539067a233c0978a250b3225f2424c6230c4e296a2ccc1231f1d160653085658c3e2a120dcca9114c20cc405c8083004e004c03f8a530aca06e42cc856b11f2280c2028a1707c63f222b2c07f1f32020c7eb88490b0228f451884f10ac9289e2b08849147927867ed86031f61234e5358a5711a627843168a6891a7008c29c88d30262289c7c78123067a25fa45bc66f116d2c6633785f6822715d41fa811316310b761bd82dc973b11042c9855c971302040418b108143099c1b68169055a031c05045cd8b9a081458c4b6396c62f3a4e4c6d90dba1b7c5fc89c91a7d2af639a8abc96ff1b6436e854696fb1cb45fd45c58b8a2f943128be696cf186c3214b6387c62f1a111c1d7044526e63978d2485bb0b744dc483d88e6032441e4ab3955e1cbc5594b378e6a2aba587c6d90f6d2c0623b840495d31b6c36c86dd14852b663128ade959b2c9c07f8b00948734b469f861f1a69287e36d86dd143e28fe312862b1a51287e36d86dd13fb34ac3108d32939303fc5764939802e28fa482c04b014d236610586710bf107f631381fc8803101429d840090a31c6c38e8196900b1b7438585690e41010e0218ae88ffb013470b44dba486136c930434d87160ba41a647d189c22ffa3d3c4a926191e8614092950f9e21423cfc66f0bfd1a0e239804b1c2d19462bb851488bf19a44fe43e599a2319c1c58c18878700e41e1845f07ca01aa2f4c27f08be201227ec3df0bc1117665b85e91ab510b68f291930c06479a1d7c3af1fe110663478b0f0d210ebe1d7908e82a7298449d81f712bd00f601e828102a6023a010c51300410f060e087a50fa10e46014811084bf1cb457141c38e5a097a0b2c72d0e6a2d0a020c0e7022100ee1ba8196804310640208021010a2b0401d84fd0b3e0e940e186510a7a14c434185ab1f1e2dd409a8f99033a07043d087a70f3e4b14943816516ce02342a6845907820c4c03a832908ba3f747e2842d0721117622e8fd287231ff41c8872d12091a0e20c804109fa167c1d281c30ca23e3c29881b10ade16e42858419008200842cf83a50ca214f45ba82170d0606740e087a1258a2d9c424cfd70a9e3f4a341c0410a622dd47cc86518b3e0e9420c803b004204f40e2cee50389106629880210ca200cc341841900ba0332341c19d033e41fc5ba906c8ca301047c043c1894a31e2034c19f027601a2010c8490042144c29883c102d605bc1d2859f0b56194484181a310a61a0c82f4853865204d2328c16f16ea19440d1819f20e519460b78b7500660e94328906c9093144c020816f1f0120fe97082ca907b127c26843c18a62167c020851307822dd40b783a5217606847c0906d0d0700cc328c13b1dd50f1624f89c88043010428985310a7a00841e2843f95e21cbc57643c582d605bc83f8b751f02033609d906c804301040b781b10ade144c21f85310b720e9436e872d004227ec91a83c102de059c042859f16ea4ad40ae855b01b2122c7c0816f0ca241c406683130789194683690c30276117456643c182de0ebe0b5907e80431cb40d8816f02d6010429880210dce1b9419c8c34804315bc289853b0b721cd467f83af004241fa1d7c3d307ea19ac6c883af1b45008638e8167010a0f04338802102ba11d600a865087832e840448d18875f16fc31789390bc1097e39a8aee81af2d2c1a88b62804301fc338867304be1004010802b01ad097e03f8011002a035e0af859305ba035c3aa83be819b3cf45be90708187287c56c8f7e817b015401783ed15450106298804100bb0ce409a404196f6033c0618513158203341d2859f09fa08f41288247008202f402e90b70386440202ec25f075e0174865816f03862124877405d80ba0f040b781c3109243aa1e0d09d218a125c34143afa14e070c878425f833e0ebc12f869f0c2a41b4741816f166d097e0cf90ed04be41c21d7c19f21de41dc12fc16f109102f630a903d205a3ffc7f8904d209e414409b869f0c062b92020c1b10ade2dec06780490a76091c19c823d0186144c56085310b72033405a80b3074a167c36e84fd266611d452183af0e421bdc6b4855b054a20fc12f883f0f2a395c30086450cd210041e088d900823fdc812901f204e40740cf807b1079010602088531ff640c481580db03b202f2429c853206923667f58fe710a63fa241fc66b1cad097e05983a306920e9412f43c591b202246158acd0246341a12fc7951cae18043228b7f02de070c1e2825f109243da1e2d0e7107e43a20e1c0db0385097e0ec827f04be2e741e24b7f80ea2e245d78b7f10a609fc99290a4975f42cc22e90b097132e2484c90ab050220125c4c07516fe09fc4024b7fa0c6425c850909f033e20f60ed84931079290e024824704a20efc38e836916fe4ad40ae855b03261946015840088eb06c42b78b7b019e02cc05a85b92666144c2858531148602d42b786dd0e3a1bdc2b184750ca212c2521c1b10ade2dec06780490a76) (ReplayFast.packedGroup 6 0x3c80142238446235601b889e91a717242fe4843826204bc293852d1085233e06a88ce843b0c6410e48d18cae0f2e64b84510ad6157a093c0370796049a306c60d15850bd617a80ed1499233e15b933091770c6451448b188da1342456c56f0a2922a63a782ce913f4aac035489980f24a7a110d2ab044121a61e48e66909f03a4726475180f22b6a1e2c46d078907ae0f582d28deb0e9c0d083c08c131824780469386f602540cd43318b7e0cc21f2c3e519320e04626468d87ca0e1c1c18c088d17394413f8de88c6f18dc13f827b1ff518de7fb827d21d1180e26f8ad48bf317e43018af701fe2bca301c0fb01fa2d222fccaa51526040455045e980aa10122c0c04f0db61b741e38b008acb3ba43018f548a3b16dc2a544df8d162344581446989ba376c2a84431819e2c22216c38710d10ffe6178c7f070232d21b8c37106ea04521d7c5c11e190e6e337839a86d7137407e85028037006c39a836a873715d41fa8afc86d7006c3968a8a869f19c43a84331886629d42a8420f84fe09f484d420986d227ca08cc467081611a2057c673241d006e00d8343015d02de36486d30c2102be00d833706d602bc104851c815f26244d480b7015e01cc49d84df138a0e0454282e1059246e200dc119003617a2066c08908d5006e1a2807d0046004c03f80cd00360d3c0c8836f01ea045c19e8533041e1ccc4c6896511c628d44d582e907020d44109c6f302463b72107c945115a25ac4c889cb05ce0d4442786ed07160c7c29981231369006e1a2801a804f1384460401b804e004c05781d3003614dc29e92fb0a8210c41ff81531162264c4a589d31e5a275a0a9c61d02fd03361a280af039e004c0118111017202dc05780cd1176054c2998a1082a701f403f8f2302da2262066c0130046044403e807f02da004c0118111067a2264011812f019a423a08cc20f067a054c08c842d171229dc49d839b138a084c1988a6b02a62e2453b8119041e02e4040807f123a240c548867f238a0b24542439b82a60464216893b171229dc107807f1112084e4d48257066229ac0a98b8914ee02e405b80810d1a084c54241198662083c0a98b89017202dc040807f02320cec44482d914ee29ac4d4868d150a24ec12b82138cf246c208cc331041e054c30e833d14d62e2453b80b9016e02bc03e80230026020403f868d05c22a14109867111b20e6c10586270cf2257c4d482ad0bfe27ac38f837b07de0fc45d589090232285c51e8101028e42121cdc08100fe0bc41b24331841e054c30e85c710d5083e0a9861d041e0e6c2e388d90aca0ebc2e38b89017202dc040807f066216022b2c0730b8e23641d7c0b7015e0b821cdc0af016e0e6c10782e1041e09342b2439b82a619c4107824d171202dc03e808100fe18743a888d90da60d941cd86370bf226da107c20f075e0d142f4ca850e5e2a421d7c0b7074105b60b683ae8acb18dc1a28a6a866306cc14bc6c913d906e60dc82971ee609ec7bb429784fa09fc7d5420f82a6187410785650bd20a5c19889a8852f2e24040807f06c60a5c38e8233202d17a631b8a6a8acb054c10785650d2617a431b89b68d27054c1078b890bd217e431bc0b702a62e2405c8693004a08bc4f045f9816e02e43498a6914de25fc532867b070e3f1a2f4cb89017202dc34786368663020403f8fb906623e62107c6f50bd217e4399898d041e10b449f420f87022e2453e807d0102095c8fd9033233a1fbc14087db22d2224c10789648bf310b42f4861d0bf2245c4d382c90bf2259c60180af00fa004c040824700e214e44548997024643a487b827f1ff517a630e85f90aca17a44c845f9810201fc1b383630da61c7412385f88bd315945c489bb12d610b448c825713823bdc2f44849847a185a2f4c0810d4646722b2c58100e510b603e808111a9054e0a9889f085a29842f4856514d517a6126842d0c3a17a4542807d0102212412382a49093262403e8081127621244d48073138a0e04164919d048e12e2424c36b0b020d1a2f4c0b7010201fc0d9823d04c1137e05b8073073509863648260852f1854040807f06ce0a5c48f442d8e0a18741a280b9016e02bc03e80230026020403f824d048e0d0c11e82a500e2137c20c85410a7e108c20e8b4716d6064445d842d109229ba216c08300fa121c040861d085a233c74290a121663fcc2f490c0913f0cf444f48cf93ee187c4ff489f8c3a2984542861f14d61bec11584de90931ccc4db44df817202dc26f48378a26100a37aca910b322b122c0c08100fe16022ccc08100fe0ce4039858186d20d8a28ec9c50e7a2a121b5c08100fe0dac70641b99eea3ea41408fb482a718742c0851d02a61c6c37a4153909220dc57a8a3d00fe3e640408fb9017206e42ce86f902a626a444f833186963f0a0a9c07d01020cc436982ef0c2e08cc11b8faf054a054a198cdd10662020403f86d7246e173c38e8598906f02dc040807f0d8e1b4436a8617119e01fc7cc80811f723f0c1b38836919f0c9c0d9489f816e26a41cf814711462422424c07f1f32020c5134837869626a237ac95d0b3329dc0408fb901063f4c3238fdb017202dc59c451d8dea02047dc807d0c3a0d141a1833d0a3a08dc11985991f820a947d7827b113d1476300807f1f3202047dc80b7002600947d8861703b64c7c36987af2642)) (q (ReplayFast.packedGroup 6 0x6523e4c6730f91262e0fb81011316499a4eac085090d2736339809d055926f6075930e92db029c4b7804b0a29251e053896f009a07a2459c1f7099d0586670816119e10e4e001839286e31c741b84437800610dc6f3826509f122be014826524e11cfe06a8b1483fb17040fe45a785ca0c0a2abc0890511000e2d38345000506ee2b48e06803b153422740038006155c4de8a81115e273419e834312da251c17281bb1166229439f89d50a6e0072540c9bd0aae1cf439f801d0a822a024e3c84513292086410861f0b7a3bfa2d6c5ad12d126f639c8556837714f429981ba8aaf26f439789c6838f071c2ab426d8daa13e41369236953733ac3168d80895b47ac2568fd895270ba41738ba6952332843168c70950b02247f849659036259493848eb95221cbc4758a84952323ac5484a8b968a2cb42c38b2a8dc31b943704a87a3fa145253ecd930e5e363a53ad10f0932444a0a8d2c502a129be39687351a3126de38586d709f313e427b802e922324444db900108c24462536c4970926479a535c7331ab528962e48a250d1d2246448800884bb144c08a41db83b60972534c76f0cc121561b6826710a925964b28366940f3d2c65647838f06281c58b4941928235f2532cded0e0523c636e88f094c30da41af45d58baa11343334a5b92a22a6c0808aae94af2d143978b4094a735643978d5c841f083c7f84a4da36a416c13e91c69053367c6d3861f1b250cae414832a949340b48c6827d23111bf65ca8b9f0c3e2e3a033c035027a019a33fc67f0df928f6252927300563862258c95f096113f631185bd09f928d650c83509463023c9779316945b10b46394603894e113a26fc4df0c062ca407d8bd0944f008c0884a258d0e326a3c1c783140f281c58e838b160d287e3cd926e885f10bc9334a0386e6280c66e4a17942e2b3407e80fb179d285e5698a9d02022ac2508c94b15d9281e1c183811619280e29b83730ab127fe84a88c721c527de0a1934093db08f419946e18dce1b8461a49eb8c721bcc62c49e789e635da2d9c0290b65007e2ed801e93cb104463247698ce61da24f1c0d517311ace2ba86b293bf159c5ce445f8b92117a4ebc70916ed274e50f8ae8939f00cc03549cb894e29224e2c571159d270e2b48dce938319a45b7499b8e121b0c3658617030909de1b982768b6700542d946eb8e26266a1a0c6eb0681260e38589e285e70bcc4c149bb86d2279a4d8c05124d522c624f88b093570af432d8d9491a7043408481b491570ba446f487381ea2c8a3b4c3ef0c821da2433c641137521665f9872f17ed2076339881c90770f8c41d8eff104120de338837305b2219a3cacd75028e2d0a33fc7951b3619fc6d047958cf619f46cb46fd9b3e369c33c8da48deb2afc22580c08d1f199432f82bd0d2118de28989b48b37014c41b4525935618dc7fc4337866e0452247c0b501661a4434787090c19074e06881d28643048c19043d980a6144c9208116860b0b9c182431b91560c6a1e6c2bf045d0e162198a6d0c910bb633588e083d319a4469419387162d920c6c1f7108a1f641c285e281e308ac307860d03d20bea02bc6f524d9004602b86dd0e2a1b7c17689c10586270c4d8801106ea066c071807f095203c40c983cd031a258c24643cd8db61b7438a86df177214d44da848e832701fc2cd86f71772156c0c940f180ae1c5417689c1138600441ba819b058626c425483cd01e2063459c83391ad10f3616183238dee056494740f18dba1c5436f80e3058612a42c8927106ba2ce43c8844e80af0bb44e082c3138626c4008837503364ca425480f1074605641ad859d0f2a1be442c805681e30bb44e082c3138626c4008837503364ca41ca80f10f2a1bec42c83230dad0e7e38087b685e3043428989ce85db00441a285a6845b16740ac83a280230b0c4e189b1095221cc1cf836f02b205540cd859d265a08b40088531066e045a116c795138221cc25482c3138626c41cf81590b3a1bf438682f1045a1c5442c86d713860b0c4d8839f02b212a4292859c845b0b0c4e189b1073e05649968873095216741b7819b06ba055438682f100fe1e9c2e783d90cca0bb45dc848f00a625d4116899303e10bb61e6844f05da1e424d8c197007626c24e1c56d0ae64cb24e0c2c309522c4c73a807f167e00ec451856d265926ee1f7879e936f244488349b580a61e4420149ab810a18dc873828121ed269e05981ce932f00a40168a07116e100a4c9c30f1d01264672b8614818b0314052498d87020e2c6554989893e113a4c2c197009606524bfc051009a06620afc0e302bd04fe07d813f150e229a4bec665055a129c71341f989e636120eec1dd03f2080431786291b0d08060fc8d8f0bb607e4100496b9ba617ea4b3c66d04ce0db4156496593860d7a4afc02b003204424a8c95101fa03fc57f4951964a03ec5e6494b968203ec5fc4945898e486a40dc2f1103524fe36d8f6a924f173c2e48642923f19cc26848918e121e9c7ab47d1886622443e8491d820210bc284437986f2370a1a6c2570699246633682670cc9245e2238b8c9227032404f490986de1c3436e8c4a902f19cc40b41218ce2082c090490388ee25421eac375077d077e2398e170032211a0eec1dd07aa077c67e48f9830a1a44253866491c711cc05248db80721034035400f89a2) (ReplayFast.packedGroup 6 0x35725fac5330f6d2fce5c7862d173d2fb639d8c9097cb1be40da861a8ebb1c34343875d176a4c7254bca9707162a7a4ffc9ff027a04ec83a4a7b8866170453d4be3881a46ea201c02b08052f7e8ab8fcf0276442a463c8c71f2d07360e6842c97bb173462a4b99a20a2e647c74bd99a0a346c2c38d0897a34cdc5d14bcf8ade48d256dc4d109462b3c05c8ada91f323e43304bcd857a09ba5e5c46f108d12b62568fb0977b49ec2684bbb976a18525dcc1530d092ed616183a2895b4654206919082a7054c2564ba79f6e3f443238fca973310348884ad1a3ee46dc32391f4958b1cbc68d4abd9ab235cc2c38da6954b0fd426647a183ae1e841254a458cde23c22e6c72f18b115d606984d289af1c2c522411382260e6c1fa85750cde27d43f8804d150e173404f80b50192325c26b4a5f89d6239c1e3856294b7397c0da8878948f171c31d8b18855b020403e82ac948b19c436d8f3093d71c2c79849a787ea06ea473c4eb11ce075239cc739157925d608681091589205e1a98975102d254652d895115a1265e29a8e969243269c5524437924210da176c57905d9071e1b981c68dcb1b944f548d1804a265a45bc6d111a10dc638983708e230fac45b45b3805616ca375c7110dd50fae2e583ea8d6713b435941a98e261c3c15781a905590bc628682f092fb25f4330414b8066052a4cbc017132d23461e788d0945710447a840a18cda02820fec6ef03f925ae31d8b94928318ec5154865871622aa424c63d109210a23cac1cb0ae62b04071803a8e6f0b9446f41f1844a07c2346c157148d0a6e14d8e3c821f3a4419f85a3073e043c29d868c84cb356c2708d7483e309940f8468d8e6a043c1cf8535145e18a63968c571a82356c5f08aee8bcb310c6958adf17c235422cbca450c4236422bfc6e50dce30c2258c01b0c3a1b1c6248a8087cb0b9460643798afe2502181c68d07c90be607d8b0485df13745ff415b82b60be214bc6b10bc9081e0808864821f3a5c3148631148a043c74b41bd828605da087c10f02421cda08cc67311e1043e7488a5f073e15bc36e801b173206f41b489fb0cea04640e5829705de043c1bc89f5032a05541034297945e297c318839f173206f408c8b9d0dba15bc4fd86750a62171c30e830310b22f145578bfb17aa0a5c35b8bda8607297c1cf81bd17321b742b789fb0cea14c408c81cb0b8e0da451786310bba1c0430e82e50e5a08c45778d191ab60a5c0918d750866138418189f5032a066c22a8c8b1daa43745dd906e86070c0c3eb88270a410a5e18685970b260a5a181c0f5021a0c0c0f9896a82332e6452f839f067e18c45178701173a1cb42c6823116862bbc68c8ba1118a02243ee893d0fa6050c25881191ae906f619f86310e5a2fec30e8a5f0c620e7c5cc87950c5e33545d385310e5a072c1ba856f19462bbc6ad81bd06fe0f544f482df14563b3c5d8c51315812ebe0638bab87461a1a5d3c631145e2e763968c568f2b0cfc52f8631073e2e6451787010e5a163462b8b43174234640448aef127a050c258879519452e6630e8a5f0e6e2e562e38b708e6f18c43178cd488171cdc3968d82869b21645a58bb1069a2fea0a9c1531f92102c7ea411988660462258c56f09d607542b185930961297e5a48e91067e297a5bcc1151fe1297e74b8b9503e62de42e387010c3a18c42c6872d1732297c5774b9987a60f7458c8d18972b3a5c5bc86310c3a28ac1e98a2f0e0216343968c5705ca219407f8aee96f31cb45bc8cf30c6236425bcc62b0c5e33fa4b5c01b0c3a144c084896a9037206c19943eb87d62c625bbc04d00a2066a193c32704a52ca61f68b2896e30fd458c4b6f8e0214ec3db4b65885622325a4c7010f752d1e2b99248967f19c491a4b3984563c1a596c211040600ba594c5c707f62c1a1ddc3bb0b712c961fd8ac4964749540734b1d8ace1c8258bc015014525064a08d5e962b03fc5f54b13930a028c01d4b0d94960022583c6dd150221e2581c55d0e2e1b5a502c05514092c0602a8428948b1cb46ce4a2f86723a420b1c0e302c528b6522835093bf1cd466a44498b2615744ef83550892112c42345ad8b5a0c32174c8ab0fca1fb49a0402182e600840bb41bd85d2048c46f8edf0fca03d40de498d86f602742bc81968d0f072c1ea46859d2e2b5a216c6850d0e03021c0c38118220e044c68c5a870328b41c0842d184912c62588a2e95ef02240a3893c95eb3b1c13a49598dba2562522c14714892bce4af884695d302cc63641cf816a073a56dc3930ccd2b56938803a939b0dec4e64a9995322a8406080c919250a7e76a829f04a52b4e16f845684db07340604003800609b2543c003150d26de00189b689f3000c27c49b1800626c24ddc00313750cae001832a91a7000c46946f580061bd2178c00305e125ae001896a932f000c4cb4a9980062a620dac00303692b3e00192ea90d3000c4344acd80062de2467c003119d0b7600182dc90f3000c43c4ac58006374a22bc00308ad02f600180bc9587000c5b84501800614024bac00312e91d560018754957f000c5dc49dd8006277245bc003116d201e00188069563000c73a4aa58006358a550c0031b8d2a760018b12840f000c10340c180060302265c003099500be001802e9503000c8fe42ed903a0bb400f48dd91ba284a0dec7ed037a))) (q (q (ReplayFast.packedGroup 6 0x43436885cf124e0f3450288ac8bab17542f3c53b11b917560e188a30e02175416f82d70bce03042eb844b0a8d18a62758aae8bcf228c37a85d7930224da2eac1c311461a1c15484c10746237405982bb058624dc4d7855b15f217540ab8667021a175c01744c185522ef41aa440b908a1f647888c53112621620e1ce9106861c042f381c30c5618bc087840b1d2e1edc1b982790cd61c241d284590b3e15c44b784c70e4204544a88e3b05b238ac1688b690981102e31481c30c56102a314c1c30c5e27fc0e1862b0e5a2d0c3148bfb174235d44c58d408c53043c31585e71c2618a45fd45d183ee17422f3c34314de1c043db884d133e179c315857f03e61c043968c5711261f7c400885d0efa1eea4cfc5e70c562cc22f3c5e71d2121e6028899f0221179e39685a30bce0e7a1f2c2e707c9179e553857f03e61c042f3484d8e5a21343158b42909b21e442649979432224a43cc57f03e621e417286e714320bfa43cc7351615213639a8afe8a0f0f8c28345e58b9e21e22bfce91073e0ce42bf44fd89fa284a2bfc3430afe17944cb877d8c5e27fa2f2c77d04ca2b2442687350bc92b262bf877d144b18ac314862b16f91df63be899784ca277a3bec57f0c5e265a2bfc2650efa14c41a18ac90e6a15fc50c8a2495931df4553c73506862a9c4b78b310bba1c0c43888450fb22b9c4ca8ac90a762b7a564cac9184e231458f4ae795ce2cec4628c4e96630d0c5be4aa78bba2df450987d9031a2a9a56fc3df1d2d297e1a185a2944b2b7c5988be7118a310a473c0cf09a11df6132834311ba1df245bc07116f601140dd426d8b3209b41df41f183fe07c238fc56914bd1b962b488e68a2f19a451244a78a2e1b921b8c4a7116d0bc638f83708547042417840f1868603c214fc2a3053d220e1a1888296071c2c5814a25817e289227ec84509f92b56422872d09fb13f40c68ad489fb2f245f884fd17852b565cb8ad516e52cce3ec88c4962714c42ce4ad589fa2e023bec72d0efa34ba482c9951fc63662426c73517cd179e3dd82fd07c6179c42687e112092abe451857308920302520cd6910a1237639a85dd11b925be36e896e941719b41338b35085a23e24b7c7090cda2f3a482c4df060d1bde4b78235018a241405281bb0ded1df6599877d17d526be49b8755130125d616183be917b346468888bd1a19112e2c9844b138509961328e908ca31b444ba865090374a4c40d4981a4e22c5c26b4937839615cc1ba8b1292531bec31d8b388def15bc2dc85310ded135e0e585730f2a2b521dcc3b90e4111161ba89ea84cb0ce4132873517390d360aa8a4084cb1c043db89670ae61b6c1328671069a11147488929246a27ec0048bb508f30b64340444584ca11144b3434d89ae099639a834d12ce11e45a58e9103960dd461286e70e0621c41a189370e5a20c43ec85731b4635d468c88a701ea14c40ca8265135d24de5ed8bc517f6216455786b70a622f521a6c47916963094373870310e21cd44b385b31d2204bc298898103961fb43ec8343069a282c49b8af989d619445aa8ac0941724dc4b4434d8ae60d345578bd50a7605644b4838902462efc4288a5f0d06010c5cc447992ce2d2c74881cb184a1b9c381887110621fac2b984790e6a3a441ba870116921cb41188a6f141635d223ccc2506861b9c3818b4b12ce3a441ba81cb15f215cc43887350fda0d343f687d9114e03d40ca814308f24d046d58da304ae2e825aacecf01662eba5a5c66912ce1b6c3848b471d21135e4b3837b09ad2be63d981cb0ae60dd42d9815914cd282e505887324cd26060e583750db62d1c58e86cb125217f400486eb24fa3b3a3bec10113021df4381497d828e359a4b3cc2503870d0c39a85dd0e021cb42c68b4318ae1c0c43887d9118a070a0ebc36d04ce25f2050c0a1009e259a01ec1d700792a9e5a58af916aa231455349d188420d521afc9d107620d7a46ec72d11b9309630e8239021d30862b3855e91bb1cd46a088dd14dd306e4ec829504de02fc63c41db8f1a4c8c0ed4c198ad60902506d22d18c125fe4bf8a0c8537013414d49a78e7635ea089c9a7022530562b789f498232e140448d04880f111c20349898c3a27040874699898e2622141c69905052f8e8df8be31f813036931892e82c30ffc0b0453f8a7e345a593cb831a0602245934c099e7a3d72242c53b03b9030e06190891f3a04e486b409f8fe2012c489809f090a02d43c24c05841e4262578c4a90b7127fe29d8e968c4b19ac312415f82be256a4fecfa122aa10348ae49a999f6337c2198ce683e3174c0f8493b844a094a0dcc525027206e249ac0630b5611c42ae48c79aba2bc40918c588e8b27fc4638f868d37322c49a81d486870cfc1a1444d82b215b427b844d0ac50e8605f83a08be317c434d874488c341148ea846123950d0e1a18cdc8be335042f88d3c8f1334fc33d8d4287ff24ec4d48d2c870f27f469f438387fe1e241c183871809301e3358b8d179a197a4d4c3dd07c2342a49dc3df07c2340a414c93b04ae26a22cbc5971051300e263866b24352bb630f8aec98031cf43998cfe97ff048c6ac42c58e120b1258ec70b1639189638488f08b2f165c312862b1b152fde6478d6493cf10b430a48118da61b24408457d8caa48da29fc3e31a7d13ce29f87b683f313cc0fc89e70afa) (ReplayFast.packedGroup 6 0xd0c090820b0ed20bac11c88d90f3e1b9c2dd83d3048a0d4c501836d022a090419e8185073a0e044a890bb060611741c186ef09b6297486583e50e522fea1c0c39d068604541da83c121760c0c3138380876b04541e0839d219e0ed485e867d0cf217c43c18859123a327a1dac39d060642f2120c6e704810d4e36d8671040a082c175879f048a1cdc2ac424586e60b6412242eb8ed2081431f835306e61cdc17543538c7e3372175ca450a950aae26c8563113509163908481055d09065018546840b19c436687090d861b2c367870b0e26048410588d9030a17f410280091206093c157420588f20baa0d4c6db013a06a437580ae835315e41bd86db058a1ecc0d4802d005600642db881683530d0c3d9809d06f619c436d81a9098616d41da89068353082c1028029013a1b6c1bd81a90481081604e8671048a1ecc2c1857908de21cc220835307ea0dec102922f05562734457819890e70dec33886db13d63332437c0fb118a06dc2cd485d8fb623122edc6db0bb521366cf872f1b3517f636d85fd0e1e1b5a422ca39033e285a41ac18505821dbc47c48318de21ba462c47eb8a26258a226c44d17d1083e0dc820f18090e4600b83908a87439409e9076885b1c045178103068d017e8b0915d08223e82008c05f0021035e62a80d71885099e2e7822b0859049e4678af081b7036c09341d78a861a120c3c4e10b0e30da050c6710b92061c13381e903ae245c050454399fe0d142a1464b8fb21fac18086b511fd085612b864b06a1081610a8205005d20a63968bb307162eb20c9c19316ad03be36b922d01de2b32407ca971529122e0cd819701c62daa237c07d0106122a1bcc46f06f23552405c1e106860862329c67b18b117862df91ff070a20cc41a880f0fa6178434b88ca8a2f2c4428b8ea0860b04040a383050ca635aa3ccc1f70f311fde0fb8b5c8e6f1b6c39b479986862eb2237c37917ed0c5e23783168efb10447e14403802a100a39bc66f24011c7e8488fa30272437a348c4a30d211b9e1fa879e8bab19a42ea416582ca295a359c029002a0862333c82914ed193e00d807d010246bc827827f230118be1bf80088c4b1b6c12045e789461a3a2f2cac51a2d176e3848669168d17562e488f88ba32c9432845ad84322a8c49142418af209022cdd25902f1083e7f8820f050242aa2becafb01f62aa2169c14705a514be652872f194113f629a8d5889832adc3978aba894b1cbc5f6448f92be1aca235cb8b155206dc57d442d885a186a226cbf90c3e2fba205c7090bc90f0639784de85db137c397895085771f643f681e683e302741bd85791c6e0aec0cb41c38432078448a419f82063a420c6c1030f310496916802e82070d0c06bc39f01ae18bc74b85350a76289206bc1c3033e07c436e80d7013a19cc1cf81cb0dd62f3a06bc1c301ae072c1cf40d783e21b740e1819f0af20dd42ed839f0a76035c1e983e90a62166c3708ac1032a1c0c241814310e22d1c4e38102821b11ec23e86eb168d035e0f881c30dba067c1768375024a07c41cf85310dc207c40e186dd033e0bb407a83750c4a1c0c43888450fb20634788873501ae1cb45194097812e01c204dc10d013504962bc819509de04920c6c859031a28d45b042bb81c6258a155c79112c61fc204bc0cf012d0a8e361864e83e31c040f887b683fb038453341f18386067c2bc81f1013a19cc0e58375156a1e2a0f8c5a303e221c40c6927683e31cb438186e70ba22d620f3c35110e60b4a0cfc701033e1eda001c1590ada379c4c28002833f179c0e182ab05b21a1c45181cb0ae60dd446e896f033e24241cb844d08d6293c0f38851032a0a6491b86d305ee0a8a0f3c96f03860b64343839708d6293c3968e9711460d6c29886e10e0621c443a884510161fdc0f381f108160f0415d83d3132a368c25a8d1483cf24140f383df117a341c0fe8d1488d715cc0ac81c70c51113615588dd12de070c16c819f061a0d5452589091146072c2b98375089a2614428819505320f642809236889b070c29886e10e0621c4405884505b21a1c4b78355061a292c2558e9706b61cb4205890507be29ba205c96f114607c41e08ac1057602141e9899508d634521e0c8d305450aee4518573150e0264560419f92de3a5c0e183750ae6072c343839306fe09e42cf83a502ce0aa4260872d074602cc15d84d10a621b842ce8703116e21c442287ed081607cc152844d0e3e2e645f189fd0596067c1e0444d828606040dd83d3132a21641698c9e872738c40c5819487131be429786d1107208fc40942ab8bce176c15586750386228c1ba88dd12b224244028389149e0024154927d135d0e261aa84c116190aae2f381c305560b7c46e88a3049e08dc29886e10e0621c44f38ad48557175438481c311460dd446e8959094a02d41c48b1305550e262d68159089a0e2408689dd0af90aae29886e10e0621c43ec80b503861c2436e85d50d0e0e5c1bf83751146072c2b9870106aa0c3454c80c9019e03d4084850d021a00ec1c9814306b60d7436b86ff055610ac3338609091e1cd4396825318ae2fec0f985a685571b84381886f0fc621c4418872d055606345ac8b870e6e2aaa252c5d503861a1c46e839711461c043aa893702aa0d743be83550952129439686670b9e27c427e477d89462b3c56d8667002e)) (q (ReplayFast.packedGroup 6 0x16dc261857102c61cdc08c8219005a21e440580250052078c0f281170dba14c428688f10f3e1b5c1c186ff0656259208cc119022a027455a4163861e092426384310466042c0b885ab0b6e13242b8859f0e3a1c6415081b704f20dcc40e820b015e0a441a38637022a123c371816310820c4c3f8864522c2076c7d9913121e606940b5902e83b7076c7de881921f906de38c871d098e10c4124823302160c3c2d58571036e0d1c5a382f1013e21e20dbc4c7086216dc124830f0466042c0b887190e3a01442d58571036e18dc10c802d15fa00a40f281170a1a220c195832f0b6906de04f8547025a3a020b8c5ab098e15c400d81dd0482091439b809f05e2151c096834682171c2436186cb0876266c08786130cfe1db204fc3f50cde17fc58c89c107360fac371809e81bf1ce406f40fd8e3a120c428819b01c61faa03cc10f0e05000603c837d000101ee1a1850480f31cd4000c07900020f5c54440798e6600044df800107ad01de2398e1680eb292c42384f7184100060b881b70a8214f419f800106ea072c2b9848b061201ec03c89d708821c3438582cd0e9a1d9c3c99272800305c40db833f041a0a7408580fd0a820cfc29b807506e6104c000833a80eb01dc03a88e5113a0a1c492410ba56e0b32000c6d900022c7408588971046230a085c07700ea03fc6ef810b11fa20943ce8dc0882715c43e4433b80ee01d447a88b513de0a1e6068dc0841b05c40db853d067e01dc03a894f050e22e207ec33f0a7a01dc03a80fd129e22e4106828791ee0cec49e8970841b150419f853d04f2119207ec33f053a14dc2a0833f01fa09e429e820d08ca225a106c5370a820cfc07e82790a7a01d403c80ff050e083441287e116a2104c232c375039615cc245830986121106000878088270cec476420d81fe377c2a085370db2042c712820c861301e41668bb70e99083650e8a2311f627bc337844481fb03f43cb87db103e08340808772841b2acc497895481fb01dc03a8dc102ee03f455941b7916e2a0a0b8c171068a22ca0b8c17114a228dc52a833b068625e43d181b7144214cc22088c901fe377a0dbc0770b0e19644644171915e05c4464817108260d0c36c81b7117a1114398890c836f0da400088a1100a15ac18481b70e62286a0dbc07700ea04046e08797103e142471281b70a7222fa0dbc20d116905c6209834306761b6403b8075094a000445084450ad612bc39d853908ca06dc07e81710f2e1f6c40f8bd30a061ad4180894907ba2532232c07b00ea23a447988f501fe12cc1ee8509141e119239dc73b121a23a447d89f911d91cee03b8075036e03f40b88797103e38944aa886f12e512be03b80750f4625e449e8900894b104c1a18369094a12bc22044a588260d0c19d83690db21294257c0011009129603a894f12e20004437844511ed104e1a184af094a12bc36c873b000211143d1807700ea104c3f9879b1b821cbc486473b86721cec3d18a55088225e454984130a660e2c3f78a2111921f9c46f473b8e7612ba45ec343000122de3978a8e91671cc454748af951e1cc452848ab81d620ba009c013144d1c7e604871e8c73091c21d42ff85fe1412301c6610c0619922e5c53117e90be617c8b2087a3172c1e8457d8afa2d32253c639094e35722e6c5cd01ad227e52c86510dad0aee45582bb0fc922661b49237137a0d8a27ac0eb09e9188e39d8d78854b0abc52082a48323322c1c7812f162e064217ccacb178e342417c8c7a82bf187c31181d681cb00a408480e502bd221e8868fd1027645620f4c1e910fb09244e0438786da0d0c22680ff03ba13cc1c38a3f14850db61b68ae515ba18ae315884c90eb43647cf8139211921ce28689b085430a840c789988e530b9444341cf8e5205f40e7434786860d1a106c3dd041920c617288b28893159c22448178dba2f3a3e3c0c911c5194607586508f3f15c449a435f876e0d7a273c037113e28a212cc20b048209920d0c72f03ad021e2198147160a07ac1a881a10fba1f5c3ef87f910563d943cd91ff0aaa36ac0bb86b109ca139c12c80870c92127473d444f817e113a3ccc2e703ee29e43ee87d70ff23d9477087251349084e1728213114d1e0e6088b2a8eeb43248b080671fb11da6517844d0ed21dd4426477d95522d3407f8b828eeb03fc1b64769945e290a394c17d12411c4e6418ab90246303a2c1c58316ad1bbe1b9877489e714ec27946eb86723152373cbcd18351b8e275855f037624ac3e3467d8ae2207224dc49b093212748f3449ba3c6126c8f84651864a04ca31fc40f23ad042e7128f6707ba042a2f8ca8b17a202245ec45c5a2c60e9c8e945bb83aa151a0adc02902b516d68cc911522c2474428c8fd88b071e64622455986861632288c5110075136e4a18eec87372dc41fa839b0ca1134e50b8b788707065c4c280c90705122e76a848a890347443be91ce8143082c050446f8db62cfa131c36904c60e5c1b1445d8096038c0c08110805b00b400c8218889b171422644419372349a1e0c87d139d0ed63718830873b3a6c426438388fe247c70b438186f61dd2036c31709a50116070804500d90db61b68ad915c10db63108aec86a703843f5430388b215fa036c343022d016602c81a3092a22645c8806c85d739147218720848b0fac5968710848308140d486710db6) (q (ReplayFast.packedGroup 6 0x4bec8b180f9219638c40db85c5048647120dbc27923060a0413f91c52362035415882e082df024c24e9116812715ec0b781b70126440453a81a584f2069487c865b1356077c87582811ffd069613c827d04f63ffc8758193809a01da07cc13d01f1024e0db816f074a126413c857b25f6024c14281a503da06fc0f18aad06e2181c23684730286322c0c5831303ca467c8dd903d0326470c0f7c40f078107b613c8285229a456c8a8827d155a11cc80d41e3874a4bec0d28279050a1b1435e86d30da2001c0df8aad0cae0dc41e7846d08e6050c645818b062607948cf91bb207a064c13f83c122e6103c50685ed238506fe1d291bd03ca0ca43268346834b2dd44298371237a47341d3915a8127069400383a525f61264756915b22a206fc0498151905e03ac4214093a5f6078c8a9849922b6124413c8b7502a2448c189832d043e45248a6827d0126406c0b387c6837f4bec00381bf02a20cb450a8421107a406c12489cb050209f48a241bfa5f63ab400381be83cb0e9c0f291cc834b001c1d281e3093206948de83a72399069600383a503c607941d591b882a306943828346812702ac1a580930f1a162c0a887ae83cb0e9c0ed41e3865204d4987887b1155076e13c81db208201dc0ef804d0cb645d413d91a283b709e4140827d22ea26ac8d141b782de001c24a857b2222246c7a491bf036e149c29681e303b61b5a0f1c3a504f20a141b891ad031609f48e7904d074e073c8ae41db864a075e075812e837f13d442141b79e922dd41b8813505ea04c20d2c87b113d05be1d2849504f2278c888824f04860adc13c89e3000e1254248891b1e92193c8bf80c1018e413413f91ad0cb605c2082c73f233503e60b781a3037e019a005c105001603e41f34105800204141ed87428337322c5ba83251305064e8c691012276063e1968c8a82c700a40f781ed02c505c6059827104e600a417b81ef02c720bc098415397fe035a08dca17145e211204dc3e505fd01ee03d8ca106aa0cfc2828153061a35cc2988d59087e072c6d3811b07aa035404d411b86fe0e5462a82e506821fa446f409b80f632841aa833f0a0a054c18685310396228c55e8d731ab210fc2b983d508ae130c0c9803b0286066a03dc09b02a601ea04dc35503960dd42b9809b02e203d464981950192046a04dc53106aa072c1ea80d50136046c16c8936823714ec298834906aa026c08d84ef02c5046e1a484d7023649c4014801506aa0d2426b80c9157a35cc6d38d590956228c2b9809b1a2e175c0c7896f150e36841e987d08327356421f81cb06ea15cc0c9819512d2050c6b98abd03371964375419386aa032468b8d59087e012c0c080a3111210dc62a8da71ae61adc0c7896f1b41063e1aa80c91146072c2a384c5031e32843aa845707a9063e2a38355098a356421f81cb06ea15cc0a98505031e0cd40ca8c5502860e2c174418f86aa032445181cb01ea012c0b880a307aa0b5416e41638892134204dcda706aa072c1ba8573138a131c19f85470a0a026c0388163033600ec07a8143067207ac1c58c5482c720f423f89c312b22af43b541539a7e054c07f843e82a734fc17e81cb06ea054c650833906a210bc62a87d71ae63d940b189f71b4d054e69f81531ab20bf40e58375031e35cc933881f14e220cc62a8889157a050c92b418f82b2058a0b8c171067e14120b8c37f02a635640e583750ae60ce462a82bb087d058e2a9857314cd054e2b985311a7e0cfc282815306fe058c650842f03d6216c6b94163867e141419c8c550a6234fc1348a711ae5054e2988d3f02a632841348d7324ce20943f08339067e14144538c5482a70d540e583d501aa0cfc28285311a7e10bc6b982d709e22aba073cb41167a19ec5a2409d813a2b0204fc283042900b61b4895a80270c3c12e400f801e092418781150026144c4e04013861e045429d8249172a08cc00986150946395c2684013861e045429d8249048e004c0878ad704ba054a009c00f061e09744e081150a6214ec31c856f00a20444071839100262a04420830b12be07cc07a8b951402171c37283470bee1154237824304661c7442f80e5005a09d45dd89e9036216dc17c891108c21c4c463838b0326315461184b5149900961dc8346801f0c3c08a856f04160e4400980511502003c4b6853b0222038c4af8247049207cc07a825d0a6227043728455004a027c42680e70c4e2e7c6d08d731a2e2d0421980890c7e3dea073c0f503e60c3c007825d022a14c412489c100a20444071895f0dca082c04f856f002614ec123802502a616ac1c88a8112da47bc0c2867f0be2417204fc989005b1cd4282860514320c1a012c1d70e6a213467d89a9178219e42e087270c91003e18781150a76091c12483f517720c3c02885ab098e10c426484c30ae20924119810b004a00b408a848f0722004c12e86e30dba14344b585ad001e10e4339834708161fc2016c025098e10c4124823302160c3c2d585b7098615c4016818f013a11fc39b8163051d00b611982490486027c335802c813f09241878163013e23c455a409f861e014438c837506f60d1c10c86fb013e171c0738e8082c7092418780510052079408b88f110d6254a016c30f00a21c5438e866f0ce62ad410c850d05e618541a3930d077d00962638431049208cc085830f00a2) (ReplayFast.packedGroup 6 0x354a096c0890b35049638188710fb21cd404dc701013503e631e851a81e30adc4ba40ed87aa1664569409b8136168a075c9bb02da203a074c9e11fb102c62e08384815b0a6c0638ecf0bfd017e38f874500be10447af8f80815713b420f40938fb20d4407a85790fda0dd439b8ac1039611dc31781e6811b081423740878d7a1b6c5b340018002021a03bc0011df501b60008b6c80c300040304063800212da026c001172500ae46786148047040c4ef40198e5e00566ba80150e6a35da00acc95068a3302006c0ff0c95002e005827f05023bf2005cec104fa3b12003c499092215ec0058093015a018c006827913c6093c11b8339068a322c1db83bd056e001c20c86c70d7214b40998b2f005600548ad80b1227d005618b804d0b623ad2006c49904f200644e5800d1e063c6c011827b03263b32006c4990032001c4e5800d0cae01b400a884280cf1c641df887a802b09e400a80eb01da01dc01186d6809b085c2af85150a8a1a642a3400d8af6124424c8019001a1b1c197852d01e100362bd8499003209e44e581df0046001c006818f065a0dc4033400d800e126400c82791396077c011800d009a019e0a8889e809b0bd4421400d8af6124424c801904f2272c0ef8a49000e008c02683c506e2322c1898067001a467c8e181ef2375019e8279035208e00e42078880801b15ec248849900320dc40748aad08b20f3c368800704f2272c0ef8023009a0f140418033050209f48b591af234e26c49168cad215e00bc3ad80f9001a4a1c0f6808d01a6059c0e8400d806215ec248849900320dc4645831303162dd43c28aad0da209e44e581df0046001c2cf85b70a621e7c0f6800d03060cda006c3c504f2077c055800d02ce321c1a48067207a03e485b406780ca076c1c687f517221dd40338cad217d00360e2813d216e42bc7f8800d214d013602686070309013604188430052005401580eb136e325a011ce051e0609f478d4019a37a0064011801501b203ac07680e9227e0134036c32f0a5a04d2026cf45000e09e436b8285235609f413d904b22fa03244318913110610948eb81670bda47345ad91e50f1e2e446564019a37a00640988007237a3d1413c85270a5a01b48d5827d04f6412c8be807d009a0492036c0071e8a01b2082ca67022902c61d490c28033001c7a282790262149c2968019235601b61428842803300647a2827904fa09ec825917d10c60f444414063815a024c005849d0af6126c7aa8063093a09e48e2806d25f6458c0df812f093a09e497d9163238a06fc041800700ca0cb4192832f111e02c4828883d0326108412940b1893a001c07c82812196460c439899280db001c248806d093a458c19c8c8b228609e40df83a921961a0c82882812306264c288884080db16dc0698f5300d9018e056849d0126035405886450af6001c24d8f55001602ac2488279020a0ef41db83b122c60c5c8e984d11d6a108420b859f0a6a150403191f313822dd43288655228624dc1b391b106961f1c63b9051011205240e04105893a03542bd849b0106124497d88070e7e0414127824322c627648d889e723e6460c0df8037025e0c4c517833d04022202058c093015a02c413c857b093a126c0ef9051236209f413f81e5238902c624e8f550af6124424e8007093602c413c817102d62f2c64b8451025a11c426a806302c609d41ab88571d5e04c20b5c02b079e210a096c49d03be41440198409084201ac3ad9287000e05c40418491192e114422c84c7011a059c0e89163037e03e40b590cb228648ac0cd871102c61762058c12d1eaa02c2096c6c70df21bec078ce4f079600ac09940b184f206b405886d10c3502c613c81ad01e2001c76380b115e903c61e7861a816309e413880b3035a001c22883cb08e20d5c28780b0815b127488b857b14ea024c04181a5119e4402054c993061e2c6a049c00b092a44440498007092a1274248857b23da246c7a480a919160dc40b7813481533d240038313065a0ca4192832f232a473c44780ad01e22dd40548371235a185c32d87070b76325a078c31301063d2400382790a4e04b441782f314b618241428aad006246b4440817f08ee21a4826827f22fd02b68e7919506263d24003821f235a02a44178657030902a65ba80ad2281024e24a84910af6024c48d80a901e2214c5ba91cf228204d4189832d043e465405691ac81e3246c24a8f49000e12442bd80f119160dc40b7c1d7105d03c67a48409000e0c4c1968325043e465441791ad155a03c420d91d900722202078c40900ca10a423b83c1209902a60418f490812001c03286010152149c078919502de0c4c192812d14b6088c3048b0122fd05be7a480f1000e322c1b88811105d03c629c8527000e01940c7832d0c1a182c1a380eb085203c41e381af113102a67a4800716ea0dc40549195065a183c44f40a98c7a086c50a81348127125424e91ec8017125424e809323da024c0b783a5093a02a413c857b25f606dc204841722c6126c8ef803900d61d643ad92c90f5a4a9c0df930f0b8a47140f190cb01f204f482887c703be11cc0c9834308be059c559918303ea07dc0058ac683c708dc8cd81e3062628a40f2c2432305078e5978539068d06fe2bd849b093a00540708077219603e482841b78af6126c24e81b7107a41420dbc49d074a))))) (q (q (q (ReplayFast.packedGroup 6 0x1804001807d081208cc04187bf0ec6319476640838c6a18cc36f842c810308cc769407d82d610447a440778d7a1c54517810f106a29a202ac61f0c55000e03b800302d601f400180770c3a015401f82530db61b741fe86d903ba08a400d8abf0a95000e03b801b00aa00fc38c8715010e000c25182c10106020415740d99b76177c6e64083810e036400180830582128c02a841700ee187401f87170db61af435c86c10e321b6436e87150dbe1afc08281ad0cba2c0c7a6811d091a047c2ba822b030603dc0338e310726046c2bf84d31c3e38ac70d828108d5047e0438003058201dc00d84ca823b006c0404105810e000c16084a300ee006c02a81050102002a082c6d924e9002e01f800b1bfa37c413d8df881070b04348400381b2021c03b801b0c3a015401f86bd0d721c6436c86dd0e2a1afc308808300060a9c3b7832d1bf6132c2a2400380aa01dc043861d0d721af43088083007e1b6436d80d90b2e006c36087190dba1c5436f86bf020a198432f876f02ea0c9c3b4832d06c216a46fd8ac30f2204542a280030d31041601f86db0db2043c0d686fd0cfe0412041c6d90db600fc35e87190e2a0ae411382a70cc2043c37e8083020b3cac76d827b1e2503662d58b0e810f01dc30e8055007e094a03bc16f00ee05ac0828055007e1b6c36c86dd010e190c1938253079a234408f408781b2021c46640d9820a01dc0b880550302128c4c7871505864cf44ae860102e200fc38b86db0e321b6436e86df0c16064c08e838f16be0e4c06488451c56036470f4193865204720c0c16b007e1b6c36e8f271dae047c1fe847d0326116440a8e0e810f1ae436c823f010d01de0b88de11b6e04a42d58ddd047e068c36d86d91bc2190c30080551b7600fc6e28dbf0f4201dc6d48499107a37520b8c6d90dba1472082c10502df10847a8411d8db21b742a585470b5603da082c6d90dba152c2db803f0e320efc0c540d99c461e847f840d18f1234ea02ac6bd0d721b6438a80d900aa034412482330c2e0414426810709461a3c08e414d882e077208ec2330d72092435e86170db204144268185020f15947a8410581b208cc35c82490d7a015430b80d1020a043c7a841058d7a1c542f3865e81b3041406c86dd023a38d44c980e1020d047608286db023a036401f86dd10f60e9471a89930152038413c8db11cba0534731411d820a04746e840d98c3a1b6c36c80d9070d04767a0861d0db61b6436e811d10f603641c38e35015209e41d2803f1e36053641f8cac823b0474083ca2f0c3a1af435c86c10db208cc30b8333109a1594251898e820b09247a840d98d7a1ae451d40d18db61b741e3846d08090246110806a81071af436c87150ede198433f40818192030203ec1071ba100fe01f809116fd00fe01f80810e2a1af404186650e321b044f9801b00fa102436d86d9046e093412782431dea37847878e0f1dae0ab4333827f078224c4189819e81171cd421f403f849e1b6c36c86dd0dbe00fc08a811b1c6900fe1268dd101a23ab4068816f01221c5c38c813b027a00fc0ca8b751c2900fe068816f0276059c1268105048608dc20480910e321b6436e87150dbe1e440b88e510a8a00dc632859f0eb21d6c3af8047250e1e9406c80e303021fac08b8de9128a398c00b808b0bbe00fc1e182790d1639b47348e590b56211c34c80031359036672a81670e2e1ae436087190db21b7436f8a67032e392c01480d9033a05340e08349074a0d1c189833311020ad472c828d04dd05c638b87190dba1b7c5ba81fc820b024438b87190dba1c5436f8eb71bc205c409e8e7305d62dd4082416f8db210fc36f86db085a097a082c0e10209034606886bd0d721b6438a83bd068e304c0e9819913b605ba0ccc2370d7a1ae430b86d9033208dc2cf83bd068e0c4c12682430812063c2db8f491d9a37444f287590ec64b243da819b0922125c90a8a291df1066e35084be83331b641de8a2f068d05be5508e3905c223e45058e7902dd064e38b87190e2a1b7c6f08eb7027a04ec17583531ce506366528ca10cf632720c1c6db0db207e40c6837882e304ec1268de0812308dc0b886bd0d72024206fc13b01bd05c612782c70db61b6436e87150dbe060c426818b02e2077422682d9070e1bf40cc83070fba1f2c12d8289010a064c30f87f707a614fc4a287b6832705c40c1819283331b7c36d86d902e211340c1818b05b21bf40fb81938db21b6c6c781dd0a6a269a0b8c18b03061c5c36d87190db21b7438a86df07620ef479d8eb705b20ce40b88237049a160c77a8de1087e0c6409e8e7305d603846458104831f1b640c2867f1edd062e36c8cdc83073a6c36d89df0c423d420bfca2f033d05c61218ed682df19b433186c116a605bc0b882370d822d4c35e866d13b61c5c35c87190dba1b7c19980e114ce0b6c0bf41718cc60c4c35e89db0db61ae436086d9154231d4248817111f20a2c11b83330912093c29a81dd1e763b5c77a87c31d2505be33686630d822d4c35e89db0e2e1c640b781c9154205c447c828d033208dc0bfc6b90d820ccc40d86f516e905c635c824f1c7105be33686630d7a276c38b86b90e32324c349828d04ce23e20b5c1a102d63004655416b868a1a120b1ced51612324a0a8c2810595052641381230a4104ce4109242826330cc6ac8b851062) (ReplayFast.packedGroup 6 0x32c123923300e23b5400b804904a20abc014877d00160af4138865b091a0ffc7a040298e2a00fc38c82af0e2e1b6c36c82eb1c3e38ac7198ff10bbe0a045c74005800a06c439686dd0006019436d86df145e10b46978ae317d6311c07f81410f0e1f645a8401180061dc400181b100ca1b6c35e86b90db2108c424838702820db2002c6dd0e2e1c6436f8005002203d439684df032a213c0034011802205ac001803f0e2e1c6436e87150dbe3b54123848b060601347158ff11c3e094417586311461004600280030dba1b7c21184270e5a004408a8b6b01c2001a008c03f0e2a1c5c36d87190dbe38ac71d82eb0d4a01f2003c003007e1ae4360801113da019a002c0030db21b7400280070a8a03dc0228e34800f001409480070e2e1c640b380050dba000c01f86db0d7a1ae436c8423083a109c2a280f710920e4c1c383bf1e763c9c75b84e9074e015c3978cc4800f013471a86db0db21b7436f811a800b1b74001803f0e2e1c6438a86df0b72033c2118b09048e094411e8ed502c62dec157857f060612344e5800b0bf238ac71982eb1c3e388c7f885df0079000e00280031ba2020c36c800700521a9c759813d011500a60038005000637440318083005200c412480330d463d8a019c7170db61c6436e87150dbe1a9434f8eb705d63bd47b781151d0202a41cc8ab501c20a4c04a8e731e1e146409d80591e762a747b44031800e00140018dd100c6020c01486a7007e1c5c38c86d90dba1b7c7778eb31c763b4c08a803709ce059c189834700ce0e941c980691cd9001e6e88063010600a400186d90dba1b7c0188eef000e38ec08a803902ce0624769814b1c15001e0198083000600a40188eef1ba2018c36d86d90dba1b7c01a838700d63d8c3ac87610492011c964874f1da6012c27383130de20d1c42283a50766059c16581511e6a382c45d831502fa3a3406e81a700c201b40a785c3086a001c2728c368067000c01480311dde3744031816b0d7a1b6436e860101f2012c01c8e3b0066151201cc6db0dba1b7c08a80a902ce062413c80811c1500ce36d86d90dba1b7c01a809106260d1c0e588448063020c353800580ee1b6436f8505007e3744031808300521b6c38c86dd006200cc1d28339077e0b3c06b837f0f9e0b945c8929518ca01ac00280350072092c2d386f10fae1f8c18f92d31d32386c7548791022a02a40f885e88067020c01480631ba201dc01886d910f60c4c2738033075a28bc66c40338e2e1b6c38c86bb0dba1b7c74c82491d6e28bc4e48e1b0f2202a413c8119140e17a475440319d3a00cc018806b0ec21d3c9368ee30db221ec19480df1ca900ce1d2803100d622a43b040318db61b7436f8031006a00e401980371c463b9c6fa8ebd022e045422e80a9131a04aa03bcdd100c6020c01486db0db21b7c0c583a506720ecc06b808f04f2021c16787cf1722273c035803500ed021e36d86df059e1f3c5c8929518ca273c0358005006a021c70f8e2f0d660c640978e14811f0b443e78b91252a273c0358005006a01dc71a80878dba1b7c08a838f031237a410e8e0080ef1b7436f8df500ee388a040c033198e273a03ec42d1b21018e0318dd080ef062408a406380063d240148ee900c609245154063810610240148003007e1b6c36c82530c863b3430084091db21ebc94a92c9250e1d6496089610db61b6436e86df07fa100c4da8459011e38d470281390b02151c7328f450a564c3c2498f4d00c63cba026c6dd0dbe0452025c029000637647778ed311aa3b62014c07d000600fc36d86d90dbe00a4790823f1ec6113403b8081009607dc13d8d8f1e120b243b783391995012e01f8003009a01f436d86d9005208fc7b181dd0812020463287610e9e08cc79087190dba1c5436f8087055e0a9c3b783270ed23cd471d823b022a06247594029807e013403e87170d821c6438a86df046608fc06c827900521dbc0ba831306720c9c196836100963c9c76b8f3b1ce60a040d58e0f08ba073c175874501b5012e01f86db0db21b7436f80770ed20db40258e5d1c5604ec08a817b1d45012e36d86d90dba1b7c3528d8f19b215247648e1f074e04540bd8e98805309e411f800b020a00a436d86d90dba1b7c1b683871c3e49fc02581171d32038409d8e50805301dc36f86db0db2113436e81f71b1e1a94014832d0ed204741b64029807e01dc36c86db0dbe11340fb8d8f0d4a1a5c79582c1045e00a401f86db0db21b7436f838714c638aa082c03f1e4e3b5c13d8f0e81b308fc119803f009a01f438c871501b20e9419c876f054e021c7938ed71e1e00dc0ec84bd059619143e787ab03f6040c0c740d9847e08cc01f804d00fa1b6c38c86d90dba1c5436f80d90ede0c9c1968f5100ee021c3b4836d055e0474352810519b2387c76483a7066e062474c411d807e1b747158e5d066e062409d8ea2820b00dc20886a5169d036611f8233007e01f438c8715054e3d44043c6db0db201dc37e404d846601f411f8de100ee1b6436d803f1b8a000c6ec86a51b1e29fc36f844d0e321c546dd80d90a9207dc15782a70b021dbc6ea8327065a124c6e48db10356013203ec07d047e3d42041c03f1e3501f61198087007e01f46e280031e4210443008ec513ca1d843d88082810f00fc03e80030d423c8203ec07d0d4a000c7a4407d9ba2)) (q (ReplayFast.packedGroup 6 0x5ac21980231b4e035c2828d5905ca061a011c4b5004500ee0018019016a02fc31480050ae60b6434381cb06720aa40268345006e172c53e806b006605ac1a188a306ea0d5403d8a4b158a01440a1803b032a261414c81090fd614041b2405187be08c439785e109c23572011c3df0e5e1f446ae4019868a072c19c803714fa10fc0b580030b960dd42b982d90d0e0e4c1a1803300d6006405981c70d26025493d80e3045a35a41528083261a01ec1238249087a1fac3168bdf07be344c5ec8ad0803305ac1a281cb067200dc53e83750ae600cc1a182d90d0e0dfc00185cb087e228c3aa804b07be058c1c9806b04f21d7498684d100a20d5455880c10b3a0afc0118ac100321ddc14f404b9a0a31ec61482bb178d008e019806b0b660d0c3f5834503960ce401b843f0006172c1ba857305b21a1c1c9802280330e94061871f05961f3c94a804b00324c7c8a590a9026e43d2025c375031a1a7c06b850505763562011c03702d6221c5f18b9913fa054c09d869f1f99000e1ba857303960b643438393068a0ce41a1803300d6228c001816b006e0ff4245843f02c21d94028804b054a025404c829900464c3426880c1110e0d5415f867f0a8e14a4256860110262f945f18b9913fa1b4c09d868d00be01da011c3750ae60d0c0e5848b07fa0d140b08a7d087e05ac2a3859506aa01ec251862d0712190c5ef40038672008c0e5833906ea15cc1a182d900061d740258687054a0254043806b0f4e10241c983450066228c2cf8279074a10fc04585b30b26299c53180c10ab6030c15f85ab04a61c7c165841b0c7a29b43e787d50cfe2e443da888711b612ec22d8fde81170d1453e843f03960ce42b98343010e15ec0358033000a14d444d808f011603fc2d0408f9a76340c0688330811700141ba846909f6147c2e640878ae6072c1a1833905b2000c3ae804b0d0e228c1aa806f93a2094c15f84ca8007000c2118354800708f412883750ae6072c16c868707260d1419c803300d61e9c23c806f16f60d0c0e585350c2a1bfc0018087087e29f433f808b00aa0e1c0a9853f20d5022e8649161026e446a043c10f0e5a040c8648d2f162a2b8a001c00316d5020e1b781590ada154c1868a66810319cc2b8805080fb07dc183404b86f6012c55a40779f6e2e9c6f98fac80e332dc3978cb88007000c591406d80060432035c0030d1101a60018b1c80cf000c162406580062d1a031c00307750186001860880bf000c3a540598006238202bc003175101460019234809b000c4fd404b800610e2024c0030791011e0018720808b000c36b40418de60c8201fcbfd05ce329201cc0030ddd005e6d38ca517fa364c5d180171b4900b60fb831a804b04c45eb40199f7e453c09d90fe802f16fc1a887dd04b60b9c0fb809f1519005600185c91712306448b840706ae078427c86aa801f003c123803c801f000c00b803d068600dc380800f0e1217241cf8211002a010429885130dfe18ec4e0401580061c0401b803d0032003c1cf856f0686005c01c8e91041619a44fd8517042210ac44a85c917121c240f9816b0a621b8401683d30be60054275844b0d3600944ec803f01de156c37f8045039a16e425587450c62026c3ee87d30e5a118c68c4045966e13043968a650c622bba01fc53103aa16ac75c872d00be05b454f4025800622544fd816b03c205d44d58ea10ef6185405980250dfe134402f80ef01d6120200ac6690b92005201cc95f182900b654381bb03c2180a007c7010f6e15bc01e80370406084474880170e0200b400788ad150e1b5401c402d8a62000c01e80371d2215bc2fa89fb0686043c0f986e10249006600b803d068600dc00c811300a20e44185811101c63a441fa898903e6082c4b5802d13e2049200cc3f510f9005e01b80450cd200fc01e8343008e01241ba804b0be624cc1fd83ed171215dc05e8109003225fc0ab8016809700dc022887d007901263808346808f000c0228577070101161a1803d021e07cc380872d0e6a16342ee899718ad00fe001803d006e1c0433783f503521cb439a8987007e3a446d189a112b2111493a8ca304ae0fe404b874c807f0fd40f4403d9d2200dc01e834306ea09942bc866f184a1c0439687350b1a1edc4c386250546482c90685dd19461b3c2fe8703012621c201ec967006d00e61048072806f008c748403580062d1c0e580fc8067000c0e5809d015e4ca44c64005800a0dda018c67b10b100a6313816a80330dbc1018577150227d45438dff069a2cb200bc5c90cd2180c750844f0a2d005630186e704d63a82008c4b502d500361f0816a8017000c33e400580320012003c3e3052e141a002c3451ae61cb400a4003802e001446680030db208f4083839c800b002c0018427007e108c00386db0db21af420e86b910920e1c793800513921a9c7b14007802e3d4435e80050d72000c0058423083a212471a86df0dba045402286d9087e1b6c4e9844d0022151407b800d000d004635e80050d72000c0058423083a212471a86df0db61b6422689d30dba011408a843f00520036008800d0f0d00a6003897a802f0944001400b801605ac0028003007e1c5c36d87190db21b7438a86df048e3b5424582af142e01342698e1f1c560a041288bf305d5002e0b58005000600fc38b86db0e321b6436e87150dbe) (ReplayFast.packedGroup 6 0x59c8b0403f81ea14f4086853b068600fc76a8041958200aa01fc0f50a6214f408683430ade00bc5608375032a00fc2c7813708a500fe02780030ade256401a8e4101461a1c0598322805700ac06c402f8a7a043401780fb0a7a0592017c343088500ae397807901f601aa00ec72f00f200fc26740138182037400983f307f6014c027853102320d0c0b380bf0a0a043400e821b045601dc1a382e51582010404d8b330fc9007600d861d00562812009c34300b20304494805907ea0304090886307e22ba41f680dd0036187405b80d5019e036c0178347002604342b783a30a620da402681350bea19a413880e50195004e06e83f1068e187408680c101aa033c06980b507ea2ba41f683d30d0e09b4066871d047200740098531026a1a8c06140db840624ea066c0b504da1c7480b8233132102de02c83f507e20024060812110c6171c1f680dd0036187445884d10942128c25886150efe02dc41c8295029608940d6802f02ea04340a280cd01b60d1c3ca815b0a2603ca06dca61068d033630e80c1094618540d680b701ba218c1f883f515d215bc1d082a90366013407185f506be032e107927480131c3438483c50ef2002202cc0dd00b20f1c2368400815f07dc93a405982320164057816680b30164057c53b01b9016606e856f0182006c30e83430a0a016423a8939036a2a044358077015e032c04580930716033404d815d02b20b4c3f7885d0219033606680dc81971874060886b01ba0f4c06580cd80060d1a065c919046218744358077013a0d0c282809b0956032c08688cb182e2312057c3430a0a016400d89391502027408c80dd0ade12ac1e9809701de0acc40680cd013603744318093176202ba02cc3430a0a046406e80c100360f4c1f4847b029a025c077814502be2a8c3a4817f0b9e08c4442892d05ce036402c80da82ff2c1c03b82e5110a08c46038093007602be39980ae82bf187408c85d3044a05fc06d803b02bd05fe1a1811905ce29e444287dd0462096c5c681c304aa302c129414d88fa11ec060861d029a174c0ff878b02bf21ac1a3414d81ba11f423d83430232002c28283d301160b9c0a68231110a07cc13b8cdc829b25bc66e40dd882e060408c87a901b9052e0a580328183057c06081810299057e1a280c1082e06040bf815f02fe03040c084170e661f020afcccf02be33220c0c3f1154905fe06084170052059c26683f50c45030620b80c082f701f447787f6818314f41ce81dd19ba00a41fa809d021a0d0c1f6859f09560f4c1d2801d0bea19a43388231078a218c04b85c1019610cc46588090f8a223478580c104ae1ef48258e6122f9032e2b780150b5600ca00ec09d0a0a15bc255804d01160b9c00e812b102e019404b80cb0136033460b8300803b0274255801d02f605f6963800882f715bc026808b102e019404b80cb12fa026a0bacb290269007624f801c82e30054019416b882a05aa0b7c40d02d505b6207816a82cf18b40b541618a9a10f20adc54d256900162b0800482b3158c0024157888e00120a9c593000905462c88004829f0564002414b8ad20012098c567000904be278800482571c2c0024129861e21e2072c15b01c9049638e812480db072c0364127800624da055c3ed0155049638d8382817302e4093411f89e605ac30e862d16e2046208ec42b08cd02663dc80990716020a08dc3df02d5021e17382e5010d012e2df882c801f003c02540d1801e034208cc00f14f9005e0078016807f003c01f4025801e009208bc00f17b9044e00786fc80f7003c03d4111801e15f2087c00f164d039e00780e6821b003c21f4109801e054a083c00f094d041600787828207003c3be4101801e134a07ec00f0bc903e600782aa81ef003c29740ef801e1522075c00f16c50386007853e81bf003c46340dd801e2a6a06dc00f152103660078a1081af003c33f40cb801e252a060c00f0e8102fe0078d58817b003c5eb40af801e3362054c00f1a05029e0078c28813f003c5e3409d801e345a04dc00f168102660078c2c812f003c5cf4095801e2e8a049c00f1b4d02460078d1a811f003c6ae408d801e3162045c00f1941021e0078c0e8107003c63e4079801e2ff203bc00f18a901ae0078b4480d3003c00f898714f9017e0078c510ca63152018c00f068600c416c806901a21edc02f8a7d03ee10fc07f899d00fa05ac3ee87df04621f2c4008f111dda1a5427e405f801e017c21f4069801e2e7c5cd867b1745017e007867f0cee26cc2e3863b01a20d0c0188051107200f2028c00f17c22f7201ec00f14a500c60078bfd00621412007c00f1d2100562758004801f005401e8339001d00f65b78015802a09640284015873e1cb400a810f14be1c0439a8cdd067200f462b85dd03e6265a00ac0151692014452f87010cd21cd466e805f009a0ce4080856718ae29c4002405f8e021cd466e85db1685005639a8a2f007a07cc52f85dd18ae224c3f0887700f201446518ba1145e00f410881f31692297c38486690a2e10ac74885db168604041828005002a01a468c80a705e22a12028c17f13bd00ee2b8804c806f0dd42bc806680671574002402383aa001200cc3dd02d5000e00185730119000e001853b068a0ce401b80030b960d0c019806b003202fc05a8629000a00ec2bd82310bca00dc53e85bf094e))) (q (q (ReplayFast.packedGroup 6 0x209c08380df0a46023a027c7e310ca012639780be808f021c18040438ae2020401c87a70d01010693a808901f900fe19c8116806b0064284402f8e5e01da016c72f011500360068237049e0ec41de8599005a1c6c01740318b72143c268402f95a602e430a402d805e09341a28237049e042c1db833905b200b416f810d0686019402380a50ade004c080810500a2043a017c3b10b32093c11b800d05b20d0c1a280090df22b4c7838c4904c238e41af8028805b15c416b834511d600b455f83bd0b7100b6006834511d62b4c2548237049e1852014c119002e163411892750f3203da00dc4e10291003616c8345001a00b401780290026006c93a40298c3a0e742b880310052219c1f7894510da268a00dc34501fa0b64016861d005e003405683450686006c01a870d00ca04040448164806b0b64016861d005e00341a28933073a0b5c00489ad0baa08c406b85c1042a03da017c34505b249d41a2839d06720ed40168343001a006c337866904621704017858d073a0ce41da8035073a19a411885c101ae19bc38d8009114e0b943ee87d70e8e1fe426c8649085600fc01984dd075e02a201fc6690e1e00fa017c343068a043400485050f7601dc45382e517c21f5c3a380bf005e13740a8401b803618741ce8343001215bc29d80290a0a024c37480310cd219bc11880d7013a170419c8077114e0b943ee87d70e8e1fe426c8649075e10ac019815315a500c616c8097068614141ce82d700120134499808b135a175411880d70b820852016c00d068a0b5c016856f0062010c02080d680870d140868009049e0ef412690cf1fc2459409d85310912446a020c7090cd2015a018c1851c5a1a44384866900c500b6006802d0cd2172405d402d801a00b438786cb017500b61a280d7030a0b64118839d001a004c016803124ea00fe1ce82310b82035c004821501ee0e7411885c101ae00241b483390e6e0ed407e8117114e0b943ee87d70e8e1fe432483af085604c40a8815301f201fc56940358e5e0232018c5c100260b641638343068a00244309275042a03dc1b48737005e1cbc3548091095600441aa8641022a433a017c2d9068a49d416f834300f602740b280a501120402016c7d9005a002439788a7067201da016c009114e0ce40464013868a1562006c345073a0b641638343023200342c682d906860d140048013005a1f7403e9274805b1f2c714872f01dd00362428119073a0024006802d022611342cb805503ee01f40bd80e10fba0f4c263825b0ff20a240428c03090e2d94118402d8012163408c927503ee1f3403e4013812a00b4049400d82320774009800d0f75004e08c858d121649d2004c0090686004c1764025825e00ca009c0f51582000c2b981cb002616e443180c906ea06540a18009005e0194012847f0a6a14dc02184d115d201ec08684a3067206441c4839d00521d1412786431756176c0a7823101ae1cbc2e0888701221ee427f8384805f4a740be4025867203d456085730396004c2dc800300ca11fc3fe804300120094015c573039616e445183b1068a01bc2a340258ae603d40018ac10086072c1ba81951c9e004c2dc87fd10c600241df8345046e093c08685470e8a009436285fb023200ac01781371f3e177c7cd402f9f12177c7c6402b81ea04f409c88750bbe4352012c5730396004c2dc84c5021a03d43a282d71582000c43180090832143c1ce838701d2117c09e813900624392009c0f5039615cc1ba819500062b040048343067200941df80ed068a093412780c7094216542a38013085200d4767402586fe0d0c07a81cb0ae60dd40ca8003158200245758c8b068a043401580430b561c7c0128535005e03fc3dd402f8a0a004404f402581ea072c2b98aeb068a04340018ac106fe00ac2d583b10012151c021834301ea0dd40ca800f072e08b405a8ecf0852190431e8119073a1eec07f80bd0a0a03ac099400f80860dfc1a1927b0746003c05182bf16ee094c30e86410c7a04641ce80250b7a20ec3dd402b81ea0d1408683430006002408181cb0ae60dd40ca8143006e1cdc03481190b1a07dc07f92810105004e3848bb7147a22443a687670c8e08c2004c0090a7a04341a181cb005500262988339026a00fc29e80f5021a14ec1a18009005622b42b785b90d8e1b3400a86d109b214f40868ac106ea000c03d8959032a3b5423f87fd0192134427784a300261d1430885fb03b9004e0a1824f047e1a1c30d835d073a190c4ec872f0462035c058809080130ce42b7803f0b7214f407a810d028a004c3a2824f049208fc29e810d0ade16e41a1800900da00aa004c53d021a15bc2dc814501ea004c3a2850b07a612ac29d8531001200bc36486ff0c76018408c804104620f144ca814b10961fec3ff816b119604e42a1809d0cf60242020c0f50a7a04342b785b9068600e44318040805f15bc2dc853b001214f4086814501ea004c3a283430092013c2f78065005d013e3698ae9028a043407a864308ea24e430d82fb267a05a4401835910c606e45608110809314f4285810d068603d402280490bd610040278040807f14c402e80f50a7a04342d5853b007e014c38f805910ea05bc7d04059827a3d7a029c53b01ea00fc45686d10a7a04341a182471daa2b0406c82510bf6014c08c813702ce4452029c5fb0232) (ReplayFast.packedGroup 6 0x15bc098858d001e005e4628116802b011c007c7bb0fbe20041b5400b80020d14005807b0bb604640018037001a1a1c1aa833911460d0c004800f072e132c0b3872f00f20254048811b1215003e03d81190d0e0d541ba81cb0ae649ec1548bab09a203c415f89d1084600c44bb801d0739002e006800106aa0ce41ba81cb00060d0c1a2800900f6002c4e28069098e058c3ae86250e5e005a005c001068a01ec118800d0d0e0d541ba81cb0ae60e4c451800f072e4cf42658015016a049c0a1814f0016151c1c4839d01ae1cbc0488a7b0f71002e007800d0d0e005405a812706ba05540a7800106aa127c1a28003001601ec118833906ea072c2b9839311460d0c004853101562cb407e84330e5e025406f852508ba41ba00ac573001e00041aa88a3001a1a1c1cb84cb267a013438683450006002c03d823106fe0ce41ba81cb07260d0c004875511ce04940648143029e05541ae835b158205841ec80150a6214342e880450dfe180407e84330e5e041c03c808d011e037c39487530b0a16243a890fa802b04341a18ab51282035c443872f012200643dc400f868a000400683390d0e0d541ba81cb0ae6000c086834324f60aa4268853b084614d4015800f1569002e19c8687023219d400f806505524c343404007868a0592001c007068a000c0b2400786860d142c68009000e229c01f4007801611641a2803512de08c42b783430b1a000c1b98001001a043400487dd0fae1f7c3fc87e30f36001c07b870d127e046400a8433005a0c441bf839500be14c4172804e802b15bc00083430012008c00a8143006605cc01081b10a2a2bcc2dc40078fbe1e6c3eb8f65000e008c0a181eb09c605ca005c34506861634006803906860d142c68009001500d61a183450b1a003400480350086002e45383010096002c19c80a680970d0c2c68339010d010e1a1858d00731f7c3cd87d71eca0dcc00480fd0102002c095800701ed00d619c83450686163400480350fae012a01ac345021a00341a1858d06e6002402587df008620040958131127e046401c87bb0d6a229401a85350079012e453811680871f147b283730fbe1e6c00380f70086046402b8038808720dc050812104aa08c406b920480731f7c40085070f7500b61b983bf036205e40b9808502860d3c42a83630232012c118400785a6138c9374001868a0d0c2c68345005a03f41a28343021a003419c8007022e0b940018373001200e41188001025604c40a98151127e041c08c85bf114e1f743eb87df0ff21f8c3a3879b09b2013c0b2837f077e09b40d8817302860564131842b01ee0d2c6bf4001868a0ce408b8009114e0d14086800706860ce408b8039046210cc00182e506e615ec00487dd0fae1fe441587e305de15542a881430d621ab4785864900b6095407380d1000203dc1b1837f0a62013a01cc00912de00e409888a70fbe20043dd84dd006a141c5048118802307dc487807c800f0d141a1858d068a00b402180fd02ca0d140038043021a003419c802d022e002445387d710fe0044028880306fe49d43f182e511be20ac0448053068a0d0c3348947009a15bc080405386fe15ec11887a700aa0172028c8a70fbe1e6c0d880fd24ea235c0b2404f80a6237c04740118012229c3ee87d30fae0ce407e927502ca03dc0448af7127a04c40a88143009e024c04780510f7614ec00a8011023a0562021c007005a0ce40068345021a010c08b82e50d0e176c3d3823106fe15ec00488a70fae21fc41587e300aa024402ec08f02a20bbc02cc5310f750156376872b0e5e0c7406b80bf0436171c31d82e280871a1c1bf80090426045a003c343068a1634021837f06860d1408c802d0672043400480fd24ea07dc03e87dd0fbe1f2c40080070f7614ec08d890b02ce024c03b853100a5010e0218343068a0464016800d00121a1c40181b10b1a03f493a8165025a01f2021c345023200b419c800d0686002402a804300b220a403c4059808e1f743ef80fd24ea059407b825b0f360224445834b02ed010e1a28343001a0ce4016805500e60464004858d008e010c3ee87df01fa49d40b280f70f96096c3cd88010112222c0fb814702f2001c2ab815100b206c43dd86f71da221e425c4059a4ea059407e8089021a49ec0528a9d1fe20e3c43c8ff720521a74084405580121a1c1bf927b024e050c2c6804383d603da016c00d06860d14004802d06ea000c01b80690d0e4b1c3128028805b0d1419c8117005a0d1419c800d0686002402a8373001616340218047077e1f7c0d88165143e03da02ac343068a00b419c857b0012015401d858d008e1f5c7b2800902ca03dc516814709ba13849a087bb0a62023a02ac343068a16341a2866b046219bc08c85bf06861c74016800d021a002417288a7015e1f5c4ab802f01261bb402a87470a62015e26e87ba805f059c35086a309e6131c08a90b8805b0d1419c857b001a0d0c086812b02a20204083802d0e3a19bc3358119046200bc03c80950126023406f808f05ca136c54687b909e6059a017c231025602040a8858d005e01562df800900a60dfc1df81b10b5e229c02a87dd0e4a10ac5394055914e02bc3ef8165125a1e6c0bc83d313a9014e397858d042602fa016c33902a215ec1a18345001200ec2c68117021a011c3eb8053009e00b2029c0470fae)) (q (ReplayFast.packedGroup 4 0x6c400f81410a6a05b2006c01900060d140058015046200041a180090672045c45387dd0ff249d4003857100360034010866f023216fc0578011062200bc0498723230a04a4866401980060d140058015046200041a180090672045c4539275000e15c400d87d705ca003421580210cde04642df8011005e024c376874709b200cc2708018804308c41a18009022e229c93a87d71eca0b9400ec03b005203dc4b58a47134a02641e982068037002445387d704620e742e088c109b21f743fc80d70c9210ac01980270033137402c803c802b0d0c1a2858d00320ce42b8806706d2002c0038003068a00040868009008e021c3ee87d70f961f8c4138117002a041c00d839d0b9e00f4452812311be02644b58119015e03dc1c58093023e2e942f1401b803600f200ac0090ae2019c1b48531002a055c012401b876a1f8c04388a511be026400d815702e1006619c83450032045c1a28003001608d400980070012229c3ef879b01fa01040bc8343068a04340058009114e1f743e984ab000e000449e81011fe2119c0a185310a762cbc01184310a9e3df409d900480330d141a1858d0002007419c8531068a04340058007003206c408b801f821a04fc06f812300910076001800b068a04340008007003203141a180410201006619c83430b72) (q (ReplayFast.packedGroup 3 0x619e80008023000c038400f80063072006c003183d002e00185a4801314f400040078a6e0002002c61900070d14000c7b719ba004c1a28015001a08c40058007000600040868339001e005c1a28015001a002c00383430006000400487df0f3601040de8004801f005c07e84330fbe1e6c3ee87d3001201042338179095606c42dc856f001d00160988023000a040403a80c50b7100361a283430b1a00042b88345002a08c400580070686000c0048339022e229c17287d71eca006c93a801d001a000c1a2810d00160054118800100120ce408b88a724ea001c2b887df0eae0b943378471023216e42df80110d5e) (ReplayFast.packedGroup 2 0xc1a180090016000407f8004800300041a1800a800300040068011000e003a008c733001b001c008800100190046003873d0002315a003c2e5000e002400288a50021001e0048005114e1f7c4008eed000e1cf4535400980121eca008c011000f001c3d9400f8e5e003a001c00307ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32905 : (runProg 6 (evenMask 217) (s32905,get4 s32905 0) p32905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h35 h64 h76 h79 h84 h92 h99 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z6911,(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z4547,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1761,Z5419,Z1761,Z1761⟩,⟨Z2613,Z6066,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7062,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z4722 u120 120),Z1088,Z1088⟩,⟨Z1968,(R Z5556 u120 120),Z1968,Z1968⟩,⟨Z2837,Z6252,Z2837,Z2837⟩⟩,⟨⟨Z459,Z4095,(R (R Z7241 u35 35) u99 99),Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4950,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5707 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4356,(R (R Z7550 u35 35) u99 99),Z683⟩,⟨Z1554,(R Z5267 u127 127),Z1554,Z1554⟩,⟨Z2407,(R Z5850 u120 120),Z2407,Z2407⟩,⟨Z3425,(R (R Z6741 u35 35) u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z6950,(R u65 Z27 65)⟩,⟨(R (R Z942 u20 20) u23 23),Z4595,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u108 Z1861 108),Z5446,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2668,Z6116,Z2668,Z2668⟩⟩,⟨⟨Z295,(R Z3986 u76 76),Z7090,Z295⟩,⟨Z1119,(R Z4768 u76 76),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z5584 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z2895 64),Z6304,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z500,Z4216,Z7296,Z500⟩,⟨(R Z1365 u28 28),Z5010,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5766,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6514,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4407,Z7637,(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5311 u120 120) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u64 Z2462 64),(R Z5869 u120 120),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3470,(R (R Z6786 u35 35) u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7002 u35 35) u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z1006 84),(R Z4646 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1899,Z5495,Z1899,Z1899⟩,⟨(R u84 Z2708 84),Z6160,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4018 u76 76),Z7147,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),(R (R Z4837 u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u8 8),(R Z5631 u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4256,(R (R Z7378 u35 35) u99 99),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 Z1433 92),(R Z5054 u120 120),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u108 Z2285 108),(R (R Z5787 u120 120) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 Z3289 64),(R (R Z6602 u35 35) u99 99),(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩,⟨⟨(R Z782 u8 8),(R Z4460 u120 120),(R (R Z7715 u35 35) u99 99),(R Z782 u8 8)⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5980,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R (R Z6832 u35 35) u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,Z7038,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u23 23),Z4688,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨Z2767,Z6200,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4046 u76 76) u127 127),Z7199,(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z4892 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6408,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4310 u127 127),(R (R Z7472 u35 35) u99 99),(R Z649 u79 79)⟩,⟨Z1496,Z5231,Z1496,Z1496⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨Z3357,Z6680,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R (R Z7818 u35 35) u99 99),(R u65 Z843 65)⟩,⟨Z1726,(R Z5400 u120 120),Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6022,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,Z6883,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z6918,(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4562,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨Z2644,Z6080,Z2644,Z2644⟩⟩,⟨⟨Z267,Z3931,Z7071,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4727 u120 120) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1973,Z5562,Z1973,Z1973⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6268 u35 35) u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z473,Z4116,Z7267,Z473⟩,⟨(R u92 Z1317 92),Z4955,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5730,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6474,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z689,Z4364,(R (R Z7571 u35 35) u99 99),Z689⟩,⟨Z1565,Z5290,Z1565,Z1565⟩,⟨Z2414,Z5855,Z2414,Z2414⟩,⟨Z3437,Z6750,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z6958,(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R Z4610 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1867 u99 99),Z5462,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2674,Z6124,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z313 7),(R Z3996 u76 76),Z7106,(R u7 Z313 7)⟩,⟨Z1125,(R Z4782 u76 76),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5595 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2901 u54 54),Z6318,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z515,Z4224,(R (R Z7313 u35 35) u99 99),Z515⟩,⟨(R u92 Z1373 92),(R Z5020 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u108 Z2221 108),Z5774,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3231,Z6528,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z720 7),Z4416,Z7662,(R u7 Z720 7)⟩,⟨(R u64 Z1615 64),Z5323,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u108 Z2481 108),Z5954,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3489,Z6794,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7011,(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4662 u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1908,Z5499,Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),Z6168,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4023 u76 76),(R (R Z7156 u35 35) u99 99),(R u71 Z364 71)⟩,⟨Z1197,(R (R Z4856 u76 76) u120 120),Z1197,Z1197⟩,⟨Z2071,(R Z5640 u120 120),Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6366,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,Z4267,(R (R Z7416 u35 35) u99 99),Z615⟩,⟨Z1447,Z5198,Z1447,Z1447⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5794,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3320,(R (R Z6634 u35 35) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z799,(R Z4467 u127 127),(R (R Z7769 u35 35) u99 99),Z799⟩,⟨(R u65 Z1694 65),(R Z5372 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z5994,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R (R Z6856 u35 35) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3839,Z7044,(R Z163 u8 8)⟩,⟨Z1060,(R Z4700 u120 120),Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),Z5517,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6210,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4059,Z7204,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z4899 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),(R Z5686 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R (R Z6422 u35 35) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z653,Z4318,Z7503,Z653⟩,⟨(R u126 Z1530 126),Z5235,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),(R Z5829 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6702,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4507,(R (R Z7824 u35 35) u99 99),(R u65 Z851 65)⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨Z2587,Z6034,Z2587,Z2587⟩,⟨Z3578,Z6889,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z6923,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R Z4580 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z5431,Z1837,Z1837⟩,⟨(R Z2660 u99 99),Z6096,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R Z271 u8 8),Z3966,Z7077,(R Z271 u8 8)⟩,⟨Z1107,(R Z4732 u127 127),Z1107,Z1107⟩,⟨Z1977,(R Z5571 u127 127),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6284,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4192,(R (R Z7273 u35 35) u99 99),(R Z487 u76 76)⟩,⟨Z1339,Z4968,Z1339,Z1339⟩,⟨(R u108 Z2175 108),(R Z5747 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3198 126),Z6488,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z699,Z4372,(R (R Z7605 u35 35) u99 99),Z699⟩,⟨(R Z1578 u23 23),Z5303,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2428,(R (R Z5861 u120 120) u127 127),Z2428,Z2428⟩,⟨Z3446,Z6758,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z6971,Z35⟩,⟨(R u84 Z997 84),Z4616,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨Z2683,Z6136,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z319 71),(R Z4004 u76 76),Z7112,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z4797 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z5614 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2945 57),Z6328,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4232,Z7330,(R (R Z541 u76 76) u79 79)⟩,⟨Z1384,(R Z5044 u120 120),Z1384,Z1384⟩,⟨(R u108 Z2269 108),Z5779,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6576 u35 35) u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z758,Z4430,(R (R Z7672 u35 35) u99 99),Z758⟩,⟨(R u92 Z1637 92),(R Z5337 u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u108 Z2491 108),Z5962,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3501,(R (R Z6811 u35 35) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7021 u35 35) u99 99),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4667,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1920,Z5504,Z1920,Z1920⟩,⟨Z2748,Z6178,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),(R Z4030 u76 76),Z7176,(R u71 Z368 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z4865 u76 76) u120 120),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2079 u120 120),(R Z5646 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2961 121),Z6380,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,Z4276,(R (R Z7437 u35 35) u99 99),Z623⟩,⟨(R (R Z1471 u30 30) u61 61),Z5214,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5804 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,(R (R Z6646 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4475,(R (R Z7780 u35 35) u99 99),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1706 u99 99),(R Z5381 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),(R (R Z6002 u35 35) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,Z6862,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3859,Z7048,(R Z189 u76 76)⟩,⟨Z1072,(R Z4711 u120 120),Z1072,Z1072⟩,⟨Z1953,Z5530,Z1953,Z1953⟩,⟨(R u126 Z2816 126),Z6224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4069,(R (R Z7220 u35 35) u99 99),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z4903 u76 76) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4331,Z7513,(R Z674 u46 46)⟩,⟨(R u126 Z1539 126),(R Z5244 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),(R Z5834 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6712,Z3385,Z3385⟩⟩,⟨⟨Z859,Z4526,(R (R Z7831 u35 35) u99 99),Z859⟩,⟨Z1752,(R Z5411 u127 127),Z1752,Z1752⟩,⟨Z2599,Z6046,Z2599,Z2599⟩,⟨Z3594,(R (R Z6894 u35 35) u99 99),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z6937,(R u65 Z23 65)⟩,⟨Z915,(R Z4586 u127 127),Z915,Z915⟩,⟨Z1857,Z5438,Z1857,Z1857⟩,⟨(R Z2664 u99 99),Z6108,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z290,(R Z3976 u76 76),Z7083,Z290⟩,⟨Z1112,(R Z4745 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z5580 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6294,Z2885,Z2885⟩⟩,⟨⟨Z491,Z4204,Z7278,Z491⟩,⟨Z1358,Z4983,Z1358,Z1358⟩,⟨Z2202,(R (R Z5751 u120 120) u127 127),Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z6504,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z4390,(R (R Z7616 u35 35) u99 99),Z703⟩,⟨Z1590,(R Z5307 u120 120),Z1590,Z1590⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5865 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3455,(R (R Z6772 u35 35) u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,Z6979,(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z4624,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,(R Z5485 u120 120),Z1885,Z1885⟩,⟨Z2695,Z6148,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),(R Z4011 u76 76),Z7123,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4824 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z5624 u127 127),Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z6344,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,Z4247,Z7337,Z548⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5050 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u108 Z2276 108),(R Z5783 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6592,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z774,Z4455,(R (R Z7698 u35 35) u99 99),Z774⟩,⟨(R u92 Z1644 92),(R Z5349 u120 120),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2504 u128 128),Z5972,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3519,(R (R Z6822 u35 35) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z7028,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4683 u120 120),Z1041,Z1041⟩,⟨Z1924,(R Z5508 u127 127),Z1924,Z1924⟩,⟨Z2758,Z6186,Z2758,Z2758⟩⟩,⟨⟨Z387,(R (R Z4039 u76 76) u120 120),Z7194,Z387⟩,⟨(R u84 Z1219 84),(R Z4881 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R Z5650 u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6396,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,Z4286,Z7467,Z635⟩,⟨Z1484,(R Z5221 u127 127),Z1484,Z1484⟩,⟨Z2334,(R Z5814 u120 120),Z2334,Z2334⟩,⟨Z3351,Z6656,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),Z4486,(R (R Z7798 u35 35) u99 99),(R u1 Z817 1)⟩,⟨Z1715,(R Z5389 u127 127),Z1715,Z1715⟩,⟨Z2556,Z6010,Z2556,Z2556⟩,⟨Z3564,(R (R Z6867 u35 35) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7054,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4718 u127 127),Z1076,Z1076⟩,⟨Z1960,(R Z5539 u120 120),Z1960,Z1960⟩,⟨Z2826,Z6236,Z2826,Z2826⟩⟩,⟨⟨Z450,Z4084,(R (R Z7231 u35 35) u99 99),Z450⟩,⟨(R u121 Z1280 121),(R Z4934 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z5701 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z6446,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4343,(R (R Z7539 u35 35) u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5260,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,(R (R Z6724 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R Z885 u20 20),Z4539,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R Z5415 u120 120),Z1757,Z1757⟩,⟨Z2608,Z6054,Z2608,Z2608⟩,⟨Z3611,Z6905,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,Z6912,(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z4548,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,Z5420,Z1762,Z1762⟩,⟨Z2620,Z6068,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3890,Z7065,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4723 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨Z2839,Z6260,Z2839,Z2839⟩⟩,⟨⟨Z461,(R Z4111 u120 120),(R (R Z7258 u35 35) u99 99),Z461⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4951 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5715,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R Z6466 u35 35) u99 99),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩⟩,⟨⟨Z684,(R Z4359 u120 120),(R (R Z7551 u35 35) u99 99),Z684⟩,⟨Z1557,Z5275,Z1557,Z1557⟩,⟨Z2409,(R (R Z5851 u120 120) u127 127),Z2409,Z2409⟩,⟨Z3427,Z6743,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R (R Z6952 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R Z943 u23 23),Z4599,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u108 Z1862 108),Z5452,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2669,Z6118,Z2669,Z2669⟩⟩,⟨⟨Z296,(R Z3988 u76 76),Z7095,Z296⟩,⟨Z1121,(R Z4773 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R (R Z5585 u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z2896 64),Z6306,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z503,Z4218,(R (R Z7300 u35 35) u99 99),Z503⟩,⟨(R u92 Z1368 92),Z5015,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5767 u127 127),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u64 Z3219 64),Z6516,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4408,(R (R Z7653 u35 35) u99 99),(R u7 Z714 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5312 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2463,(R (R Z5870 u120 120) u127 127),Z2463,Z2463⟩,⟨Z3471,Z6788,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7003,(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4651,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1902,(R Z5496 u120 120),Z1902,Z1902⟩,⟨(R Z2713 u120 120),Z6162,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4019 u76 76),(R (R Z7152 u35 35) u99 99),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R (R Z4846 u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5635 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,Z4260,(R (R Z7382 u35 35) u99 99),Z599⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5055 u120 120) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5788 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3317,(R (R Z6604 u35 35) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z783 u8 8),Z4462,(R (R Z7716 u35 35) u99 99),(R Z783 u8 8)⟩,⟨(R u1 Z1666 1),(R Z5362 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z5984,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,(R (R Z6849 u35 35) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z7039,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4691 u127 127),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z5513,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2769,Z6202,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4048 u76 76) u127 127),Z7200,(R u65 Z418 65)⟩,⟨Z1235,(R (R Z4893 u76 76) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R Z5677 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z6414,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,(R Z4311 u127 127),(R (R Z7473 u35 35) u99 99),Z650⟩,⟨Z1497,(R Z5232 u120 120),Z1497,Z1497⟩,⟨Z2346,(R Z5822 u127 127),Z2346,Z2346⟩,⟨Z3359,Z6682,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R Z4503 u120 120),(R (R Z7820 u35 35) u99 99),(R u65 Z845 65)⟩,⟨Z1729,(R Z5402 u127 127),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6024,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z6919,(R u1 Z16 1)⟩,⟨(R u84 Z903 84),Z4563,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5427,Z1830,Z1830⟩,⟨Z2646,Z6082,Z2646,Z2646⟩⟩,⟨⟨(R Z268 u8 8),Z3939,Z7073,(R Z268 u8 8)⟩,⟨Z1103,(R (R Z4728 u120 120) u127 127),Z1103,Z1103⟩,⟨Z1974,(R Z5563 u120 120),Z1974,Z1974⟩,⟨(R (R Z2873 u120 120) u127 127),Z6272,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z483,(R Z4118 u127 127),Z7270,Z483⟩,⟨Z1322,(R Z4963 u120 120),Z1322,Z1322⟩,⟨(R u108 Z2164 108),Z5741,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6476,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z690,(R Z4366 u127 127),Z7572,Z690⟩,⟨Z1566,Z5296,Z1566,Z1566⟩,⟨Z2415,(R Z5856 u127 127),Z2415,Z2415⟩,⟨Z3441,Z6753,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z6960,(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R Z4611 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z5463 u127 127),Z1871,Z1871⟩,⟨Z2677,Z6126,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z315 7),(R Z3998 u76 76),Z7107,(R u7 Z315 7)⟩,⟨Z1126,(R (R Z4783 u76 76) u127 127),Z1126,Z1126⟩,⟨Z2030,(R Z5597 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6320,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4226,Z7314,Z519⟩,⟨(R u92 Z1374 92),Z5027,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u108 Z2222 108),(R Z5776 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3237 u61 61),Z6530,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4420 u127 127),(R (R Z7667 u35 35) u99 99),(R u7 Z722 7)⟩,⟨(R u64 Z1616 64),(R Z5324 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u108 Z2485 108),Z5956,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R (R Z7016 u35 35) u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),(R Z4663 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1911,(R Z5500 u120 120),Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),Z6170,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4026 u76 76),(R (R Z7157 u35 35) u99 99),(R u71 Z365 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z4857 u76 76),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2074,Z5641,Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6368,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z618,Z4268,Z7422,Z618⟩,⟨Z1461,(R Z5205 u120 120),Z1461,Z1461⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5795 u127 127),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3322,(R (R Z6636 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z800,(R Z4468 u127 127),Z7774,Z800⟩,⟨(R u65 Z1695 65),Z5376,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6857,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3840,Z7045,(R (R Z164 u8 8) u20 20)⟩,⟨Z1062,Z4704,Z1062,Z1062⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5518 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6212,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4060,(R (R Z7208 u35 35) u99 99),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R (R Z4900 u76 76) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R (R Z6424 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z654,Z4320,(R (R Z7505 u35 35) u99 99),Z654⟩,⟨(R u126 Z1533 126),Z5236,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),(R Z5831 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,Z6704,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z853 65),Z4508,(R (R Z7825 u35 35) u99 99),(R u65 Z853 65)⟩,⟨Z1744,(R Z5407 u127 127),Z1744,Z1744⟩,⟨Z2589,Z6036,Z2589,Z2589⟩,⟨Z3589,Z6890,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R (R Z6925 u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z908,Z4582,Z908,Z908⟩,⟨(R (R Z1839 u35 35) u44 44),Z5432,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2661,Z6100,Z2661,Z2661⟩⟩,⟨⟨Z272,Z3967,Z7079,Z272⟩,⟨Z1108,(R Z4734 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5573,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z6286,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4196,(R (R Z7275 u35 35) u99 99),(R Z488 u76 76)⟩,⟨Z1341,Z4971,Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z5748,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3199 126),Z6490,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z700,Z4376,(R (R Z7612 u35 35) u99 99),Z700⟩,⟨(R Z1579 u23 23),(R Z5304 u120 120),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2429,(R Z5862 u127 127),Z2429,Z2429⟩,⟨Z3447,Z6759,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z6973,(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4618 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨(R Z2689 u20 20),Z6138,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4006 u76 76),Z7113,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z4798 u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5615,Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6330,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4239,Z7332,(R Z543 u76 76)⟩,⟨Z1393,(R Z5046 u127 127),Z1393,Z1393⟩,⟨(R u108 Z2271 108),(R Z5780 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6580,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z761,Z4434,Z7676,Z761⟩,⟨(R u92 Z1638 92),Z5338,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u108 Z2493 108),Z5964,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3503,Z6816,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7024,(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z4668,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1921,(R Z5505 u127 127),Z1921,Z1921⟩,⟨Z2749,Z6180,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z369 71),(R Z4032 u76 76),(R (R Z7181 u35 35) u99 99),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z4866 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2080 u120 120),(R Z5647 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2962 121),Z6382,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4278,(R (R Z7454 u35 35) u99 99),Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5218,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5805,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3331,(R (R Z6648 u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4476,(R (R Z7781 u35 35) u99 99),(R (R Z809 u76 76) u79 79)⟩,⟨Z1712,Z5382,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z6004 u35 35) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R (R Z6863 u35 35) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z7050,Z194⟩,⟨Z1073,(R Z4712 u120 120),Z1073,Z1073⟩,⟨Z1954,(R Z5531 u127 127),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z6226,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4075,Z7225,Z436⟩,⟨(R u121 Z1276 121),Z4921,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z5697 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4335,(R (R Z7515 u35 35) u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z5257 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z5835 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6717,Z3386,Z3386⟩⟩,⟨⟨Z864,Z4527,(R (R Z7832 u35 35) u99 99),Z864⟩,⟨Z1753,(R Z5412 u120 120),Z1753,Z1753⟩,⟨Z2602,Z6048,Z2602,Z2602⟩,⟨Z3595,Z6896,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R Z6939 u35 35) u99 99),(R u65 Z24 65)⟩,⟨Z917,(R Z4587 u127 127),Z917,Z917⟩,⟨(R u108 Z1858 108),Z5439,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2665 u99 99),Z6110,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z291,(R Z3982 u76 76),Z7084,Z291⟩,⟨Z1114,(R (R Z4748 u76 76) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5581 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2886 64),Z6296,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4207,Z7292,(R Z492 u76 76)⟩,⟨Z1361,Z4987,Z1361,Z1361⟩,⟨Z2208,(R Z5752 u127 127),Z2208,Z2208⟩,⟨(R u126 Z3207 126),(R (R Z6506 u35 35) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z704,Z4392,(R (R Z7617 u35 35) u99 99),Z704⟩,⟨(R Z1600 u79 79),Z5308,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5866 u120 120),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3456,Z6779,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,Z6983,(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),(R Z4639 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1888,Z5486,Z1888,Z1888⟩,⟨(R u84 Z2696 84),Z6150,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4012 u76 76),(R (R Z7138 u35 35) u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z4825 u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u8 8),Z5625,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z551,Z4248,(R (R Z7346 u35 35) u99 99),Z551⟩,⟨(R u92 Z1427 92),(R Z5051 u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u108 Z2279 108),Z5784,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6594,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z777,Z4456,(R (R Z7705 u35 35) u99 99),Z777⟩,⟨Z1646,(R Z5351 u127 127),Z1646,Z1646⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3521,Z6823,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,Z7029,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u23 23),(R Z4684 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1925,Z5509,Z1925,Z1925⟩,⟨Z2761,Z6188,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4040 u76 76) u120 120),(R (R Z7195 u35 35) u99 99),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z4882 u76 76) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),(R (R Z5651 u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6398,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z644,(R Z4303 u120 120),(R (R Z7468 u35 35) u99 99),Z644⟩,⟨Z1485,Z5222,Z1485,Z1485⟩,⟨Z2336,(R (R Z5815 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3352,Z6664,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4487,(R (R Z7800 u35 35) u99 99),(R u1 Z823 1)⟩,⟨Z1717,(R Z5394 u120 120),Z1717,Z1717⟩,⟨Z2560,Z6012,Z2560,Z2560⟩,⟨Z3566,(R (R Z6868 u35 35) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7056,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4719 u127 127),Z1077,Z1077⟩,⟨Z1962,Z5540,Z1962,Z1962⟩,⟨Z2827,Z6240,Z2827,Z2827⟩⟩,⟨⟨Z452,Z4087,Z7232,Z452⟩,⟨Z1282,Z4935,Z1282,Z1282⟩,⟨Z2131,Z5703,Z2131,Z2131⟩,⟨(R u121 Z3059 121),Z6448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,Z4344,Z7541,Z679⟩,⟨(R u126 Z1546 126),Z5261,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3413,Z6725,Z3413,Z3413⟩⟩,⟨⟨(R Z887 u20 20),Z4540,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,(R (R Z5416 u120 120) u127 127),Z1758,Z1758⟩,⟨Z2610,Z6056,Z2610,Z2610⟩,⟨Z3613,Z6906,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,Z6914,(R u1 Z6 1)⟩,⟨Z897,(R Z4551 u127 127),Z897,Z897⟩,⟨Z1763,Z5421,Z1763,Z1763⟩,⟨(R Z2634 u35 35),(R (R Z6074 u35 35) u99 99),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z247,(R Z3895 u76 76),Z7067,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4724 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1971,Z5559,Z1971,Z1971⟩,⟨Z2863,Z6264,Z2863,Z2863⟩⟩,⟨⟨Z462,Z4113,(R (R Z7265 u35 35) u99 99),Z462⟩,⟨(R (R Z1313 u30 30) u58 58),Z4952,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5723,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R Z6468 u35 35) u99 99),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z686,(R Z4360 u120 120),Z7554,Z686⟩,⟨Z1559,Z5283,Z1559,Z1559⟩,⟨Z2412,(R Z5852 u127 127),Z2412,Z2412⟩,⟨Z3428,Z6745,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z6953,(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z4600,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1863,(R Z5453 u127 127),Z1863,Z1863⟩,⟨Z2671,Z6120,Z2671,Z2671⟩⟩,⟨⟨Z297,(R Z3990 u76 76),Z7096,Z297⟩,⟨Z1123,(R Z4774 u76 76),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5586 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6308,Z2897,Z2897⟩⟩,⟨⟨Z509,Z4219,Z7308,Z509⟩,⟨(R u92 Z1370 92),(R Z5018 u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 Z2216 108),(R Z5771 u120 120),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 Z3220 64),Z6524,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4411 u120 120),Z7654,(R u7 Z716 7)⟩,⟨Z1606,Z5319,Z1606,Z1606⟩,⟨(R u64 Z2464 64),(R Z5871 u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3472,Z6790,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7007,(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z4659,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1903,Z5497,Z1903,Z1903⟩,⟨Z2719,Z6164,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R Z4020 u76 76),(R (R Z7153 u35 35) u99 99),(R u71 Z362 71)⟩,⟨Z1177,(R (R Z4848 u76 76) u127 127),Z1177,Z1177⟩,⟨Z2061,(R Z5637 u127 127),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z606,Z4264,Z7399,Z606⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5056 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5790,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3318,(R (R Z6630 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z784 u8 8),Z4464,(R (R Z7717 u35 35) u99 99),(R Z784 u8 8)⟩,⟨(R Z1680 u35 35),(R Z5370 u120 120),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u57 Z2524 57),Z5986,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3531,Z6851,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z7041,Z141⟩,⟨Z1054,Z4696,Z1054,Z1054⟩,⟨(R Z1946 u46 46),Z5514,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R (R Z6206 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z421 65),Z4055,Z7201,(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z4895 u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z5679 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z6416,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4312 u127 127),Z7488,(R Z651 u79 79)⟩,⟨Z1498,Z5233,Z1498,Z1498⟩,⟨Z2347,(R Z5827 u127 127),Z2347,Z2347⟩,⟨Z3372,Z6684,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),(R Z4504 u120 120),(R (R Z7821 u35 35) u99 99),(R u65 Z847 65)⟩,⟨Z1735,Z5403,Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z6028,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3574,Z6885,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,Z6920,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z4575,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R Z5428 u120 120),Z1831,Z1831⟩,⟨Z2652,Z6092,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u8 8),Z3947,Z7074,(R Z269 u8 8)⟩,⟨Z1105,(R Z4730 u127 127),Z1105,Z1105⟩,⟨Z1975,(R Z5565 u127 127),Z1975,Z1975⟩,⟨(R Z2874 u120 120),Z6274,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z484,(R Z4119 u127 127),Z7271,Z484⟩,⟨(R u92 Z1326 92),(R Z4965 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2166 108),(R Z5744 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6484,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z692,(R Z4368 u127 127),(R (R Z7581 u35 35) u99 99),Z692⟩,⟨(R Z1574 u23 23),Z5299,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2423,(R Z5859 u127 127),Z2423,Z2423⟩,⟨Z3443,Z6756,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R (R Z6964 u35 35) u99 99),(R u65 Z33 65)⟩,⟨Z958,(R Z4612 u120 120),Z958,Z958⟩,⟨Z1873,Z5471,Z1873,Z1873⟩,⟨Z2678,Z6128,Z2678,Z2678⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4000 u76 76),Z7109,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1127,(R Z4793 u76 76),Z1127,Z1127⟩,⟨Z2031,Z5601,Z2031,Z2031⟩,⟨(R u57 Z2940 57),(R (R Z6322 u35 35) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,Z4227,Z7320,Z535⟩,⟨(R u92 Z1375 92),Z5034,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 Z2225 108),Z5777,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6532,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4422,(R (R Z7668 u35 35) u99 99),(R u7 Z723 7)⟩,⟨(R u64 Z1626 64),Z5325,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u108 Z2487 108),Z5958,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R (R Z7017 u35 35) u99 99),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4664 u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1914,(R Z5502 u127 127),Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z6172,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4027 u76 76),Z7160,(R u71 Z366 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z4858 u76 76) u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2077 u120 120),Z5643,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2959 121),(R (R Z6374 u35 35) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z620,Z4271,(R (R Z7427 u35 35) u99 99),Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5206,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z5796,Z2295,Z2295⟩,⟨Z3325,(R (R Z6642 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z804,Z4471,(R (R Z7776 u35 35) u99 99),Z804⟩,⟨(R u65 Z1703 65),(R Z5379 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6858,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3854,(R (R Z7046 u35 35) u99 99),(R (R Z166 u8 8) u20 20)⟩,⟨Z1067,(R Z4707 u127 127),Z1067,Z1067⟩,⟨Z1951,(R Z5520 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2807 126),Z6214,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4063,Z7210,(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z4901 u76 76) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,Z4322,Z7506,Z657⟩,⟨(R u126 Z1535 126),Z5239,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),(R Z5832 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6708,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4515,(R (R Z7826 u35 35) u99 99),(R u65 Z854 65)⟩,⟨Z1746,(R Z5409 u120 120),Z1746,Z1746⟩,⟨Z2590,Z6040,Z2590,Z2590⟩,⟨Z3591,Z6892,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z6926,(R u65 Z21 65)⟩,⟨Z909,Z4583,Z909,Z909⟩,⟨(R Z1844 u44 44),Z5433,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2662 u99 99),Z6102,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z287,(R Z3974 u76 76),Z7080,Z287⟩,⟨Z1109,(R Z4736 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z5577,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2883 64),Z6288,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4197,(R (R Z7276 u35 35) u99 99),(R Z489 u76 76)⟩,⟨Z1352,(R Z4976 u120 120),Z1352,Z1352⟩,⟨Z2187,(R Z5749 u127 127),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6492,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z701,Z4384,(R (R Z7613 u35 35) u99 99),Z701⟩,⟨Z1580,Z5305,Z1580,Z1580⟩,⟨Z2432,(R Z5863 u120 120),Z2432,Z2432⟩,⟨Z3449,Z6761,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R Z6975 u35 35) u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R Z4620 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1882,(R Z5480 u127 127),Z1882,Z1882⟩,⟨(R Z2691 u20 20),(R (R Z6142 u35 35) u99 99),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4007 u76 76),Z7119,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z4805 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R Z5616 u127 127),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z6340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4240,Z7334,(R (R Z544 u76 76) u79 79)⟩,⟨(R u92 Z1421 92),Z5047,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u108 Z2273 108),Z5781,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6582,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z770,Z4436,Z7680,Z770⟩,⟨Z1640,Z5340,Z1640,Z1640⟩,⟨Z2495,Z5968,Z2495,Z2495⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7025,(R u65 Z71 65)⟩,⟨Z1023,(R Z4671 u127 127),Z1023,Z1023⟩,⟨Z1922,(R Z5506 u120 120),Z1922,Z1922⟩,⟨Z2755,Z6182,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z4036 u76 76),Z7188,(R u71 Z370 71)⟩,⟨Z1210,(R (R Z4867 u76 76) u127 127),Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z5648,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2963 121),Z6392,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4279,(R (R Z7461 u35 35) u99 99),Z631⟩,⟨Z1476,(R Z5219 u120 120),Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5806 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,(R (R Z6650 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z811,Z4478,Z7789,Z811⟩,⟨Z1713,(R Z5387 u120 120),Z1713,Z1713⟩,⟨(R u121 Z2550 121),Z6006,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3551,(R (R Z6864 u35 35) u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z7051,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z4715,Z1074,Z1074⟩,⟨Z1956,Z5534,Z1956,Z1956⟩,⟨(R Z2821 u120 120),Z6228,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z440,Z4079,Z7226,Z440⟩,⟨(R u121 Z1277 121),Z4923,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z5699 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6442,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4340,(R (R Z7532 u35 35) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5258,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),(R (R Z5836 u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨Z869,Z4528,Z7840,Z869⟩,⟨Z1755,Z5413,Z1755,Z1755⟩,⟨Z2605,Z6050,Z2605,Z2605⟩,⟨Z3609,Z6901,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z6946,(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z4591,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u108 Z1859 108),(R Z5440 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2666,Z6112,Z2666,Z2666⟩⟩,⟨⟨Z293,(R Z3983 u76 76),(R (R Z7088 u35 35) u99 99),Z293⟩,⟨Z1116,(R Z4749 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z5582,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2887 64),Z6298,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z493,Z4211,Z7293,Z493⟩,⟨(R Z1363 u28 28),(R Z4990 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5759,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u126 Z3208 126),(R (R Z6508 u35 35) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4396,Z7634,(R u7 Z707 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5309 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5867 u120 120) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3458,Z6782,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z6985 u35 35) u99 99),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4644,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1893,(R Z5487 u127 127),Z1893,Z1893⟩,⟨(R u84 Z2702 84),Z6152,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4014 u76 76),Z7143,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z4835 u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u8 8),(R Z5629 u120 120),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z557,(R Z4251 u127 127),(R (R Z7370 u35 35) u99 99),Z557⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5052,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u108 Z2280 108),(R Z5785 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6596,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z779 u8 8),(R Z4458 u120 120),(R (R Z7712 u35 35) u99 99),(R Z779 u8 8)⟩,⟨(R u92 Z1649 92),Z5355,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u57 Z2509 57),Z5976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z6827,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7036,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u23 23),Z4686,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1928,Z5510,Z1928,Z1928⟩,⟨Z2764,Z6190,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u76 76),Z7196,(R u1 Z392 1)⟩,⟨Z1222,(R Z4889 u76 76),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z5652 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6400,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4304 u120 120),(R (R Z7469 u35 35) u99 99),(R Z646 u79 79)⟩,⟨Z1487,Z5224,Z1487,Z1487⟩,⟨Z2342,(R Z5816 u127 127),Z2342,Z2342⟩,⟨Z3353,Z6668,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),Z4491,(R (R Z7801 u35 35) u99 99),(R u1 Z825 1)⟩,⟨Z1723,Z5395,Z1723,Z1723⟩,⟨Z2563,Z6018,Z2563,Z2563⟩,⟨Z3568,Z6869,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7057,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z4720 u127 127),Z1079,Z1079⟩,⟨Z1963,Z5549,Z1963,Z1963⟩,⟨Z2830,Z6244,Z2830,Z2830⟩⟩,⟨⟨Z453,Z4091,Z7236,Z453⟩,⟨Z1288,Z4946,Z1288,Z1288⟩,⟨Z2136,(R Z5705 u120 120),Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z6450,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,Z4348,(R (R Z7546 u35 35) u99 99),Z680⟩,⟨Z1547,(R Z5265 u120 120),Z1547,Z1547⟩,⟨Z2402,(R Z5842 u127 127),Z2402,Z2402⟩,⟨Z3422,Z6728,Z3422,Z3422⟩⟩,⟨⟨(R Z888 u20 20),(R Z4543 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1759,(R Z5417 u127 127),Z1759,Z1759⟩,⟨Z2611,Z6058,Z2611,Z2611⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z6917,(R u1 Z7 1)⟩,⟨Z899,Z4554,Z899,Z899⟩,⟨Z1764,Z5423,Z1764,Z1764⟩,⟨Z2640,(R (R Z6076 u35 35) u99 99),Z2640,Z2640⟩⟩,⟨⟨Z265,Z3915,Z7070,Z265⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4726 u120 120) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,Z5560,Z1972,Z1972⟩,⟨Z2864,(R (R Z6266 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨Z464,Z4114,Z7266,Z464⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4953,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5724 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6472,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z687,Z4362,Z7556,Z687⟩,⟨Z1560,(R Z5284 u127 127),Z1560,Z1560⟩,⟨Z2413,(R Z5854 u120 120),Z2413,Z2413⟩,⟨Z3433,Z6746,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z6954,(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z4604,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1864 108),(R Z5461 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2672,Z6122,Z2672,Z2672⟩⟩,⟨⟨Z298,(R Z3992 u76 76),(R (R Z7100 u35 35) u99 99),Z298⟩,⟨Z1124,(R (R Z4781 u76 76) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z5590,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2898 64),Z6316,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z514,Z4220,Z7309,Z514⟩,⟨(R u92 Z1372 92),Z5019,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 Z2219 108),(R Z5773 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 Z3221 64),Z6526,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4412 u120 120),(R (R Z7660 u35 35) u99 99),(R u7 Z719 7)⟩,⟨Z1614,Z5320,Z1614,Z1614⟩,⟨(R u64 Z2474 64),(R (R Z5872 u120 120) u127 127),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3473,Z6791,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R (R Z7009 u35 35) u99 99),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4660,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1905,(R Z5498 u127 127),Z1905,Z1905⟩,⟨Z2735,Z6166,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R Z4022 u76 76),(R (R Z7155 u35 35) u99 99),(R u71 Z363 71)⟩,⟨Z1182,(R Z4853 u76 76),Z1182,Z1182⟩,⟨Z2067,Z5639,Z2067,Z2067⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,Z4266,(R (R Z7404 u35 35) u99 99),Z609⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5197,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z5793 u120 120),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3319,(R (R Z6632 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z798,(R Z4466 u127 127),Z7725,Z798⟩,⟨(R u65 Z1692 65),Z5371,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z5988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,Z6855,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3837,Z7042,(R (R Z162 u8 8) u20 20)⟩,⟨Z1058,(R Z4699 u120 120),Z1058,Z1058⟩,⟨(R (R Z1948 u46 46) u54 54),Z5516,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2771,(R (R Z6208 u35 35) u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z422 65),Z4056,Z7203,(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z4898 u76 76) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z5685,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z6418,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,Z4316,(R (R Z7494 u35 35) u99 99),Z652⟩,⟨Z1499,(R Z5234 u127 127),Z1499,Z1499⟩,⟨(R u126 Z2377 126),Z5828,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6688,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R (R Z7822 u35 35) u99 99),(R u65 Z849 65)⟩,⟨Z1736,(R Z5405 u120 120),Z1736,Z1736⟩,⟨(R (R Z2586 u54 54) u58 58),Z6032,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3575,Z6887,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z6921,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z4579 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,Z5429,Z1834,Z1834⟩,⟨Z2657,Z6094,Z2657,Z2657⟩⟩,⟨⟨(R Z270 u8 8),(R Z3963 u120 120),(R (R Z7075 u35 35) u99 99),(R Z270 u8 8)⟩,⟨Z1106,(R Z4731 u127 127),Z1106,Z1106⟩,⟨Z1976,Z5568,Z1976,Z1976⟩,⟨(R (R Z2875 u120 120) u127 127),Z6276,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z485,(R Z4120 u127 127),(R (R Z7272 u35 35) u99 99),Z485⟩,⟨(R u92 Z1328 92),Z4966,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2173 108),(R Z5746 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3197 126),Z6486,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z695,Z4369,(R (R Z7598 u35 35) u99 99),Z695⟩,⟨(R Z1577 u23 23),Z5301,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2425,(R Z5860 u120 120),Z2425,Z2425⟩,⟨Z3445,(R (R Z6757 u35 35) u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z6969,(R u65 Z34 65)⟩,⟨Z969,Z4614,Z969,Z969⟩,⟨Z1874,(R Z5472 u127 127),Z1874,Z1874⟩,⟨Z2680,Z6134,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),(R Z4002 u76 76),(R (R Z7111 u35 35) u99 99),(R u71 Z318 71)⟩,⟨Z1128,(R (R Z4796 u76 76) u120 120),Z1128,Z1128⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨(R u57 Z2941 57),(R (R Z6324 u35 35) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4228,(R (R Z7325 u35 35) u99 99),(R (R Z540 u76 76) u79 79)⟩,⟨(R u92 Z1377 92),(R Z5035 u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2241 u99 99),(R Z5778 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6574 u35 35) u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4427,(R (R Z7671 u35 35) u99 99),(R u7 Z725 7)⟩,⟨(R u92 Z1633 92),Z5336,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2489,Z5960,Z2489,Z2489⟩,⟨Z3500,(R (R Z6799 u35 35) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R (R Z7020 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4666,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1919,(R Z5503 u120 120),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6176,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4028 u76 76),Z7172,(R u71 Z367 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z4862 u76 76),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2078,(R Z5644 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2960 121),(R (R Z6376 u35 35) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z621,Z4275,Z7433,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5211,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z5800,Z2310,Z2310⟩,⟨Z3326,(R (R Z6644 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4474,(R (R Z7777 u35 35) u99 99),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1704 65),Z5380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6000,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z6861,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3858,Z7047,(R u84 Z186 84)⟩,⟨Z1070,(R Z4708 u127 127),Z1070,Z1070⟩,⟨Z1952,Z5524,Z1952,Z1952⟩,⟨(R u126 Z2815 126),Z6216,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4068,Z7214,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5695 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6430,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4328,Z7509,Z663⟩,⟨(R u126 Z1536 126),Z5243,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z5833,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6710,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z4519,(R (R Z7830 u35 35) u99 99),(R u65 Z856 65)⟩,⟨Z1750,Z5410,Z1750,Z1750⟩,⟨Z2598,Z6044,Z2598,Z2598⟩,⟨Z3593,Z6893,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z6934,(R u65 Z22 65)⟩,⟨Z910,Z4584,Z910,Z910⟩,⟨(R u108 Z1855 108),Z5435,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2663 u99 99),Z6104,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z288,(R Z3975 u76 76),Z7082,Z288⟩,⟨Z1110,(R Z4737 u76 76),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z5578 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z6292,Z2884,Z2884⟩⟩,⟨⟨(R Z490 u76 76),Z4200,(R (R Z7277 u35 35) u99 99),(R Z490 u76 76)⟩,⟨Z1355,(R Z4978 u127 127),Z1355,Z1355⟩,⟨Z2189,(R Z5750 u120 120),Z2189,Z2189⟩,⟨(R u126 Z3205 126),Z6500,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z702,Z4388,(R (R Z7615 u35 35) u99 99),Z702⟩,⟨Z1581,(R Z5306 u127 127),Z1581,Z1581⟩,⟨Z2438,Z5864,Z2438,Z2438⟩,⟨Z3454,Z6762,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z6976,(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4623,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1883,Z5484,Z1883,Z1883⟩,⟨Z2694,(R (R Z6144 u35 35) u99 99),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),(R Z4010 u76 76),(R (R Z7121 u35 35) u99 99),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z4823 u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,(R Z5622 u120 120),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6342,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z547,(R Z4243 u120 120),(R (R Z7336 u35 35) u99 99),Z547⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5048 u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u108 Z2274 108),(R Z5782 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6584,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z771,Z4452,Z7685,Z771⟩,⟨(R u92 Z1643 92),Z5348,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u108 Z2498 108),Z5970,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3517,Z6821,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3805,Z7026,Z88⟩,⟨Z1032,Z4676,Z1032,Z1032⟩,⟨Z1923,(R (R Z5507 u120 120) u127 127),Z1923,Z1923⟩,⟨Z2757,Z6184,Z2757,Z2757⟩⟩,⟨⟨Z386,(R (R Z4038 u76 76) u120 120),Z7191,Z386⟩,⟨(R u84 Z1213 84),(R (R Z4880 u76 76) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u120 120),(R Z5649 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2964 121),Z6394,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z632,Z4284,Z7466,Z632⟩,⟨Z1481,Z5220,Z1481,Z1481⟩,⟨(R (R Z2320 u46 46) u61 61),Z5812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,(R (R Z6652 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4480,(R (R Z7797 u35 35) u99 99),(R u1 Z814 1)⟩,⟨Z1714,Z5388,Z1714,Z1714⟩,⟨(R u121 Z2551 121),Z6008,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,(R (R Z6866 u35 35) u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7052,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z4716,Z1075,Z1075⟩,⟨Z1957,Z5536,Z1957,Z1957⟩,⟨Z2825,Z6232,Z2825,Z2825⟩⟩,⟨⟨Z446,Z4083,Z7227,Z446⟩,⟨(R u121 Z1279 121),Z4927,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6444,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4342,Z7533,(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5259,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z5837 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z6720,Z3390,Z3390⟩⟩,⟨⟨Z882,Z4532,Z7852,Z882⟩,⟨Z1756,(R Z5414 u127 127),Z1756,Z1756⟩,⟨Z2607,Z6052,Z2607,Z2607⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z6947,(R u65 Z26 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z4594,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1860,(R Z5442 u127 127),Z1860,Z1860⟩,⟨Z2667,Z6114,Z2667,Z2667⟩⟩,⟨⟨Z294,(R Z3984 u76 76),Z7089,Z294⟩,⟨Z1118,(R (R Z4750 u76 76) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z5583 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,Z6300,Z2888,Z2888⟩⟩,⟨⟨Z497,Z4215,Z7295,Z497⟩,⟨(R Z1364 u28 28),(R Z5009 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5765 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3209 126),Z6512,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4405,(R (R Z7636 u35 35) u99 99),(R u7 Z710 7)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5310 u120 120),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2454,(R Z5868 u127 127),Z2454,Z2454⟩,⟨Z3469,Z6785,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z6986,(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4645 u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1895,Z5490,Z1895,Z1895⟩,⟨(R u84 Z2707 84),Z6158,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4015 u76 76),(R (R Z7145 u35 35) u99 99),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z4836 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u8 8),Z5630,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4252 u127 127),(R (R Z7377 u35 35) u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5053 u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2282 108),(R Z5786 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6600,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z780 u8 8),(R Z4459 u120 120),(R (R Z7713 u35 35) u99 99),(R Z780 u8 8)⟩,⟨(R Z1656 u128 128),(R Z5360 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6828,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7037,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z4687,Z1048,Z1048⟩,⟨Z1931,Z5511,Z1931,Z1931⟩,⟨Z2766,Z6192,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z398 1),(R Z4044 u76 76),Z7197,(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R (R Z4891 u76 76) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2091 57),Z5661,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6404,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4308,(R (R Z7471 u35 35) u99 99),(R Z647 u79 79)⟩,⟨Z1495,Z5227,Z1495,Z1495⟩,⟨Z2344,Z5817,Z2344,Z2344⟩,⟨Z3355,Z6672,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z827 1),Z4492,(R (R Z7802 u35 35) u99 99),(R u1 Z827 1)⟩,⟨Z1724,(R Z5396 u127 127),Z1724,Z1724⟩,⟨Z2576,Z6020,Z2576,Z2576⟩,⟨Z3569,Z6873,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R (R Z7061 u35 35) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z4721 u120 120),Z1082,Z1082⟩,⟨Z1966,(R Z5550 u127 127),Z1966,Z1966⟩,⟨Z2836,Z6248,Z2836,Z2836⟩⟩,⟨⟨Z456,Z4094,Z7237,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4949 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R (R Z5706 u120 120) u127 127),Z2145,Z2145⟩,⟨(R Z3069 u127 127),Z6452,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z681,Z4352,(R (R Z7547 u35 35) u99 99),Z681⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2404,(R Z5849 u127 127),Z2404,Z2404⟩,⟨Z3424,Z6737,Z3424,Z3424⟩⟩,⟨⟨(R u84 Z891 84),(R Z4544 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,Z5418,Z1760,Z1760⟩,⟨Z2612,Z6060,Z2612,Z2612⟩,⟨Z3627,(R (R Z6910 u35 35) u99 99),Z3627,Z3627⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32905 ok32905)
