import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 8191327254005001420868) (lf 90117)) (node (lf 8486285992611741450374) (lf 119852807651372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 1117024657037197370) (lf 7449747535) (lf 7449747535)) (node (lf 130857655943338) (lf 693629116385280008) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 1053942377691824182) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1117021358502264876) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 1144042956669141056) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 6051207673089068548108) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732671016) (lf 1080980466318344244) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 794701) (lf 8634085144969901506636) (lf 794701) (lf 794701)) (node (lf 3162391) (lf 7305676349792728727578) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 92362869473320) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 9150503894947532996662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 8855464095949909688410) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 7453376409769309945894) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 9060220972) (lf 8781650096957661364312) (lf 1597575)) (node (lf 2751766537) (lf 4295442476) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 1008918473160097856) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 7305658325498614562824) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 112159246352448) (lf 1695889) (lf 1695889)) (node (lf 132503030849705) (lf 1144014369366392884) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 1117009263874179144) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 8781442889593360089100) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1117010364392734806) (lf 14429905047) (lf 14429905047)) (node (lf 69823216705583) (lf 1117012562409111604) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 8634040113371674230868) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 792721502327144480) (lf 3227941) (lf 3227941))) (node (node (lf 1297089473536073758) (lf 92363272175656) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 48933166964745) (lf 8634058111277509328950) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 9371981940512506298464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 7305766430581369323562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 112159246352436) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 116553870278700) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 981902372551442496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372022478413690945710) (lf 7231916385199915925512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731785) (lf 126452897726528) (lf 2214731785) (lf 2214731785)) (node (lf 3557187621) (lf 125351036977204) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 1117015860944044104) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 8781505944386189901844) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118757994446996) (lf 1144034161180262490) (lf 118757994446996) (lf 118757994446996)) (node (lf 13356277955) (lf 1144040757645852724) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 8855473099850629562452) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375413) (lf 8191102056431446442020) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 1026913080728682536) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 9372062982216054931510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 9150666053121420951658) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506539) (lf 1071950177185366058) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740061023700435124228) (lf 131950724382772) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510458380) (lf 1035944469373550636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 1035951066443415616) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8191237149027105013768) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 123154631229512) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 139646433034292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107521051) (lf 8265096220299510841420) (lf 6107521051) (lf 6107521051)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 1117019160754192486) (lf 1319067) (lf 1319067)) (node (lf 125907840311491) (lf 981884780365217846) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 9150593984532266614870) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473729) (lf 8191327236412815376420) (lf 3473729) (lf 3473729))) (node (node (lf 92370051022980) (lf 9150593959243499175976) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388921925) (lf 1035940071326974010) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 7231799291609604079624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3252619) (lf 7969885257028256448574) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 92368305291304) (lf 7969930297422576746566) (lf 548871)) (node (lf 26940786663461) (lf 128649974415404) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 117653516124224) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 720650714149552136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797121270329483274) (lf 1144014370239397942) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040452263) (lf 100059853537332) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 954875276826345544) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 7010501415318493364236) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1080980467862077524) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814563866) (lf 1008923970718318644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 9150611993433217990732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 882790196339834906) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 954855485616848936) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 8412670160794827784246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 55531981545509) (lf 9150621008329054142554) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 8781559997477323096102) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 119856096297004) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 139646432919596) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192781) (lf 1080976068271767616) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485287) (lf 8191102041038283653128) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302663) (lf 117656804573248) (lf 1302663) (lf 1302663)) (node (lf 1080961229026295952) (lf 116553870164020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571222) (lf 1035945568885194824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040054) (lf 882782499758440460) (lf 2040054) (lf 2040054))) (node (node (lf 7896026205551422750854) (lf 1144031962425442390) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833759) (lf 1053965465221333044) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 8486484175180238897236) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711))) (node (node (lf 15100813471) (lf 954855485616947240) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 9150666047623862812768) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 7453376411968333201450) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 117656804573236) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 954875276826345516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1053959967663112256) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 792708308187611144) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 131950455947328) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 136347495432244) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 1080989262411497544) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204243140798) (lf 1071938082557460500) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 1035951068926492768) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1117024657037197364) (lf 13624729795) (lf 13624729795)) (node (lf 9371950412022486253726) (lf 9150639019429028773972) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522869) (lf 7305676355290286866468) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 8265060171711282511912) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 119852807749690) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 5682227753418909384712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 7305793455477668479024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300038) (lf 139647305891892) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1144030862041055276) (lf 3288719399) (lf 3288719399)) (node (lf 5704933397) (lf 1144037459110920256) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 7969885227341442498568) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 136348502523976) (lf 10403111059) (lf 10403111059)) (node (lf 4362526773) (lf 1026932871938015284) (lf 4362526773) (lf 4362526773)) (node (lf 122610245066907) (lf 9150539935839179931724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8781505945485701529622) (lf 3244301) (lf 3244301))) (node (node (lf 1319061) (lf 1117021359777448042) (lf 1319061) (lf 1319061)) (node (lf 125907840311429) (lf 1053942375476887606) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 9371981935014948159574) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 1071946878650482724) (lf 3211591) (lf 3211591))) (node (node (lf 125355601207428) (lf 9150611973642008690728) (lf 125355601207428) (lf 125355601207428)) (node (lf 114912724082885) (lf 963886874261880890) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205353373736) (lf 7969669054559328321544) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3449251) (lf 7969903271426765963326) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305389608) (lf 999907975907491910) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 100059853537324) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 126450682888256) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 7010501413119470108680) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 119856096297018) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 963870381587218484) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 1080976068271767624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 747674510937079820) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 1144030862645379156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 1080981565829988404) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 8855491109851092566092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 8191327230915257237530) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 1026913080728518696) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 9150539923744552026166) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727093284) (lf 9371999951612480929882) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490139) (lf 8781650069469870669862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 100064618266676) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 117653516058668) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 981901273039798336) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 7010528434717234380808) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695903) (lf 123151745286151) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 128649974464564) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1026940568519524424) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 936825695286984716) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805764233) (lf 1035947770123173978) (lf 10805764233) (lf 10805764233)) (node (lf 139650795946142) (lf 1035953265466703924) (lf 139650795946142) (lf 139650795946142)) (node (lf 122610245099727) (lf 9371927890719907987540) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 7674737335355692335136) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 1026913080728617000) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 9150593966940080570422) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118569510) (lf 9150621013826612281444) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408231) (lf 8781541985277836836906) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 123154362794036) (lf 188423) (lf 188423)) (node (lf 1053937981793255562) (lf 1026932871938015276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430150867) (lf 1008926169741606976) (lf 14430150867) (lf 14430150867)) (node (lf 16175186096) (lf 7453340364479616499720) (lf 16175186096) (lf 16175186096))) (node (node (lf 14026940553) (lf 136348770959424) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 117653516124212) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1117019159478976584) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 7305658333195195957270) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 981884780365168694) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 9372062998708729348180) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 7969786163542802956324) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314800843) (lf 131948912050234) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500754985) (lf 7453115184498247565320) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441009) (lf 8781541988576371720240) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 100059853537291) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 1026940568519524396) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1117018059967332416) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7674755336560062316552) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 954875280517398604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705079) (lf 1117004865827602484) (lf 8120705079) (lf 8120705079)) (node (lf 122060489244826) (lf 8855401037858544992332) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1144050653854679160) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 954863182198407222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913024035) (lf 9372026971011221946454) (lf 6913024035) (lf 6913024035)) (node (lf 3424585) (lf 8781415882289246978086) (lf 3424585) (lf 3424585))) (node (node (lf 88859811120685952419553286) (lf 9150666016837537234984) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968260804) (lf 1080981565829988410) (lf 114362968260804) (lf 114362968260804)) (node (lf 1630363545429098538) (lf 6125012661583527231496) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 8781623061066245931070) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 1116985075893731368) (lf 8781623067663315697738) (lf 1335429)) (node (lf 7046766631) (lf 963870381587218476) (lf 7046766631) (lf 7046766631)) (node (lf 16040714443) (lf 139646433034304) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 6272640657369000624136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187979) (lf 136348770959418) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1035927976698888244) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 1008922871206674504) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7969759128750899150860) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671546515) (lf 1008923973604081750) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 1026940568519524404) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664186910) (lf 9372026965513663807564) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3211553) (lf 7231916398394055458848) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293663) (lf 1116985074618105896) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 8855401025763917086774) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 9150612004428334268512) (lf 125909249589412) (lf 125909249589412)) (node (lf 3277151) (lf 7453277332776530870314) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 9060220980) (lf 2483200005) (lf 2483200005)) (node (lf 792726454291169416) (lf 126450682822700) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085556881) (lf 1053958868151468096) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 8191120055436793167880) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140957193) (lf 125351036977159) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 116553870213172) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 1117012562409111624) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884026638398) (lf 1071933684510949388) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14563942549) (lf 1080983766396960858) (lf 14563942549) (lf 14563942549)) (node (lf 4362592289) (lf 1144039658134208564) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612319) (lf 9150593983432754987092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440941) (lf 972865487422292000) (lf 3440941) (lf 3440941))) (node (node (lf 2886000675) (lf 1116985074618204200) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 9371981917422762115126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071983720075411622) (lf 9372063007504822370404) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359083) (lf 8781587021274110623786) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 126453166161972) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 963886874261880876) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1080983764853276736) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 8781505937789120135176) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 116557561364552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 126450682888244) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1144042956669141064) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 1117018061242564708) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505183301) (lf 100060390490166) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062288) (lf 8634058128869695373398) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506491) (lf 8781505953182282924068) (lf 3506491) (lf 3506491))) (node (node (lf 55528357404677) (lf 9150548923247225389096) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478226456714) (lf 125351037042746) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129454227497) (lf 5682272789415183171592) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391859) (lf 7305793463174249873470) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 963870384875814966) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1035953265466703916) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 1117019159478976576) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243039678052057092) (lf 1117004866834595916) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8120606761) (lf 1008922871206674484) (lf 8120606761) (lf 8120606761)) (node (lf 794715) (lf 8634058123372137234508) (lf 794715) (lf 794715)) (node (lf 3178773) (lf 8191327228716233981974) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 918826688060948520) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1116992771199664182) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 8634085152666482901082) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7453340380972290916390) (lf 3244363) (lf 3244363))) (node (node (lf 100617059377319) (lf 4832264236) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968211596) (lf 1117018059967332410) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411962027) (lf 7305604282303086018568) (lf 131407411962027) (lf 131407411962027)) (node (lf 3383707) (lf 8191246189211708604484) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 972885278631592004) (lf 155653)) (node (lf 8486322024707362447494) (lf 123151745187884) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302214727) (lf 1144050653250650170) (lf 5302214727) (lf 5302214727)) (node (lf 129207784521898) (lf 7231844327605877866504) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 1116992772206690358) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1117024657037197356) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1117024657037197376) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 6272568601973985820684) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 1008922874092453972) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 696397) (lf 8855446073854818779212) (lf 696397) (lf 696397)) (node (lf 3211543) (lf 7305766421785276301338) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 92363272126504) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 9371864823832450269238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 9150612001129799385178) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 9328656428) (lf 1071975465952804952) (lf 1204363)) (node (lf 57727112224777) (lf 112155286781996) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434569) (lf 1026932871938015296) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058031) (lf 7453232278088559411208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 112159514787904) (lf 1302667) (lf 1302667)) (node (lf 132503030800529) (lf 4295442484) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 1144030862041055304) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147497) (lf 7969849200743446724620) (lf 8121147497) (lf 8121147497))) (node (node (lf 100615985488019) (lf 1117010363385823243) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705567) (lf 1144034160575987764) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862875) (lf 8855401042256591503444) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 8781442900588476366880) (lf 3162407) (lf 3162407))) (node (node (lf 1297089473536073744) (lf 1116985074618155048) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 57729259986953) (lf 8855419040162426601526) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 8855491120846208843872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 7453340383171314171946) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 112159514787892) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 117653516124204) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080978823360118928) (lf 1008923970718318656) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 7305703361494888349704) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 126453166161984) (lf 5435957257) (lf 5435957257)) (node (lf 3557187605) (lf 126450682822708) (lf 3557187605) (lf 3557187605)) (node (lf 66526426865737) (lf 1144037459110920264) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203773386943) (lf 7674737328758622568468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118757323341960) (lf 1144034161448697946) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 1080992560946430004) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194654) (lf 9150621005030519259220) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391797) (lf 747687705076613156) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 1035920280117641256) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 4832362554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 9372063010803357253738) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 7231979457584931782704) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 1053958868151468076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043744303020015894674) (lf 1053965465221333056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 882780300735184904) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 125353654517832) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 954875276826345524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7453340372176197894166) (lf 3326217) (lf 3326217))) (node (node (lf 1269909) (lf 1144040758250029158) (lf 1269909) (lf 1269909)) (node (lf 125908377182403) (lf 1008906378532094006) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709555343520) (lf 9150611998930776129622) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522881) (lf 972867686445547556) (lf 3522881) (lf 3522881))) (node (node (lf 125355601207458) (lf 9371954888128416448552) (lf 125355601207458) (lf 125355601207458)) (node (lf 42336231399437) (lf 1053954470104891450) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 7305586267904576503816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375481) (lf 8191246185913173721150) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 819747500486737960) (lf 936857581124190278) (lf 548875)) (node (lf 2751782949) (lf 136347495333932) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 119852807815232) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 6125057697579801018376) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758505101) (lf 9060220986) (lf 13758505101) (lf 13758505101)) (node (lf 16040583343) (lf 100060390408244) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 981896874993221704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 7305649320498383061004) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408773) (lf 1080980468130512980) (lf 14295408773) (lf 14295408773)) (node (lf 1414162721943142426) (lf 1026938369496236084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 8855473095452583051340) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7674737332057157451802) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 963862685005807656) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575395639430) (lf 8486457137089800208438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603338648727339076) (lf 9371981937213971415130) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 8191327237512327004198) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 136348502523948) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 4832362540) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192777) (lf 1117004865827602496) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411994831) (lf 747672311913824264) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 117657073008704) (lf 1433735) (lf 1433735)) (node (lf 131953275027600) (lf 123151745237044) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076770979996205891734) (lf 1053959967663112264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712122584) (lf 8781532961585907662860) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805764245) (lf 1008926172627337306) (lf 10805764245) (lf 10805764245)) (node (lf 105015575691422) (lf 1080987063388209204) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 8634058127770183745620) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 7305793446681575456800) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 963862685005905960) (lf 1319057) (lf 1319057)) (node (lf 57730333745221) (lf 8486511180285328752694) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 9372026976508780085344) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 7674737340853250474026) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 117657073008692) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 963882476215304236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1080981565829988416) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792259289136) (lf 8781442887394336833544) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879456909) (lf 131950724382784) (lf 11879456909) (lf 11879456909)) (node (lf 4228309031) (lf 139646432968756) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 1117018059967332424) (lf 14564384981) (lf 14564384981)) (node (lf 140203706269886) (lf 720658410730946582) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738740763) (lf 1117015860944044039) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1144046255204073524) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 9371999948313946046548) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 7969759141945038684196) (lf 3178809) (lf 3178809))) (node (node (lf 15235113123) (lf 9150503887250951602216) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 123151745286202) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 6124949611188743929864) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309935) (lf 7674728336952530599984) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11342520453) (lf 100064886734902) (lf 11342520453) (lf 11342520453)) (node (lf 7449485359) (lf 981902372551442476) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 1035953265466703936) (lf 5704818709) (lf 5704818709)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 136348770959432) (lf 14161207443) (lf 14161207443)) (node (lf 3691421737) (lf 1035940071326974004) (lf 3691421737) (lf 3691421737)) (node (lf 122610245001371) (lf 9371900864724097204300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 1319053) (lf 1144042957541720170) (lf 1319053) (lf 1319053)) (node (lf 125908377182341) (lf 1080963973643763766) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 8855491115348650704982) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 7305676356389798494246) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 8855473075661373751336) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1080980466318344250) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 8191029983444245594120) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 936853183077679166) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 963862688562855976) (lf 8781650087062056714310) (lf 1106053)) (node (lf 26940786663433) (lf 100060390408236) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 128649974579264) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 7305649318299359805448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 126453166161978) (lf 385055) (lf 385055)) (node (lf 62125695688749) (lf 981884780365135924) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 1117004865827602504) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 6494019602851450667020) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238822162438) (lf 981902375571374166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244511) (lf 1117010363385823284) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364418639) (lf 9150639015030982262860) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 747685506053357600) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1035920280117477416) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 9371900852629469298742) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 9150666044325327929434) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195229) (lf 1071947978162110502) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1409359877) (lf 100064886702132) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 119852807749676) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595533) (lf 1008922871206674496) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 7305676339897124077576) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 123154362794048) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 136347495383092) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1035947767908483144) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 8191327223218675843084) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563942551) (lf 1035947770391609434) (lf 14563942551) (lf 14563942551)) (node (lf 1144019320927797406) (lf 1053967664244621364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 8486511196778003169364) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260715) (lf 891800694129475616) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 1035920280117575720) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563297027211302) (lf 8855491123045232099428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 7969930282029413957674) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 123154631229492) (lf 319495) (lf 319495)) (node (lf 128654538793098) (lf 1035940071326973996) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698586323) (lf 1026940568519524416) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 7674701293364533772296) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 139647037456448) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 119852807815220) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1144040757645852744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293443) (lf 7453232285785140805654) (lf 3293443) (lf 3293443))) (node (node (lf 10671579283) (lf 1144037459983581280) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 1008906378532044854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 8265123247394833252438) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 792723701350400036) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 9371900844932887904296) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 136347495432250) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273269289) (lf 8190984947447971807240) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457393) (lf 8781587024572645507120) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 100064886784054) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1117012562409111596) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1144039658134208576) (lf 119311307415701) (lf 119311307415701)) (node (lf 135255098540210) (lf 8191264170624869285896) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 981896878281670732) (lf 1220629) (lf 1220629)) (node (lf 8120623145) (lf 1144026463994478644) (lf 8120623145) (lf 8120623145)) (node (lf 122060489179290) (lf 9150548943038434689100) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260687) (lf 8191246163922941165590) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 1144050654123114616) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 963870381587365942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 9372062999808240975958) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 7305703377987562766374) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120685952352403462) (lf 9372062974519473537064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 1117010363385823290) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545428901930) (lf 6272586614173472079880) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 8781650082664010203198) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1144006673658003496) (lf 972891875701358672) (lf 1597573)) (node (lf 57727112241161) (lf 1008906378532012076) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 954875276826345536) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 6494001586253917896712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 139647305891898) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 1053942375476805684) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631495) (lf 1035944469373550664) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 7010555458514021908492) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1026938372113596502) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 1035947767908483124) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 9372062994310682837068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 1144006672784982056) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874311) (lf 9150548930943806783542) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909249589412) (lf 8634112177562782056544) (lf 125909249589412) (lf 125909249589412)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 9328656436) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 136347495432236) (lf 92919873962120) (lf 92919873962120)) (node (lf 132505178579089) (lf 1080980466318344256) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 765686710423339016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 125353386082368) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 117653516058676) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 1144034160575987784) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884494345342271550) (lf 8191093040436098662420) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14563844233) (lf 1080983766665396314) (lf 14563844233) (lf 14563844233)) (node (lf 4362477601) (lf 1053968763756265524) (lf 4362477601) (lf 4362477601)) (node (lf 140202699579599) (lf 9371954912317672259668) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457325) (lf 1071944679627227168) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 1144006672785080360) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9150639002936354357302) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 9150639029324633423974) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 8191327239711350259754) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 128651921014836) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 981901273039798316) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1117012562409111616) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 117656804573256) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 128649974579252) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454570708) (lf 1117024657037197384) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3383707) (lf 7010528442413815775254) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 1053968765970890854) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 918834384642506806) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 8855419057754612645974) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875))) (node (node (lf 88253503491431971867082756) (lf 8265123222106065813544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058123378647646346) (lf 131948912115770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500738633) (lf 6124994647185017716744) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 7674728344649111994430) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1117018059967332396) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 1144040757645852736) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 972852293282758664) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 1117004867103031372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120705065) (lf 1026937269984591924) (lf 8120705065) (lf 8120705065)) (node (lf 745557) (lf 8855419052257054507084) (lf 745557) (lf 745557)) (node (lf 3195157) (lf 7010510430214329516058) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 981877083783659560) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 7822338321638029361206) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772475619) (lf 8855446081551400173658) (lf 15772475619) (lf 15772475619)) (node (lf 3260747) (lf 8191210143922015158310) (lf 3260747) (lf 3260747))) (node (node (lf 127005875314855) (lf 112155286732844) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 1117019159478976570) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 7453178234893030866952) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408255) (lf 891820485338775620) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 136348770959367) (lf 8781650085962545086532) (lf 286725)) (node (lf 8486322024707295297670) (lf 125351036878892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 112155286896704) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 1116992772475125814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1144050653250650156) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 1144046255204073536) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 6493929530858903093260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220741) (lf 1026937272601968724) (lf 1220741) (lf 1220741)) (node (lf 1414164371814629418) (lf 1144030862041055284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1567305452923551820) (lf 9150593979034708475980) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3227927) (lf 7305793443383040573466) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 92363808997416) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 8043735279319965663286) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 9371972930014716657754) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 8191246172719034187814) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 112159246352428) (lf 1071978764487688286) (lf 1335435)) (node (lf 3288670217) (lf 116553870164012) (lf 3288670217) (lf 3288670217)) (node (lf 53331750395977) (lf 1035940071326974016) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 7674593206973476683784) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433739) (lf 116557292929088) (lf 1433739) (lf 1433739)) (node (lf 97318457376912) (lf 4832313396) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798002144061571270) (lf 981902372551442504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264484952) (lf 7305793435686459179020) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118209782145171) (lf 1117010364661170262) (lf 118209782145171) (lf 118209782145171)) (node (lf 96111964126363120197550110) (lf 1026943867054456884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 9150548947436481200212) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 7231979448788838760480) (lf 3211559) (lf 3211559))) (node (node (lf 1319071) (lf 92363809095720) (lf 1319071) (lf 1319071)) (node (lf 48933703852101) (lf 9150566945342316298294) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 9150639026026098540640) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 7969849217236121141290) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 116557292929076) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 123151745351724) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670224) (lf 1026938369496236096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792662138960) (lf 7453277314084833198088) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436088337) (lf 128651921014848) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 128649974513716) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 1035953265466703944) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243271902) (lf 891794097059708948) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 118757994446984) (lf 1026943869671735392) (lf 118757994446984) (lf 118757994446984)) (node (lf 14161584323) (lf 1117021358502264884) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 9371981933915436531796) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 7010528450110397169700) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 1080956277062434856) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 112155286831162) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498697) (lf 9372063014101892137072) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162479) (lf 7969849220534656024624) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510409228) (lf 1080980466318344236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 1080987063388209216) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 7453376393276635529224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 126453166161992) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 981896874993221684) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287405265141786) (lf 8634031101774372962380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765))) (node (node (lf 1269901) (lf 1144040758518464614) (lf 1269901) (lf 1269901)) (node (lf 125908377247941) (lf 1026920777310011446) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 8855473100950141190230) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 8486529186987256873000) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5167947789) (lf 1117004865827602490) (lf 5167947789) (lf 5167947789)) (node (lf 62129453998121) (lf 7453160220494521352200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408249) (lf 891817186803892286) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 92368305340456) (lf 8191327255104513048646) (lf 286739)) (node (lf 22542605918217) (lf 139646432870444) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 123151745351744) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574823) (lf 6272631650169745866760) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13758472325) (lf 9328656442) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 918834384642424884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 1008918473160097864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1035945568885194804) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 9150621000632472748108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 891797395594592282) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 981877083783725096) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865442438) (lf 8634031089679745056822) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603338648727339044) (lf 8855491117547673960538) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 972868785957175334) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 136348770959404) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 112155286831148) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843385361) (lf 1144026463994478656) (lf 62127843385361) (lf 62127843385361)) (node (lf 131407411994799) (lf 8781397851398063046664) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 119855827861568) (lf 1695879) (lf 1695879)) (node (lf 1080961229026295952) (lf 125351036928052) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061472918) (lf 1117010363385823304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040024) (lf 7674737324360576057356) (lf 2040024) (lf 2040024))) (node (node (lf 10134659209) (lf 1026940570868416602) (lf 10134659209) (lf 10134659209)) (node (lf 139650796011694) (lf 1117015860944044084) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862863) (lf 8855419056655101018196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247))) (node (node (lf 1843361) (lf 981877083783823400) (lf 1843361) (lf 1843361)) (node (lf 48933166948361) (lf 8634085132875273601078) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 9372063005305799114848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 7969885246033140170794) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 981896874993221676) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 1117010363385823296) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 7231979435594699227144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 136347495432199) (lf 14026940557) (lf 14026940557)) (node (lf 4228309015) (lf 112155286896692) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930391) (lf 1053968763756265544) (lf 136904298930391) (lf 136904298930391)) (node (lf 1148553160883421374) (lf 6272631657866327261206) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404224882845061103626) (lf 1117015861950873696) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235342531) (lf 1144050653250650164) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 9150666041026793046100) (lf 6510223393) (lf 6510223393)) (node (lf 3227961) (lf 7010555471708161441828) (lf 3227961) (lf 3227961))) (node (node (lf 8338730055520019054755) (lf 8486457129393218813992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 125351036977210) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243881) (lf 7010393326728413020168) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375473) (lf 7674737344151785357360) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11342585993) (lf 100059853537287) (lf 11342585993) (lf 11342585993)) (node (lf 3154468903) (lf 1117010363385823276) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1053967664244621376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 891787499989942280) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 139647037456456) (lf 12013756563) (lf 12013756563)) (node (lf 8120623157) (lf 1053954470104891444) (lf 8120623157) (lf 8120623157)) (node (lf 120410684874907) (lf 8043744298613848326220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383))) (node (node (lf 87971266199692) (lf 1117024658043895920) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026937276964839618) (lf 1116992771199598646) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778806307) (lf 9150639020528540401750) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511))) (node (node (lf 88858040197222780681601030) (lf 9150620980841263448104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1117009263874179130) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 675614717875765256) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 8191327250706466537534) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 981877087072370728) (lf 1071965570348154950) (lf 1138821)) (node (lf 57727649128487) (lf 918834384642424876) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 131948912115776) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 738665112659066888) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 128652189450298) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 1008906378532012084) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881991) (lf 963886874261880904) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 7010528436916257636364) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044239291965446) (lf 981902375839809622) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 1144031961552699444) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418591) (lf 9371999943915899535436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 6494019613846566944800) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843104918) (lf 1053934678895394856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 8043744286519220420662) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781444) (lf 9372026973210245202010) (lf 15369781444) (lf 15369781444)) (node (lf 3211615) (lf 7010555475006696325162) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 9060171828) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 123151745286188) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 1026937269984591936) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452463) (lf 7453250292487068925960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581133446) (lf 123151745286155) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 4832362548) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1053962166686400584) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640382) (lf 972854492306014220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563860617) (lf 1053962168632688730) (lf 14563860617) (lf 14563860617)) (node (lf 1144019320927797406) (lf 1080989262411497524) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245099679) (lf 8634085149367948017748) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 8781541979780278698016) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 1053934678895493160) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 9150611981338590085174) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846534) (lf 9150639028225121796196) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 8191291210914331230250) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 125353654517812) (lf 581639) (lf 581639)) (node (lf 128654337392778) (lf 1117004865827602476) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916739) (lf 1035947767908483136) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 7969849198544423469064) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027071633) (lf 139647305891904) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 123151745351732) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1080992560946430024) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 747680008495218710) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 1035953267949748324) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 8412697199984778100822) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 8781442902787499622436) (lf 3440955) (lf 3440955))) (node (node (lf 55528894308389) (lf 8043744278822639026216) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 116553870278714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 5534689829625983565832) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 972874283515314224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1035951066443415596) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 1053968763756265536) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023543) (lf 7969930263337716285448) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 1008918476045942860) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362510377) (lf 963886874261880884) (lf 4362510377) (lf 4362510377)) (node (lf 120410617757850) (lf 8265123241897275113548) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293455) (lf 891795196571336726) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 92362466754600) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 981884780365283382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 8412724223781565628506) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 792724800862027814) (lf 3490121) (lf 3490121))) (node (node (lf 100616656707747) (lf 100059182432300) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260748) (lf 1117012562409111610) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630361895557480490) (lf 7010456377123196321800) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 9328558124) (lf 8781650092559614853200) (lf 1138823)) (node (lf 26940786647049) (lf 1116992771199516716) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 963882476215304256) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 7010510420318724866056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302673) (lf 9060286528) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 1080963973643681844) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 1053958868151468104) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 7305703363693911605260) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1080981567373705302) (lf 14429642899) (lf 14429642899)) (node (lf 34638576148511) (lf 1053962166686400564) (lf 34638576148511) (lf 34638576148511)) (node (lf 105785658223678075989245982) (lf 8043744303011894837332) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 7969786161343779700768) (lf 3326241) (lf 3326241))) (node (node (lf 1297071879269629968) (lf 819747495453573160) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 44535120453641) (lf 8265123229802647207990) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369535652) (lf 8855473106447699329120) (lf 15369535652) (lf 15369535652)) (node (lf 3342687) (lf 8191147095726255112234) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 9060286516) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 139646432968748) (lf 96768366002312) (lf 96768366002312)) (node (lf 132506252353681) (lf 1117009263874179136) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762365821102) (lf 8781415865796572561416) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473613) (lf 125351036977163) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 119852807749684) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 1035951066443415624) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388959) (lf 7305676346494193844244) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14563942537) (lf 1117012563415990362) (lf 14563942537) (lf 14563942537)) (node (lf 1441187619047604256) (lf 1080990361923141684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699579551) (lf 9150611997831264501844) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522861) (lf 6494001601647080685604) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 954855485617012776) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 9371999931821271629878) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720617126) (lf 9150666050922397696102) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441003) (lf 972870984980430890) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 128649974415371) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1008922871206674476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1144034160575987776) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7674728314962298044424) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 117657073008712) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 131948912115764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 1144050653250650184) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7305676347593705472022) (lf 3178761) (lf 3178761))) (node (node (lf 10805797013) (lf 1080990363735162982) (lf 10805797013) (lf 10805797013)) (node (lf 55531042086981) (lf 954863182198341686) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 9150566962934502342742) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309887) (lf 891802893152731172) (lf 3309887) (lf 3309887))) (node (node (lf 125905424130211) (lf 9150566937645734903848) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478159274122) (lf 136347495497786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500738601) (lf 6272568599774962565128) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473779) (lf 882809987549134910) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 1008906381149601846) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1144039658134208556) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 1080992560946430016) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039680132456452) (lf 963886877550231636) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1405158271735988264) (lf 1035944469373550644) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 745549) (lf 9150566957436944203852) (lf 745549) (lf 745549)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 1116985074618040360) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 855775195645329446) (lf 3293515) (lf 3293515))) (node (node (lf 127005875298467) (lf 116553870114860) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1144040757645852730) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139978) (lf 7674539163777948139528) (lf 130857656139978) (lf 130857656139978)) (node (lf 3441023) (lf 7969930296323065118788) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 92368036855848) (lf 8781560015069509140550) (lf 548869)) (node (lf 1384489) (lf 126450682724396) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 116553870278720) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 7674566185375712411656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 100059450884148) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1144050653250650176) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745045) (lf 1035944471856726100) (lf 1745045) (lf 1745045)) (node (lf 1414164371814629402) (lf 981902372551442484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 9371954907919625748556) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7674728324857902694426) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 918826688061014056) (lf 14966595743) (lf 14966595743)) (node (lf 963883583311200390) (lf 8265096208204882935862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 8855473103149164445786) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 891803992664358950) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 112159514787884) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 136347495383084) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418185) (lf 1053954470104891456) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 7969741112153366380552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695883) (lf 116557561364544) (lf 1695883) (lf 1695883)) (node (lf 131953275027624) (lf 112155286782004) (lf 131953275027624) (lf 131953275027624)) (node (lf 8191327264458147414166) (lf 1008923970718318664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712122584) (lf 7674728317161321299980) (lf 16712122584) (lf 16712122584))) (node (node (lf 118209782210711) (lf 1144031962157006934) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200551833775) (lf 1035951066443415604) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162959) (lf 8265123246295321624660) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 7969849211738563002400) (lf 3227943) (lf 3227943))) (node (node (lf 15100813471) (lf 918826688061112360) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 9371927874227233570870) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 9371999954911015813216) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 8781505956480817807402) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 116557561364532) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 136347495497772) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898653840) (lf 1035945568885194816) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792662138928) (lf 7674638242969750470664) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731940489) (lf 128652189450304) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 131948912050228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 1053967664244621384) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204243271870) (lf 8191327227616722354196) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 118757994430600) (lf 1035951068658057312) (lf 118757994430600) (lf 118757994430600)) (node (lf 15235326147) (lf 1144042956669141044) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918370892693662) (lf 8855491114249139077204) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3473717) (lf 7231889378995314442276) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 1116985074618269736) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 116553870213178) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498665) (lf 5534653800828964536328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244399) (lf 8191210149419573297200) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205152082650513412) (lf 139647037456436) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1117009263874179116) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 1117015860944044096) (lf 5704933445) (lf 5704933445)) (node (lf 2023651) (lf 7674737322161552801800) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 131950724382792) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008918473160097844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 8855392030659290234956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 855766399552307222) (lf 3195149) (lf 3195149))) (node (node (lf 10805747853) (lf 1117021359509012586) (lf 10805747853) (lf 10805747853)) (node (lf 117111747289221) (lf 1035927976698970166) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 9150621006130030886998) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 999889284209819684) (lf 3162439) (lf 3162439))) (node (node (lf 125355399856260) (lf 8855464068462118993960) (lf 125355399856260) (lf 125355399856260)) (node (lf 12248998395249496195084) (lf 1144026463994478650) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66527500509225) (lf 7674521149379438624776) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424633) (lf 8781541996272953114686) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 92368036954152) (lf 972886378143219782) (lf 548883)) (node (lf 57727112241189) (lf 100059450884140) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 125351037042752) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 6493992579054663139336) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918813498284261508) (lf 119855827861562) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1035940071326974024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 1117009265149542484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1053959967663112244) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 9371981929517390020684) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 936833391868379162) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 1008898681950601256) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 8855392018564662329398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 9150639022727563657306) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 999890383721447462) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 139647305891884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 116553870213164) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 963886874261880896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773485263) (lf 6494019600652427411464) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433759) (lf 119856096297024) (lf 1433759) (lf 1433759)) (node (lf 131953274978448) (lf 126450682773556) (lf 131953274978448) (lf 131953274978448)) (node (lf 9076798001593970114710) (lf 1008926169741606984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 891789699013197836) (lf 2089087) (lf 2089087))) (node (node (lf 14563860629) (lf 1026940571136852058) (lf 14563860629) (lf 14563860629)) (node (lf 139650796011678) (lf 1144037459110920244) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202833862815) (lf 9150566961834990714964) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162411) (lf 882793494874718240) (lf 3162411) (lf 3162411))) (node (node (lf 15100813457) (lf 1008898681950699560) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 8855473108646722584676) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359079) (lf 891806191687614506) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 119856096297012) (lf 73735) (lf 73735)) (node (lf 95668988559498) (lf 1008918473160097836) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1144031961552699456) (lf 6107619411) (lf 6107619411)) (node (lf 16175186128) (lf 7305766411889671651336) (lf 16175186128) (lf 16175186128))) (node (node (lf 11879456905) (lf 136348502523968) (lf 11879456905) (lf 11879456905)) (node (lf 3691307031) (lf 116553870278708) (lf 3691307031) (lf 3691307031)) (node (lf 15101272279) (lf 1080990361923141704) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 6493992586751244533782) (lf 3219847) (lf 3219847))) (node (node (lf 10404368998033136959498) (lf 1117015860944044043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 954863182198292534) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 9372026969911710318676) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309881) (lf 7305703376888051138596) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 8855392010868080934952) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 126450682822714) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 7305541231908302716936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408241) (lf 7969885249331675054128) (lf 3408241) (lf 3408241)))) (node (node (node (lf 756683911430455428) (lf 100064618348598) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243499) (lf 1008926169741606956) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1080989262411497536) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 139647305891912) (lf 14161240211) (lf 14161240211)) (node (lf 4362526761) (lf 1080976068271767604) (lf 4362526761) (lf 4362526761)) (node (lf 122060489244874) (lf 8265105227498765598796) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211535) (lf 882787997316579350) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 1144014369366474806) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 9150666042126304673878) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7674611237864660615206) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 9150638995239772962856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 981902372551442490) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 6051225685288554807304) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 972881980096708670) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 1008898684568207400) (lf 8191327257303536304202) (lf 1204357)) (node (lf 2751782921) (lf 954863182198259756) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 136347495497792) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 8781388844198808289288) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 136348502523962) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 1026920777309929524) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 981901273039798344) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 7305676342096147333132) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1008926169741606964) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 9150666036628746534988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7674611234566125731872) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1080956277062271016) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8486466144289054965814) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369781412) (lf 9372063002007264231514) (lf 15369781412) (lf 15369781412)) (node (lf 3244383) (lf 7305703380186586021930) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 9328607284) (lf 1409392645) (lf 1409392645)) (node (lf 96768366002340) (lf 125351036977196) (lf 96768366002340) (lf 96768366002340)) (node (lf 132506252353741) (lf 1035944469373550656) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 7674611221371986198536) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187857) (lf 123154631229504) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 112155286831156) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1080983764853276744) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 8781623033578455236620) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805747849) (lf 1053962168901124186) (lf 10805747849) (lf 10805747849)) (node (lf 4362592305) (lf 1117018059967332404) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612367) (lf 8855446078252865290324) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391789) (lf 936836690403262496) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 1080956277062369320) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 9150620988537844842550) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 9150666049822886068324) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 936842187961401386) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1144026463994478636) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1053962166686400576) (lf 14295916691) (lf 14295916691)) (node (lf 16174940336) (lf 855758702970912776) (lf 16174940336) (lf 16174940336))) (node (node (lf 14027202705) (lf 112159514787912) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 125351037042740) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 1117021358502264904) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 8781397859094644441110) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1117018060974129252) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 1116992771199549494) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 8486484176279750525014) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 7969849213937586257956) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 8486466136592473571368) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 123151745351738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454227529) (lf 7305577260705321746440) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359091) (lf 1071953475720249392) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 954863185621057590) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1117015860944044076) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 1080990361923141696) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523817079) (lf 936823496263729160) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 1035940073810214988) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120705077) (lf 981901273039798324) (lf 8120705077) (lf 8120705077)) (node (lf 999919527894007962) (lf 8486484170782192386124) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 936831192845123606) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 92363272060968) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 1080963973643829302) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789635) (lf 8486511200076538052698) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211))) (node (node (lf 127004935774371) (lf 4295393324) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713499443340) (lf 1117015860944044090) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411962059) (lf 7231817306008113594376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359103) (lf 7969885260326791331908) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 100064886702124) (lf 999917871512141912) (lf 1335431)) (node (lf 57727649128485) (lf 1144014369366392876) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 981896874993221696) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 7231871349203642138632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433745) (lf 9328721984) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491159056) (lf 1116992771199516724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211661586583) (lf 1080980466318344264) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957162926262) (lf 7969786150348663422988) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12282224791) (lf 1080981567642140758) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 1080983764853276724) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 8265105231896812109908) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 8191147090228696973344) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455674384) (lf 9150404808059149271080) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57730333745223) (lf 8486484158687564480566) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9150621011627589025888) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 8781442906086034505770) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 9328721972) (lf 11074084997) (lf 11074084997)) (node (lf 96768365985928) (lf 112155286896684) (lf 96768365985928) (lf 96768365985928)) (node (lf 1080987069898670284) (lf 1144030862041055296) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762097385646) (lf 7010555456314998652936) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957261) (lf 125353654517824) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 123151745286196) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 1080987063388209224) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 7674611227969055965204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87970997764232) (lf 1117012563684425818) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033746499) (lf 1117019159478976564) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194702) (lf 8634112170965712289876) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178801) (lf 7305658340891777351716) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 963862685005971496) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 9372063008604333998182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8781623050071129653290) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 128652189450292) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 1026937269984591916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 1026943867054456896) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 123154362794056) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 136347495497780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087579) (lf 8043735291414593568844) (lf 6376087579) (lf 6376087579)) (node (lf 3227913) (lf 7674611229068567592982) (lf 3227913) (lf 3227913))) (node (node (lf 10805797005) (lf 1117019160485757030) (lf 10805797005) (lf 10805797005)) (node (lf 117111747289283) (lf 963870381587300406) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709957996704) (lf 9371927891819419615318) (lf 123709957996704) (lf 123709957996704)) (node (lf 3350935) (lf 936838889426518052) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130181) (lf 9371927866530652176424) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 981896874993221690) (lf 1679437) (lf 1679437)) (node (lf 57731139051561) (lf 7010438362724686807048) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506547) (lf 7674737351848366751806) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 1035927979182309430) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1117019159478976556) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1117021358502264896) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1071931485487693832) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220755) (lf 963886877818667092) (lf 1220755) (lf 1220755)) (node (lf 1405189058061565992) (lf 1053958868151468084) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 794709) (lf 9371927886321861476428) (lf 794709) (lf 794709)) (node (lf 3293461) (lf 7010528444612839030810) (lf 3293461) (lf 3293461))) (node (node (lf 6375596055) (lf 819747494782468136) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 9371954915616207143002) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8191237165519779430438) (lf 3342667) (lf 3342667))) (node (node (lf 6715398561535624495238) (lf 117653515960364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 1117021358502264890) (lf 5436465223) (lf 5436465223)) (node (lf 130857656139946) (lf 8191047997842755108872) (lf 130857656139946) (lf 130857656139946)) (node (lf 3473791) (lf 936856481612562500) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p30394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e41e147b38fd21f6a3d3c7e90f651e363f4878c8ee31fa43b847a18fd21e9a39bc7f50e6d1d363f0874c8e431f8439046fd8fc21bf2395c7f10e551d963f887c48ec71d943b1475b8eca1d6a3a4c7650e911cf63b2873c8f3f1e843cf47918f421e423c7c7a10f1d1e1e3d087868f031e843c047758f421dd23dcc7d50f7d1ed63ea87b48ee71f543b947a98faa1ea2369c7f90da51ede3fc87b88f5f1fe43d7475f8ebe1eda3cec75f0f391e6e3cd87ca8e9f1e6c3a747998f921e62282c7f30a091c7e3f9871e8ccb1f7c33247938fba1992369c7d70cc914163c9850480231b4c008476980a61da2394c0df00a21ca2843c07f210d420e03f9082a10b01fc842507980fe41e2825c05d2095155606a855487ab02041ea408f80f6023a0ffc05b03fd0f5e04083d687b702041ed420580b60812100c05b0401080e02d8202849f01fc127425180fe0942129c07f04a5411e03f904684ab01fc12a438980ba0e22094c05902510e2e02e838a871b01741c6438780ba0e1a834c34920d140ce02d9032a1c31604017473b8faa1cea389c07702f20c0c389814c833b43840ce50eb82f2014c16890ea871f01741c747138e26092a87fc5450a8e43f622c84f48e67186436547138e661c4a3aec79b0eb943ee0bb82cf00093b4e16582cd1da51dfe3af877e8e1b1fc438650f980fa06345f3406f80ae01ba82ac03f20a928ce5008a7305ee28ca85bc11b01e1412603f90488de7172c83e40978de6025a382c0530e092f9e06b841101691dde36886dc8ed736446bc850d1ab11bde37b80968ed309b485b46f18ed21bb63f9877687b302041ec4007812e1bb437887f10fc21b743b58063000e0dfa5f1c0cb21bd0f7604083dc97c32f8c5f3861117c1437e02d827b01691cfe0bc80750e7d42fe208854899b30b44002473f81be0b4439f47d98c0e336236fc0970de21b7c032472b8dda025a384c7f50fb21992370d0df0e5500d6027820d006a0182002c04f00061e6c39581ed001a001485f4003809e1b8438480028def1bdc0f8470581be05dc03b830305a2053487587050e2143de13f86408edf1d7c3b750f5837a0782377c6ef012d1b3e18180970d9e0532879c27f0c9d43c602381bb03c143b602780b921d943be04e82a4a1db021403186e98dbe1ba2875c0df021d42ce02d90b2a1d3062c873c27d066143963fd87538fea1d4a871c04f018205c40ce810f21c31c1438d47338f921cca86fc79b0dd5437606582a48f07130c56d46d78dae1e0a859c27b21651f9e3f487e68deb1bd404b50db8f1e1e8440047858fea1e1286cc1f905bd435e0fd82dea1ab063c17150d38d02143435b50d1856e0c7c18347f78ff21fdc84f50cf94e6144453650cd882602d2397c7f10e5d1c9e3f08726a1831c6c36fc7e10dbd1cfe02880972182045a14fc73f053d1d463fc87508dcf1fcc37346db8f461b6c3fb86b6a19740f43d150bb8b1a42d633290bb0f451bde85a87268daf025c36b86f6a1931bc404b50c78fc21daa862c0df20dd000e0308003021d430e040840d016941be83780968e0b1f8438250c18e0a42d63f086f0a0df1bcc837810e8e031fc438047678f921c4a394c177021d1c8e3f887228e1f1fcc38746d18fe21d9a367c70f0fe61bba004c14f0e1e1c4c36786d10dde1dec04b8009077d1c5e0ce8097216a1c5a383c7070f921ca285fc10f00c242f638087f10db91bee3f986faa1771fe43eb41e980fe07a2833c08120cd1b5636a872aa1731fec3ddc7f50f7507a6141825283c7078c00c81e882b701f40ad50b7837207b20adc0e902b542d63f886eca16706ec0ff47d38ffe191c36cc6d90fa542c633b86b5207f40fc35250af803642b601681e0a15701f40ad432f88361522196c32f015e0cb2854c61f0d8d071e0e281c70ce5429e09082e2a14b022c1fc50a381160d541fc50a18cf2173c352509f8cee1ada3a1c7f50e854276342837d0915426e0c983310166151a84cc6910d55425e17b8a04a12b41ac01750938d061ada848c4510996423e08384768fb71f6c332508d8d161b1a845c68d0d51422606982a48f131fe43c447458fd21d12843c1cb050a0942842c283049d420e1408250a1030d941f8507f879e0fc283ec6b30c8a111e3fb87f90f9910fe21f80a1088d41ee00b802b06dd41e60de824ea0ef020420a834907b941d683a8e75073639a283ad0731cee0e7c733507387620e64736507180ba0e2434c8386a0df1f24383506d814e02b4017506b837e070433944a78d32129c02e8415071141a602e8415070d419e20b83dca0cb1a2c347853ea0c7193c32b827f20c3107c05a505f8cce19b4254505d830e150282dc68b0d5515562aa90598822111282bc68d0d55415602b80cf046601ba829c0d3055512b62568669094d414625484a70d32413a826c08106864132827c40f0a8701741a083888a7f150c058853ea09b0fa420683d4a097103c1c35049850a094a823c1c3049d41163f287a58fea1e92821c6710cd207ec17150418ce219a40c4818b05c140fe3f1903d8ff21fda81dc4d90d5540e622a8457005d40de14c864aa06b0adc18783049fe73fcc7f185a91ef540ce0e18281040940c625c8425204d40be81784bb097a3032817cc09098a310a816cc4d18ce12e460b502b8532097a814c42708563412813c37d0771) (ReplayFast.packedGroup 6 0x487c678523987b20fd290fc43909ba022c1ec921ea46f187c91ac6930d8948ce33c86a4a4631a74339522f86b648b62b4858aa457048434e922988b213bc8c384aea44f17bc85c86b2a44b19dc35251898aea43b48c485fca4470f3c1fb51818b2e1654025918086ef15a41bb85eea443181c2b785eea43f10e404583f4a43b13548bc5103810201fc881521b8f421f4290cc4d70d553ba63c4848c9daf3ba41658ed6a413020403f9208a42f47ec90ac4f9127d484e4a8921189fe243a854c6932151483e0e98590a2f7109c3224f7b810201f42794ee59dca0b3c7bd495392a624ac286894292a71424288895280231d3c00844cd899a45ea906c4510a521a54254520ba07a1ad2902c08100fe43b403d8027002a4812904c6670c05481e30286b4a40b0dcc1fb47478f521d1a3c9c4c722c90a7e3c9829e9d37096c12b8e9a9d133a2412c8f4ca407020403d843707e948062b4858ca3ff020403e852309e547f612285f0a3f7020403e845309e947e622884cb08ed47de3dc8756a3eb175c47551f3899e47728f8c08100fa116429984f6a3df020403f910aa3db11141fa51eb810201f487e51e9a3d247ac43982f7106547ae17882ed107547a601180a323c604a48bd91e7910a23441748864a3cb0ba441b51e380f601f4097813302d947863d987fca3bf020403d83f4a3bb14a42ae51db8c3219528ecc68f09a21aaa8ebc281038608028eac27b037608b410051d3808a023a8e8c6590cbe122a2a1c12108a211d425484ab0836150a8e7c1c9039619ca2a9c5530a8d473633f86b4a397034c8e4c1850169471e06981870169471620e838ca38709e483c51c1a382392410b8f74a383089c10882251c5546fe2ed85d5199d46f62e485cf0b8633223fbc7f70fc546ee2e790231f1a16a4807434d88b612841a68672a36701648d951b98ad2163a8dbc647236b1b643f5406380c60dfa8d9c05d095946c620e86c4a35f09f419540858dd202128d6c07f050602d28d5c04b005d46a62be869b0ce5469e0c480e90251125624a91a588360e328c3c415230d468e0c582830655468632c86b2855f032c04742a7855e027c153519f848a18247d3519d8886157a8cdc4d90d5946662b3858ca32f16b48cac7af0f4542ee2b390baa3271a44354519188b213c28c7c6090d6946363368594a317114c23a5189850a41e28c3c34907110dde2c587a10f790db61b6801b06ed4616066808ea30701141f6918186860dba8bfc35b0b1545f621b8656a2f71a3c355517988a611da8bbc3cf224945d6229847aa2e70c5418451698cee15d41e784ef22d217f28b8c6050d6545be090916d8d3a12ba8b5c69d05c145a630285070d65459e33685970b2a012c1a2836ea2cb114423b5163879e13d22adc12b0ab545861b2859aa2bf10dc2b1515d8a0e13c28adc6090be545662ba85fca2af0f3c27751558af216528a9c69d0242132c25451518af200ba8a7c2830661042e085847aa29b15e42bb802ea297114c27751498cd213ba8a3d13d0abd45160d880b4a287189c3129141816a44f421e855ea27f189c05a513d835e069c05a513b851618ea89cc35507e13de62ba85969dc70ad41854ed39dc63b4c1678f78a26f104421e80b4a26b15a42fa479380f2101c39540c980f6032405a4777802e07823aec7b50f250f661ec83dd06860fe237ac57b0bf90c9637a875d0649018e3bb8062a26709fc3269131882618ea771ced31dc514c6298912f88b213ba896c57b0c7944ae34a86c6a2530b340875127a0d6011c15f867320d600bc2bb81e6a24b116428f84eea1c3160c870512384fa0aaa890c6970d8943ae1a6834b0ce51b3e03b826f0d9d1c1e16890eb0e0e07b288fc72106dd44762078388a237114423a51198c4a1b1288bc41d0711445602c818f0169444e34a85290d91444631786c49ce31934738510f802a01ba886c5750b29442e30c8600a213159c2c7472f81661102386c1930655092e181826f0e1a1cbc0a6800d0495053618181790299441e13e819317cd41860c99060a20b18fc31e91038af6180a0dbc037036d440630d80b48e33067c04386e70e3106de12d81b68fc3107c3f044a38836128a16dc2db05aa19ca830c28b20c143b62ba8602a18315ec2dd4729859e1ca438381f089470d042515073a182067a816c41b070d1f8636187e08ff30ad418244a389460e1a3fac341092a0e1a3f9c34106dd1fc601683708fd3121c08b47e1851618fa3edc7db06551f7e30185750b06079a3eed06b03cd1f6e14586c48faf1a5436247d58d860a2c19947cb8ed21c1c39446658f1e19923e4c0c700dd1cc606683ef011d1c861a383450ce51bde03090bd0e51092634a85290d8906de0db82c50492076c390873085cb035422042dd85ba19ac172400980f20022029c0530ded129e25384a88e2709bc389473f84e61cfa039c07321d91f16817902c8f7f0ecc8394065809e0192030c04f00c1019e027806680c7013c0314069809e01a20a6c075029907b602981ec849301dc124414f80ea053a0a8c07502a10e0602a8380810b01cc04243c180f20f021bfc05506fd0e0e02a838283e7014c0f941ef80a607ba0f8c05303e1045e028811682230144088411380a2044a08ac0510229043e028810e877f01e41df408780e6021a044c0730111092e03b824a8787)) (q (ReplayFast.packedGroup 6 0x312617b8c48a1f7456c30487b90ffe1ad2843c2f1152d411e3d987bc9f730bec4cb4fb78c1a47327dac18301693ece1b483f89edf369417b8c629e2f0bdc62f4ee38ea640d276fc05900ae04fa4dac2f913693afe2eb922e96cb0bb45b24e9b8d161b22744c4bf098212cc6564e3785e22a6a54ecac7153a0bc45a44a8b87960dca480d0e50d6923b61768b6891b720e4431887585e220c23fac2f115411c2e25f84c115bd1b3e54582f115bd101e060870a8783101c1e0417982f21b3a3eac21721f51f262e089008e3302ec38c47078cfe4952380ce9b1d11150e26585428dbb09cc38346d18cf649da35dc4212499169e06e925c8aa70e8c92543a18742494a274c5c3237d122613e91ca890b061c2a94073806201ca140c03724bd07c62e09198822b064c3ea4113831a13a2088c28320f1043e01e87c881c317e484340958502411a049c04303cd01de1b8847480d301d403b8ee280cf107c14280b480c7106c3fa400f83ae098a005c67b0d49001e18686128003001c000800b00c5003634d82e3000b19bc2dd4003815a000c02e8fab00ae38dc1d18fb68007016c7b780591dbe000c16788748007236c164805d1f56016c7b780591dbe015c71b8fb305ba0c3403381391e2e03040b880690006045400286dd0daa121c244848504ea1b443808fb51f72043c361800f001a038447680950d76169c8f0406780ba3eac02d8f6f00b23b7c02b8e3701523afc09f80db0066019c36e87010e46043c0898111012611fc7da81f10aa616a43618fb89f67016c7b78057042e38da46dc05d1f56016c02c8edf1f66120c46d869d095649f633882e2a16708b485941b5836a082c0f6527b883e064c361854483e706e40f952798a66464293bc4b70896123a93ac6850cf61a046df526f8bae49ba939c69d0d360e2a928c5d70b9617846d8524d873a498a3ecd24d0fb2334a926c60d0c1233322e6c5cd0b92178c4e145cd938e17346685075a49a41d23dfd24d1cee1efc73d524da4a24932938d26f1996178c4e0526f8bca17844f451bd8b82175c2ea8cd08937332c8de8cc480c300c4030432f89360cba936c5912436191a274c0ef09d1067606f80bb033944a622984f0a10719cc390903f8afe00ba0e1c677207e1aca042c1c32105018605c808500c106760b88339033a44a2890c33122420caa8cbc581079a17f231cc1bb040918de31b80b30c7124062b391990c1a465a47ed26d120212ec47e526d898212dc48b525980b249641cb839d1dd91c6601b8718a4d70df44a352698c2e16e2933c84906fa215a932c4630ce504460bf84870221498e93183a9075e402a931cff5076a3fea930c44b0cc9497e05d8086a4bb00dc07c471181f21bf637e8710a4b71654703c66d08f5380e7018e070722381292cc05900ae37841c88de6a4970e6c9255073a36a1912385d07300c11b5e3ce870a885f1b5c2175257848a40d292ac60d0b55491602e80590cda199c25746e9a48a0ee201ac6e90069494e9298ff7076e3fea929c3ad075e403a1d0c39707460e84801525187420e741d1901a8a871a742a1524f9e560e74796524da49a0ecc1da900ea49b40241db900aa4970e5472e52498ae6165a923c66d0cce12aa104c2091c5549163ba87ec99b3159c2c545bd84e633622dcc5bd0cce16e2921c4eb07da05b2920c6630cba122a906c6770d6544b61e785fca13f1a4c92046f18de20efa812c315213d4046415886303ae255a7c8c1d70b213e3e225909c9f0b017402c80571cf237ac2418e6a9de716ec89685bc92c7258c3564e499ad63e3c7c285a11f2135ae6b590110b46404a6b5c5a50b5240924b1c4d72326483491e908b232602a405684d10a8e135c055805b00b239241998ee512c63bcc1be8d6a9de723b418b889c92c7230418b89629c93017402d80591de60b3c7c2420984123922920c05d00b6187c2de523f8f3e153a91ec68b0d51483643e84ff10ed42f602e805b1b0f15cc2dd4d6b922e13fc47e46658d0a199484e411580d242f408a41ef8cda19c40e64095870202540f74d65a0da0e225f8c62b174715ec2da4b9987da1c5e1a183d482e705cc19c87168efb03740a746138d2e1b1a274c4e921550f061e086130f361df208bc17701be045a0bec17d01b644a249dc3510ce507ce13681f2927301241b8491f878e14c2485c36b008e166a3acc1b10abd13962728249222614a433c867d12121d648ff91250832133c485491d883217dc1a883d69217444c124828b0a5247748d9913c9213131c3c991dd025648323acc28b0eb213f427d8ce7171e242c4848d41065218cc89e855f087202d23acc28b1746361c49c8d2d12760ca43198503016a1d6467d479188b2487a272c6790cf619f433a8b99123a247c6b284e51ab6148c36486c5061a0c9c19486050c6618a45f880b51ad6487c2298d230a061e4290fc65d0cb213c4277814907760c1c8fb85ee8cb705241dd84f289cb19e433d8d650cfa2e6432e86750cb648fc193832909ca2fc23c8ccf10eb310e48a344e5923e247427286c50c6648f2272c30d123e2474283852d0d8602d490f857b0dea17fc1dd8241060a1d643c884e5029213f427d8cf11a4644f4045816d0872158c23983f8a47f19ec33a86791aca247c48e86c90d8e14bc2968635247b18a490f80b4a4770bdc588521f89fa) (ReplayFast.packedGroup 6 0x326c2f389cca7d715e40ee859a9f6702347d953e9976212fc5bc5051825641429f3c4ff09f635f29f2d3e518654d062e88ad88e171c2c56f8b2d097e2c0a385d3e70e164d029f3cad509862be29f2c4c5180d4f8e27f84fb18a1267e4ce82eb933e0ba417589b8933b0bdc17c82ed133926a617b82f913514a4e20b8546a3db01ec0408099014e47b2744d3e51d124a4c9f153e5a7d24f9c9f253e99a3e34e425e8c98a7cf12dc2618ca6a7cb330425a8d60a7c7349425c8ca0a7c319dc33e867917714f7e25d8ad0a7bb105c20c932aa7b715bc30385f0a7b3041c23d53d78bc2172c59f53d5a7aa2c8c2848b14a7ab14342858b06a5ef4bdc56452458152151492253d3a7a617842f18984a7a7265c2f38adca7a3178456c53cf9686178456d499b93362b2a9e6d1a7027d4f2e30481c295cb140427c8ae4a0bb107c82e53c9814215029e3cb6b16d248845b353c5885640da4cfc99f05ea2db2973d2e707ed4f0e0598540a7830d0c1eb53bf8c124832862c05121894ef62148425196d4eee33b860d0b9241f29dcc69b03f615cc2db53b78a1a310286bc69b21ad4ed62bc85731ac94ece288920ca76318342e48644a75f4c7417682f716c54eb62dd85b7275710741c353a98a1a12ec0e153a7a0d607821a8c3510b294e967c8921b206d36ce1be870699ab159c0f887a30f5240f43d787eb25361c1c24092b0998f33542ea85e1198d33566d985db19a94e8e28084f919f14ace7b784f925654e861508234a5cb142c97250f7a1ee193a9cfc69124314e7613d8650a73715bc6d85399a73213f427c8d04a73335f42808cfca72f19841635395964213e459653938d3615fc339531da63a319a9c8c5110a16358297cd2f918b54e3e6c184f91b314e3657384fd162d4e06336866927014e2e27c8b1a93170bec4c55389963213e459247f58fea2b2a9c3d385184213f4628538589f2140460f5383a08a1a924bdc1d712f54e060fe85be9feb0ec41d5839f1fe94dfe3a287a1058e4dcc2c7537d86aa11ea49cc45312714dee2bc81dd0b2d4de62b98594a6ef0424017537585d2287249cc47522f20d0c49c537386aa03cc23d53718d36420a9b7c4530096011c23d4ce39a5213f467150b98c224c9c85c91cca6db34c427e8ceaa6d72e1427c8b8694b7296c27c8a5ca6d313f467453679a5e13e469c536589f22bda9b1d32721724d629b0c4fb19714d7e2258d5ca6bb075c0ea8976a6b713ec2818cfea6af13ec9ab53598c2219fc35953578a062b929aacc5b05ea27729a9c4fb09fe2c5a9a8c2fb13194d3e27d850309fe33d29a6c4fb09fe35fa4cdc2fb13354d2e17b89b0a693143435953478fd61ed42d553458ade184493f53438c9e4cfc8458640a2a316742cb836922a14d062628acea67f43cc32b50f7a1ee195a99ec6690d514cee34d82e2a6731a7409084a8a66f10dc2af5335886e1562999cb4d0c222cfa998c4370c9d4cbe15182a101694c6e98d8acaa65b176c917532b8d161b12994c2f1158124ee1a7893a93eb0bc44fa53278ade18442f75325883202d2991c4190c9d4c861b7859aa5fb0bdc57152d3a5862c0c97e8c3ca5874b4c961531f8e8e0b1a98ec2e9176126be17c89aea5f70bdc97d531b8c222b0a98cc67b189d4c5e1748b80a62b0bdc1768b5aa6270bcc4c149b585ee26d2988c2f513954c3e0a49190a61b0bdc61249a785f2269a985c2fb130d4c262069286a60f10341eb530585ee308a655c4b7098632aa954d2a9168d4c0e1a4841507ad4c0620c8640a5ff0bdc5c852fd85d22e4297dc2f513c14be61748ba4a5ef26641778a9ea5eb0a2c32a52f380320dca978c2dd25df04d411a49e58bce173c4f252ed810240e423a84770686040c0175295a52a42c2809c61120254bae2ea85db15b94ba63d091b8a5cf0f7420683f8a3972d948e55289a51231fa972c50d1aa94b8e2ea85d719ad042e1b3810aa5c31ef43d0922ca50738dc56248db91b64a0c96fc8cf05da21ba92fc56f24bd4b760c58330a5b7320c17a89f0a5b3130c570498985f6262296bc2f9135926ee17b82f913754b5601490aaa5a70bdc968c2ed16b94b3e17b8c5c96cb0bdc5b252cd85da2d82965c2f718a54b2617b8c72a58f0bc456152c58d060c5c35a52c395720bc45475087a10e2b02952d2a5157d2a4e1788a92a583069405a52bf8842191295ec4c30d49129634c84a4a5771a5c16f52b98d2616fa95bc3510686165295ac1cb037a165a959c2f718ad4ac62e49232a55f0bdc63b52ad8bc21a92955c60d0b9242c2954c31715354a9e17b8c36a54b0bc454a52a38baa191a637c2f718dd4a762b9929ca5431eec3e78644a0271444809529b8cfe18343594d47a536351a94fc42b15b54a7634685b4a0270df4809529b8c1a34fa94cc6090c22367294bc6090c22350294ac6090c222cf2949c4bb098a3252948c45d0ce541d608e84ae8f7f41d43df528f9b2e36fc66e8d7306fa1424806516d88ba04948b6528d80960dca945cda50a16363a772c5111dc94a2617a82f713dd4a1e20c8654a50b007c0558250a5070bdc940c2e9110521d643a88389a8b181c6a2527f86fa16aa93bc6090baa070a92fc7b30f7a17d292ec31517f1495691286a50cf62c52929c3870b7d4936086848ca497182485851cb98e20ba45da48ed85ee23b28dfc2f71889))) (q (q (ReplayFast.packedGroup 6 0x53c461e4981a976260418a90b0a9f32ad42f38982a9ef0bd44e34d6ba76e30446b58f8a878317b41e054f585ee2612a79c7b70be12ef61878245177953c627f8c66a9df2c4ca76c9d905ea31324d5c4ff1311262e4c58abb13530be44d549899352262455c4dab987a0c545f64d319a6236aaa75c2e301d619caa74c09f013a0cc2a73c4ef19bd539618a8c7ea9c72acc1228b44a1e7370c1228c028e631cc4a7180cb21e60a92249c493092e41aa948c69d2521538e3988656a9c325d417b8976a56b15d430192b529bf180c30e824ea997532c20f818d02ae151287ac5750c0643d42cb54d78576535aa47c05b0156523aa6ed20b0ca91cc60228730a9b750ac53b520b813e02843205023a41642727f7d0231fde1ac480f54d988261102a6bc2bd005d53562088440a9a70a2410054d1a7aa2b52a67c53f09ea05542a3841f299b104432954cb883e43fc0578640a9931acc35c867f17f6531e18a8c7893170bdc4c5531b97a60c7c5b649f38a1a35724c0c2f705f62602184c3150d6e439418449bba6362b124d7cbff0c222fea4c7c9af131d249e48884b3124d266e4cd89bb13e60bd464354c582a603fca61c1a502d9530634e845d057a19caa5fc44f0a224272a5cc6b529721aca9f2d039005e040c23b470b8e160bdc9f254bd85f226cc2e789a4a9770bec17b89930b9e261225fd3e50e160bdc38593e5295626bc17a84bf138d116e0909339095a116c1c4528fa51e36b2a5cd2c5062a2d4c2858b50a96f52ac61e54b582420b72a59c67105bd52c68b784daa7d31c2c9f282f705d24fa45c853e5a7ca305c61e84bf18cd4f969f284c309823032a57c1ad0ac1529e96294a70d6952b661f84fb18b93f1e21390269e3b0cdc19c8f1c9e530c541824f1f9e3e0cdc19d8f289e3f3f1c19c8f1ea957274417a8b02a9530c5ca53c31516ad52965f68bdd096a2fcaa4ad27b2929528e0aa84f4a9430c5418290e50d71470627d8bf481cf470411582270432386a072c0e501ce19caa4fc0eb05cd517e33b945ea93b1a342dd52c183564b02a4dc1850661266e4cd8b4ca9331a3434d82eaa1ab0b7c86a8330a92f42ac0b6549583220b72a49c121095d4bee17c89b6935f4bec4d78c66931f2cb44c782fb157d524618a8fb6a91f0164054833105b9523623084f0a91714ac09384ae9ad319e46b4543b95120c7c55142eb92fe0baa9b6c42b277a322a97bc4bf1ff90bae17592f6933b50ec61f497f933a25fa9add35b26d95226021808ea90f117c1eb49f985ee27e2696cd2d187552161ad8cdaa87b0bdc62043d987760fd21e2c3f507b20f148334d21a87a3062521cd21098612dc5214d2194b212f45204cab9956327425e8d20a907301c25e8c2ea9031a642db547fa44a1a9417b93189ae319dc33d8d70a8fb0bdc2ed85d5182951ee33f8d66a8f3027c04e8332a5134a245a2547783ae07544be442f87fa10baa3ac3410715514ea298b48a8e715a42f754718b8a36f2a37c5db0bba17544e2546d85da27ea5bec4fb0a062df267cc4fb0a0633e2476c8ed05e251ae17b8a9a91db23b4562546989f62c8a696c2f71601339e69684fd19cd519e226844b188146de30491b72449516e1ae945aa4ff181c93f54659506075c5a4542f86b650baa31c7fd0d6d518634094470d655086a108264a8bf1a043418b9aa6d302842a44cfd99fa13ec9b44cfd9a5e140c67e545da16a07c2a2dc35b1925450e8a186c4a8b311342278d24a10f10e421880b496cb2d948434b9d89f62e72a2bc3cb005d515636c93c4a8a7175c56f4d0189fa3402a28cda90bae3302a27c66d08aa4eb281fc57d207d51362bf81f70b75512e58484bd15a951261af847aa88f436c24654458d32420aa21d09115fd510608682dc9dd33ba43f1543f8a0e4d3a9bad375147550f617b8ae08feb1fd417682f716dd50ee17b8b04a8732d3464382e917814c5e98b8c2aa86f1a748534f179e2e2c92a1ac2f715f55096a12902aa63b4c7459652cda59a2a4e17b8a92a59b4b3455e54338c3e48dc32891070c9d4c5e98b8af0a5ff4be459052d1a5a20bc497f8a8ea5a34b4455c52e1a5c2509a9a6c6a5208a4802905c7890fc51e6690587cc8a2f025c3cc8516a53310841fa47418ad2112c36987a30e8246e423582c69b574d3469d4da1a53236846d5497b83aa25ea698c4ff09f234c290cd2190cd250a28d0d1a10be150c61aa858ea85f175c936542d8a1614346ad542b89fe296aa14c10709ae11da9dbc50b276d509e2b485f084c7075c1319425a8424802a11c1d71f22098ca10c73d0f59507e27f84f9192d4d9627f9364a83b06ac06c541b8a6e0f1c2795419882e1502a0bc41912760f72a0ac1d7282717148cc541185d22dd2a07c4a90956106c2a2540d8b2a502e02581e0a81302842a347618db21d82a03c0b10881501614b9225236a192aa01c2970c8d500622d8672a2730eec89c53ff8a1a4a6a9fec67f19514fee14c8646a7f31ebc3e6533da67a13d26d0c6071b414fde28084ff15c54fd630486830d654fce20b83d6a7e311649d653efa76246d4958534f8c0a1b12693c2e9189916662b9859899bf4d3c66f4ce1803200b41b74cdf99c2140427c8cde99c3338427e8d26a7db32242808c98939b27342e785d113794c4e0ef859c92ff25fc178931292ff25fc17d8a88939b) (ReplayFast.packedGroup 6 0x6dca30427785ee0c5455241b79822184460940619eae3efc03086b104ed018675980611cf101ce7f78fe900e63efc0db82779cfa3adc030c25b00c106de13b86b10bda3acc0db8ec680e739547f083a300e555feaac84daaafb0dac98953cda79a05b2abdd2dd05b955e660585cf18a943562ce8595045a4352ab9c36b06c612fc15080a7015a02c4a6b83312ae60d8c1b5906d023655daa93c6412a4d55de16e822d0b2e55d6337866705c155ce2bc81dd03ea0732ab8c13d04755376047918529b955be0d6816d028e04fc26791a6aadb19dca3d52d9960a4b645a6556b802600841b7556985420a8c83d948f2ace0dbc01385772ac608cc2cb556182da01f4ab0816caacb06b4ab25567835a005402080492acb04fc0b6811f2ac242aaab1c1ad0ac605142ae8191226d55860aa80b5086a14842af4fd58aea46047ea555fa49215cc0fd952503be1fcaa58c4db296252d4aaec19306615566090916b293604faa93c4410c9d14c627784f50a62063405a53eda7da13fc2818c8ca97b52f432784ef081a1102a92c69b0b753d9603680d89ec301b411e4f579eae3d847b2551f88a6115c855550b85ee4f5286ac66f0cce4352a30c44b28c127ce9c889f31af953ee8f594f5a8b200baa5ed4d50c9e107c3205245a48a321aa00c18502d949866a186111a91481634e94009ad303fc85b4731a4ea35a225fc4bf0e6246361b293d906ca4632398c4bf0e62261c39884bf240a263c9308501262149862808c2aa40b26044c78987820e06b426a855d02da044c23b498193020bec17b8501130d260628089a6897f12fc9249379009615cc1759527037e078434d81fd06c20b8c16f85b7275a049c3118330897f1cc41758981096212fc90294b7035a158c2ae8437087a4984aac9363982e12d46265261835a147c090852b028a549403752059312130c8aad15505f653d28aacab505f226924c0c2eb13361cc4a85948f2aba10dc1fa83bb130252dc0d685630abe133c283947b24c24d8c8aa920525114986a5b83bb2a3e49841e789bb89f653e24c0c43707ea26244dd94fb1302481630292050ca926ee21b94bd035a157c28384fb13760f3c96b555daa32556ea5b95572ab3140c988d31115e1555e2818c2aaa332624aab82fb05ee5462aabc9890a06269e4d38ab6aa17263caa9950aa9f34d5459051fd98f228ec5e986110ade47f2a5ed4bd29f155560f081bb286d4b5e96b8abcaaa726ac4c75539829254e28b9c24522e555460b184f4aa9f01240b1836f068a13d2aa6c61d2a5a1952aa5c24504bd55262e88c10aa8f147caa181610ab955162e88ca8a907520c25b84c31811550e28f9190aa832bdc27e8ae2aa7f13ec27e8c1aaa7b114c27a816308f554ee083921caa630df46b9551f982e31e42e989b8a40b10dc1fa83c9079e48142ba90ef2a5a44f42af8563099e1522a8dc771204d54662818986954f2aa42818aa6a81b0d8c22a847aa643185c2ff5309a56e0f6a96ad51b23865032943c4f500fa00ba83ac0952a613f56a8193209f373e6c69c850119d13e6e27f85031a093d8e96a824e8e031c047ca8e9504ba3d127a8c0812a3d3a6674c92b727e63d2e8b384ef261254ba75ac66d0cce15e48b784af23d241d274fcfd51d6a097412c8f632a323ef274cd2b707b60f74219928693a713fc4e94e8d9d1a3e6c74f825b1ea13a36746825704ba3a62746ce8d04b23d2aa9cc24122e5283e18b8315141d3fa67f49016aa6f0c541834f618d623d82918d4d7246154d651784ff1469406687e84f30822151a7f4d0190d623fa2a99c099014a0a926b5cd6b18194fc633493f0aa6316e4a409068a91b055ca46427984f2094a918c459246154be95b83d6aa4702cca91552d84f209fc2ff552b84f2093aa94c2450609549e9bc95272491501e04e9406a41753649058650a1eb15d42cb90f500961652877c0af21dd549e02590ada15a0dbaa92c017020a525aa91c0a1054954660de8254a81b540ca9195188e0b3fb477c8f8b1e221c147dd41bf8cde06fca0655238c364c248ac5521831642aa3bbc0290eed547e1a1802eaa3b0d0c98483d480e73d5c7518e551f4a096c0395321a2b215d4a6f8019005a4c82a8dc5750bfe180c30d9519a56e0f528e0d1c117d9545ea718a0aaa2b0d3c1ea551388a64f62a88c66d09e94da604e9368a2ab53243fd87fd0f1a4554a8982f52a2227644f689c706fa4742a89cb1315be3e3c59f551185ea0ad44ec844b0e1149864cd89bb296e4a249b18c1715922f4c63c926118994d8e9b189ed05ea2cfa4ddd4fb137551ee93a947aa4c30ad42b79260a2ab2fcc5fd8f8f17b91cc639891550b39543e090943722d654361438200a2ab1cc4021915503c14a4e94984f4aa1713fca5b550985161902a83c41b071154165e785cf17853efe7df86b11f7543ce8798a84a48b300c1878bc0a0eb199c33690752489540e2ba91590c0606f4a6f4fcd87960fc27e5cb610a162d8a723ce471f960e5c7e64e69872a39a2922d06d248a00baa80d11d222e194aa2cc46102ae5164a7fd3f309e9516627784f107ae055c836535fa8b24d7c69754fd82aa13c2947c53f251d26ee91281c30fc626ec81e89b505f24d644d954fb85ee260417d89950c22264aa6cc65729b219420cac11f032953c634d94d70ce54c6ea54931aa977)) (q (ReplayFast.packedGroup 6 0x454407f8497057e03c408d811d09b63f2a15fc6670cde03a415f80e90ae6199c337832d15423b1ca5d94db29523d64760901313e6505ca6584db1fd9404e2b991170cce19b449494cb1d693d66930907b09fe3692760cfa71d823d647eac2c529c53b1e3588a9389f24b32494d07720ce12ba24bc0ff0cce19bc33684b11d120474a07815301e10f0608d82e2857f0b8c17081f925b90a360918361097e4dec0db825507be190c2cb828d00fa01ec04080a3014a029c1fa83312032151449482bf1d8e2a4c1e084db025e1a7424b916a95272a4c6b5c8d105d22212549c2ed05ee21ca494c4b11d123f549f442bf814e028c2a280a50662020432182bf15260f067ea83871d321904328822d0782254c6b5892887830f047dd826f1fd93f5609093390ce245aa763d353108d2a4e03e807b02da028c052833109b6478c09e957f0d3a125ea5a867103f6413c25742bf9d8e484a146c4bf0b2e048c1b0937b036e09547a5802f057e03fc7ea828d092e136c7449016892f03fc08e901307de05ac32b8233027d0a3607f814902ca054c07480ed01de058482383f50ce604fc26d8433087619d434e8699092e08bc11980b5065a2a8414686051525405e7e594d702363f140a1822f05c53f2e29f832d1a623b1c78fc9f3297652a47f64ec7a5a213fc3584d6b8a7e3a2426d89f31d8e0bdc6b543c19f764034810901f1f16405c2d2833f07813b1e6908ec729a135ae6b591bb1cfb315427c8c6095272a4ca6d94bb1e3e52e494587fb0ea645cc8e04a93a7d21ac473e8f1f0a162a4a73ece7d09f255e40e14e7d8a163f2a550d4ad154239f45e0507b8c224ccc1748bb69f973f2c1768abc857f11840ab84f523060fa41e3933f057d411e07f80e902c20502809c0ff023a3f1422e83f5298a05b4219843b281e02d409e82a1047a0a243284fd587d24c8c1ee4fc58cd219ac07841b7824615d40db8f6586ca16527a5c369262506de25f812326f615d42ca859706d2540c8c183e9079206dc65582bf81023d44a6280b525820a8c7b241b7854218743294123897e048c9bd81b72afa14c465582be9d6f15cc74c4ae5848a3ea215fc98709aa01ec9f24123897e06dc298957d26f6048c65582bf23f653d215fc4bf036e14c4572857321220afc74cc69b03f64eb273ec2e916993486a8593b6818f031c0474caba91e236a572c4bf036e048c9bd8255057e482c15182a121aa55cca934aa795ca4e32298c57706c6165215fd3990d624e1c17b8ae4824712fc0db957d26f615d42ca859706c60afc8fd84530a62540ca4792ed1ea20f4491894d708e652340ab8547024603c2298c1b7097e0afc8fd85750b2a0d8c2cb957d26f6236c9f2802f020e4244a81948d02ae0f44242854702da027404742bf8aea4b542cb41b7897e4dec8b381b726f249242b9955f20f655ac0ef918106de009c29882bf035a511487c84f5224e553c0b282332799290e60f82f726ad14c61b78341004e55ac83d82bf288a337c27a84ef02aa533c2a3822d0c4216e20dbc4bf22ce39f42988fd51d6e523c0db84b11f8a348474c86511e96551c27a86050a0e052452194a5154e32ac6b98cdd096a3542655d47b061253243fd87532a6e0ad4a8b4aa7a6c630f2521ccab2906290c17b92d9241a1fec3a99173154d3f167ea931505460a84047956921a934868b3937b05424d6c86a816120f63d4427a41b78a62404c25f8eb7291e3f5473e9167035a4d6c74c94dd0ca2195c7a5912509ea181421a85070aa2058ca848141021a06dc74f8c4d190e31fc61e8c7915922f4c6909275089615bc78ec2b5208d3a7e78e8fc49a4347f463f41b7836e3484a3082f7141a3a7c5a0546198f628f474fc5cf1d3d06de0db82f7154e0c547e2cfc506763c9a0dbc1c3036e173c61b9461188d4d6e9bd82a30542023c86a956120f63d44aa750139d6e12fc2988fd51cfa404c98ad4dd0ca2195c21a86412a1202bc0fc82dd047a046c098812d292d404e67e84bf22ce14c47ea8eb71cfa3efc15182a1045a43541b78341262a009c83d808f0466523cab49565025e55dc19880b10326190480953158d3a522c984c3312969404e9ad8c1f05ee4d5c5678aff15fa2bd48098af6983f54fc60f850318614a9612287f89d6f14c475b90f9224f195c7ea8e99035a459c7a5912509ea15448d38163028143e667e92d126ae140c98a4eb7897e14c446d8e7d1f7e459c15182a10466023cab780ff02c63adc267869f224e020427a8cfd25a213ec28188f29d6f06b4ab191e9028914c67ea853124151ac69d792a48a6312fc29882a122ce3adca4790d520f64dec73e8f5106de0d047df823319be13d427790f90d613b1e8dd8b268a6312fc73e82a105463f548b3937b11b6337c29885950aee3b1ca2c92868a6341ec1b78f51057e009c39085310d3d3efe2ce85970aee0dba75bcfd524163f5426d8e7d097e4dec1508eb70b2a43542bb88db29f6337a763d52f261251648364eb7897e0a8426d8e7d22ce4dec83d956b06de3d442bb83410b2e08b4a5882bf0e42125ca734aa185e20bdc5504e7d897e4dec009801703be4c4c0228041047608fc13d82050546559c25f937b03be4c4c020823f047609ec10282a30b2e15d433780490036459caac8e7d0c9a52f466f4e7d871619bcabf86b18f7e4fb20dbcc071812) (q (ReplayFast.packedGroup 6 0x2ac00f884912da093c426484991d2225c428805b00b20b7402e88490b9654944af484991d210ac18688490eae3fb43fc8149048217fc36184f909e224f2424c6d9206e20aa410c0ad001a004c43b88310042016c02c84bb0cf60bdc176886f05ba2144171888b061a19c444e882111921784956842b0fca1fac3a986d91fda1fe40a4824110ce2124462486780ba016c32286050c0e4ae446048498bfe1b0c27c88489043008441880ad001a004c43b884105da0bdc02d805910de0b8c338889d11160b7418688510cf612ec055801f020e11ec410824f109a231412287f90a021d5445087e706ca1a942ed88ba909b18642ff484989e222b2420c013001a008442084ff1149210617b8916802748f4056400d815a004c422800d0d57135c82d400d801a236a009c4ff0041003605680211072003440382fb0d56218a006c849004202b43558863097620d4418805b00b20b8c158867105ba0c3441e800d0fca1fb43f787530f3e1d8c183814911be20f4010883900b6015c009801f109a1094420810708f63b7c1b2819703ce3f8419e484d909a219a006d0a1001a215a433c05900ae153c0cb8fee909b141c284884c8d57416c26b88b2847348fc3f6416783ce08e2056c0ad109222a4174948f10f102b665580ad0042258c26b850d122102b602c80570286041c7f480ad0152151c01081070d5614347c289631f4a016477c805b1f16015c0a28217059e05740b38f111d6602e401886f68d5700844188849110e219c355488792c621de490886785ee22a2355c6ab12e120c633488672852219c347868b12c60084348894d10621a8443a89270a1a3f2a433c0211062219c2608669110e21dc84888a4910f12c484788fc90ef0084418886709821a74178909110ed219e418866911a612c48478fa4906320c4433896310c621d4443886712c632aa433c83110ea008443388d30d161a44347894d1f970ba442448d390ea218c490869d2501219e4188875004211fc433886312e2221e34b928090cf0084286883110ea1a2c348886705d2221a43ac021119e258c345868f11a61434454483190ea20e441880210d423f2c454850d11a61a5c96f4fcb8d3a4b7a43ac2f71062008443a869d0d2e3f2c424483180b6016480082f705e220c434d869705ba215c433830d092e173c41e500180b6016441c82ed10de1a6c34b82dd1182234c18684970b9e22727f8c5fb07ad3fbe083813e9fdb0ad41834fe98042244627f89109fc30a3c11a484d89e221327e5c50d10cd3dde1668f769f770e5c7ff4ed78ea60c1a4b8c9710a1a24824a6c8790a1a221a4a3c7530609245e27f890c91bf0084459c4ff108921f634a805d00b2116429984ae90a3016c02c88178cde199c17146d3856a1b4a006c05d00b6016400640218042253442882f7116500864b1850711be008440b891709a246ca010c02100ba016c02c80571bb63b441d18ed4902f00844b180ab0152017402d8487232621f41668f77247a0cca010c021232621f2010c2cf1fc23eec40b919310fa016c02b823d247a02b405580a90136017402c82cb0042111432683330b723b5c77385a1128d008646f805d00ae008400987bf24b2135c2688373122e3f2c9354fe1a32621f491e80ab0152017402c82cb06663b827ddcfbb11653f2e2b9805d00b652727e2ce070b353eee17a88509f4b11fc47e890d096625323e4c67f0f913d66348903a9eaf01448374f27807e425278fc08b07893b1e2dc85b70afa0e1a760c6930c6a1b1a75ad43321513a8e73c8b6886df01241b74e798d1640ea734c52f0abd395606a90cc9a43135423b4b69977651ac5b44aa185320cf2494c625227d1fde1e384ee8e0b09fc8e344bf8a46157a24bc7f724491016022804902d90e8604f80a10c790afe05780b10c7904662ff80950b7d00060918001057e32ac08c42bf886e4cfc32793790b2a0fc42ba9300823312fc0918001086e480c7a5937b06c200bc32b82a3057e4cfc32781ad01fe133c2af9063083e054ca62852502322e647e292b50c8249242b9822d27590afe2ac8563034e418a146c07b01020fda13bc07d010213d20dbc3a11cbe39a473d412da5ba0b82095c1250956541c2544073a03e40341d18e7880c3535c94840018246463465584bf02463d2c9bd80010b2a19b4337857700e60184017906d023b01f404080a321fe3dea039c4bf000216542bb866f0cda4de49bd81b704aa048c7a592e700f600bc07f849700e603c408d811d09b60e2c09587f5251d04ae29f84db065a3c7c3588d2120023eec7888fed203e4034181839504ee5412039c0ff097e16542bb92e71e96054c074815f00e6136c0a040738aee199c336937912520fc4219911d0a8a3ad2000c4bf02463d2c9bd8361051a19b4337800100c23d44943406181fe52340ab80f109ea047408c83c70a8d000614685930ae6199c337812306c212fc9bd81b704aa3d2c10382bf0046028c05280a7276a0cc432085451d6a136c744870505c200044b988d505ee21a2000c0a3014e1514040807b00fa3fbc7f48073025604b40308e551fda3e947f08ea31e4e3fc402780b912a605d4202827107460002039cf5702da04c403947058146029c2a280a500fa09548f482050e0a254c47f84ff12310afe14685930cde19b40918361097e4dec0db82551e96) (ReplayFast.packedGroup 6 0x20403d807d090207cc0298dd11b92138c6e94053a2d607544af80a50146020403e80731bf639cc204817b0666167c05380a5010201c4164869b05b216e45248e23043209b402980bd017e39c47224073a2d607540f9895f0146008c03983bd09ee04a434d82d92a4a15ec354896889ef1b540f9c0a5014607cc199438389ee24fa0f9c08100fa1a6c16c95250cda13dc354893e80e7257c19f840303aa45ac2cf80a3004601cc39683bf0ef2431c3938383070211fc1ca812905920b640f98e1e8e5b0cfc201859f0146008c03e86d502522ef4396876f07020e546fb84e31cc11b5619f84030b3e0294051807d08fe1b541c1407392be07542cf877b09ba07548b5859f12be02940518027002a01f41b8837300e61b563b686d5177a0cca039c33f0806167c05380a50146020403d802307060e0423f839f02521a6c16c85b91492480c4a983f500e638a432684d7043208f440c4bbd85920b640f98df109c638a23bdc33f0806028c0138023002a0efc3bc90c70e4e0e0c1c0847f073e04a41b982c905b247ec0f98e2709ae24fa240c59f12be0204013801500fa37646f58de509c610240bd833f177a0efc3bc877b218e1d9c1c183810efa12041ca8dd51bd237842398372977b02046f2807b1b8e009c00a83df07c60dc46f041d5a1160752417c0a701461514266854883cb2ef441741d590ca256400a807f004a01f46b5869b2382226440c81e503aa38446f783031c1947060fd85bb0cde0b7a8b5d23d22d621928ddc8190bbe23aa8b5d23d12b245ac44291050b7207ec46882f5103145ae91e82e911a13fbe349857b1fdd44fe1818e4e92bf44fc845895900fe38cc0408e65220625a42f68e6f12be441630f8e6ba3ea25ba4afc07f1c66020473285ed1cde256405380a512be441490188fb1cd623ac1ac8e5aa27f44fc8b5918392b243fe2e288ea9cd7009c00a88fb06ea0ef48fd893e92bf25cc05380a3010201f44a890ff00fa37e40408e6b12be143449f892508b213da8b5d23d0d52029c052802524121a44320820522a739bc2d18e20a27f258405280252326081443f8e21014a028c91e83330596393a897d0d500fe38cc0408e651cde17b44b4929d12b5449e224865f286211ea703c3651c0e458288ec5db0cf6445e9c1922c9f0b176c7c250f9878e14842774d01a74634046bc50d580fe020487648678bae219a860c5330fad42d62df90690bf941f6118813e96232c442158ad0a0f72c2c2ed8ad0935353b417b89a8a0ef42d42c5506f959e0bdc603506796120bdc621504f85ee212a823c9290491411629d9118a03310f480c50218c4e194280fc7050c9d40660d88562a02f1a6c1735013856a4046122830a9f9718643278fcb0ca10f8630383e124414036122942487bb074c900434f869e139c1ee50078c0a19127f7c6290b691fc600c87f09eeb0d9423a406180c200ba382c41f0e093d0e34a853d0d913856a6b93708427172c93f420d947231d41228bce841308341048e14841b3d0c109820d1ea53d0e7a1821d1ee903ee01880fa809f013c7f75001940e2abc1228b3a9fdf014402a8de29fd311447f0c69d024212aa7e5d32b220e42327d2c681288e1ada7c5c44b0d02434c28684b3288d031e01e80c69f1311448a94f85a65a130c9c14f81809211d27bbc31f056e0c12788c6090be13be62bd93209dbf1704306867f20f93ace21b83f099ab185c37a4cab8cd252ca5f3cc7b179e0c7c5b3406581720192546c40f0719294e2ac80d50ab9293e5278f810b423e22527c5a50b46401a524c63d218218fa51fc1d103a62cda50ac5df1b6d25e64ac882d03ae2192477c8e711ca23ac9dd88ee92e302d401281fe92db15d4a968be692cf473c127495f9cd6138c7324957882e1c5a4a6d1cf2109249e04e80b1088503ae0758128924310349e04917877613ba47cc01711f1244615b830691fb164c46448f980560dc246fc2cf1eed0d2620a8349071d183e29184f08a1f183c28786b2914322845ad82f71519228617882ed156d209e0908144904b209c4508a55104a27ec51f85db0b9e294452993790ae60bb450a8e990a62557a44bc61f0b69209e4508a5513f60be44bc482591422954412869d28da2852412c89712f2228452a89fb104a209c51f85db0b9e2944529924903be0bb450a81fb11a7221ca6b94369193012c0f348979142225a459c1fd03c1228635688a109ae2922450c6ad09fe1364527489794aa179c51f48878afa0e142dd48838cf218443594879a3c21ada43bc41707a9219e21383590c8a486c2c543e187c21912424c5d506b6130c2c8904525591d763ae85aa908315ec2db482b8b923352410c3f9088a0f241fb47e9861a07ac16f46fb8f6a1ffa374c6e90d491bbe1e984ee8dcf3edc86581f08dbf4a842f741cb80963d420bec533225d02265db8c7905d22cfa03cc40300aa01e40bb86ef0dce022207dc04f0dbd02b60be80db0e061bec07d402184a6093c0e585fc803f05fc3f440138aea17fa006c6190ca1000e41080ad001a004c42088310042016c02c88cf05d2220c16e82e3061a19c4474801f12ce4a1444b8003084a23e44158245020e1fe423d875506aa0d943d08957202246e2001c05900ae13e4280893d11f2041c09f847b1056058412284f507d2000a00fc05b00b20b8c33888510042))))) (q (q (q (ReplayFast.packedGroup 6 0x8a41118f3c80ab007c1158818803f01cc00f919300f1007e0399193003d014e03b85a30b423daa00fc05300aa025c86a896912c220b42b788d1003e226412281510ca218142f887c30e7a1d6c43287f9046e0cdc0e7954a803f23440298055105a025c4b090d512d2029c052807b00fe007c31d896f0c0e0a647cf8ea11c96096c1178f54803f07ac0298055105a234486a8969012e25842b78073014e029444c82450ca2181432085f10d2e1ef43e187a70eb6007c11785970cda23ac098830d0d860c14a49865d124a0df42d9413182f201fc117859706720cdc33781311e2905e603f8e31045e0e0200fc0a7014a01fc03e8df31c6638bc2d083371c7a007c320413182620b820a8c09712c2014c86a8969014e029403f863b12de181c03bcfb10b4a3dc202ac05500a601cca999193012e20b44b090d512d201fc116823302ee01da02ac05300e654cc8c98097105a43544b489610b2e16743368277127e054447d83bd00aa05de122889882a30d9427d890e80ab020403f8e350462015204bc05300e615cca9281fb2492005401281e080f3206443282f511a101ce039908b23cd01ce03c807280ef38cc2d28e1880e70cfc0298073012e435405380a50c82054403b912e812f026400a806f0466165c33386a923cd01ce19f807280f348f48f3407380a64354040807b00e201fc03e807305222014442896911a247a444c8179061e37d47188dcd1ca238fc6ef8247048a02f4201817701be01e404b83bd0ece053a148c05300e60a4484588c3247a0542148d23d00a601cc86a80a7014a422c32081510ca20a420a8c0a500a643540538641004a08140a8915285230294053864112ba259443f895b0c120c5c72c407780a6435403b815112b505e603f807d1c6644fc6fc41518b4a0542039d1e7247a01cc17791e921aa020403f807d06ea0c541bf829102f20e0411782e90d523b4c42f81d5048a213c2708efe870301ec03f870085234354040807b00e201fc03e8881048a3a547d08fa31dfe3e5476d80bd08060a440bb90c486ff01cc40f82e910390dd644482e910d10bbe03991e510d501ce446887321aa231c4118245118e029c052807f247a1aa446a868d063e0dd4461405380a601cc177433f814a028c19542ef867e256487f896105de23ac2eb896f06fe0e0430f85b9046219421c0c0a501460cca1bfc07f1df2221403d90a911a225cc18b837f046208bc380882c86ff1a0c18b89690ad216e43028899258a0adc3fd87530f761c24488947309c2112413b893e85df0bbc40c40058cd60012177c88505de234219fc07b00fa1ab4136c13d027605b20eac08100fa19a427a4073a32601ca0bdc94509f224ba039c05302f625640bc81d512de17044b0869b03f601ca0eac95900fe09b477c81d484db014c0bd897312d223441368899062a0cfa1bac6410c223e9a19fc899002a00940f3807f105a25e41228f4484db0294051833083ab43fc4b0417ba47a25648c1896102f207ec88285b882f302648874055810201fc7d485a51ed9007e35782c9010201fc71a8e311c7a100c16c86c31bba38e406f8177090e138c28e86d7003d014e02a805302f205ec8c9895882f701542e2919311d505e68c9896080ab014c4af817b00aa05442d286a912c105460528025040a028c03f807d1c3237c41998e1d017f0c0c446886b062e226a02ac0a5004a0814040807f0d5e015405f8e191c4607547168403067e1684138861512aa256c3e3910b218e25742eb838080ab015405fc5a5017d015602a80bfa47a258202ac0a5004a081402a91e91bb501560528025040a0204711833f080601ec6e5807d1be201fc70c86af00aa029c051807101be05dc1368e290d863874137830306ea11fc2418e2702f2150426e81510e2a1d9c3bf8097078602f405f85eb1c3644cc71241798aa2389405f817886eb009c00a83750b8a0e7c1ca89591236389c70f84c906e50dd647588dd09a2416a136c07d1be205dc0408e23067e100c0138015090e138c28e87970f2a431c376837f077e0e541ef83711c3d05ee0528025040a028c011817b0d161a544b08129124a16942d08ddb1c5a121c35e8e2882f7199c0528025040a028c199807703e605ec44041f3810201fc301417b92b625ac44a85a5063e387203bd1e9014a009410280a700fe17ac320807702f607542d2887f12ca0c7c44941d59c3217b4716417b9c6217b472c4077814a009410280811ca237947118a4f05a221fa029c0a5014645ac0ea80530d360cca039c0a7014a3bca029c17b00ee014c086895f00e619b425786a9010201f449f8925090e39cc2708dfe80e716ec0ea916b014a028c039417ba2d6075405280a3010201f427a86690cda16ec039c33303f61aa48dd895880a7167c4af808100f6009c00a805300e6371c6f2807709ba47ec0bd83731bc105ee19f8403072a0f8c378838080ef01cc8b5895f014e028c01380150a8a1524417869900ee05ec2a883730aa623aa0bdc95903e605ea03bc451098e12aa039c1d522d6029c0518027002a01cc24e849923d61514417895903e601dc0bd41f3a40639aa0bdc90f12b2257c013801506ea23ec1ae88eb073e397a039c0a701460204011807d0252152416c95112a49014e0ea916b010201fc03e80531be638d46ee8e3909c607ca029c1d522d6) (ReplayFast.packedGroup 6 0x63423f84c91c9e378c6fc81e501be388401a82d107fa045c73287030bf61c3c0a68e328073047432b864f267e186c30b84dd0436036c71091d503ca384c23284c908e6151c6eb816f0322063401c8de31bf2037c388814e8437193c32b815109a6149483180cb043608c61e7891d0181086e1fa836d23123de206dc11d0c9e186c06d818d01f347642a340db8bd637e499e83cf123a17ec71981b90182132423985471bae064c06e87131c9d03068c0836c806b151429f927b0322063423f8e4f1bc61cfc6fc40338c9e186c1da9263023a17ac26c803508ca1324239846f0a8e14fc7618191032606340198ef11fbe13d478580db0bf63eac07c824b0df100d60a8864f0c364cfc32b801d238e3cc430b81e51f06086c118836d07be08cc7ad803506e600b41484035818201240228ec31d5a00d4140429186e60d1c1a194de8467012c1b9802d119108c632b933f0c9e185c0f28f8302a2186c8e38f31018204747bc804b046208cc15180b503223bc4830816f0b7a3f7a119c1e11ef108c67bc81dd19c2124c87a83cf0a7d07968ea8f792326081400c802d06e505e62a886ac82a3466c41886a8823b416c8f786191f964cac32785070aa2258a029c2f7101100760a88053023a07940a8817904660074032c5730c3e1a4c03285b4803b08c400e85cf00a613f447b42338462014c26e80b8846300742e781e502a205e402980fb017e13ec48340bf8ae6187c91b8693017e16d20f2c17902a20074350800083ab210c17b88a2826304c44234179803a05e42ed8151023a014a0bcc01d10aa0bdc45f415182f2054444f417982a200742f088ca82a3007418885e105ee2182029c0a70132020403d807f00fa08c40f2823302a23dec28384f50cda180c029817907ea1084222807d010213d4336866921fa007435080a7014a009c8ff83870c7a16d447785cf0bc225720bcc291003a0bdc45385031145014e03e808121fa029c0138387002a01f404090fd09ea19b40bc82ef0b2a0c4c01281e700a619c433480a5014607542da809706620dfc2b1833f0c9a3a7c411437f814a028c198801d0d4204bc17088a106eb140c969433f80f601fc2b1864d1d190c4e00e94830622176c261890486230bdc41f42ef804e0dba148c8470a06210a029c595003a014c47185cf12a908ce083823182ce07960a881e5035a47ec00e82310466091e17b88b68467140427f88f0846347ec9fb8852845708ac25b84c1123108ae47f84bb120507960bc807d010213cc03d855507e905e603e808109ea11648fd801d00f6009c901809707ea412c0ea81790b9e236427f88e083ab19b4334889682f3241c27f894882a3213c0a8801c82cf01ec03e816c82a30bdc457413185ee229a094c1f30cda09da08ec4fd09f2235c90188e081f70d9414640b9817223d427c88f2817313f4280892a80a700742ed85c311c90076029801d12a2485c05c40bfa6f249240318651094641540a28169028502e600e80532425025e053811c803b00740138023002a00948458d6480a70074053802700a613341c3405380a6480c47d807123f6140c487407189fa24fa032c0a7004e187c124838680a7029405180650662014c881896911a225bc0528099010201fc44c807123fe24fc44c8053220625a4468896f014a026403f807d105a0aac14c824509c23bf2032c01d00a6440c46880a7004e22640329113070d01c641682ab053209147cc406592d225bc05380a500fe25cc31e8315233e20b2029c01d004e005401280231ac9007eaa5824529e61cd200ec01d003e025c02988d080bf07ec11e4053817e007c00e805f002a0094029869b03f6361c0f3823a80a7007c00e8097105a04a4321820700fe2584098858721aa01c405c8969051e2264122805301f6193403283a3076a3eaa098c01f003a025c8c140b9803e007404b8961105a161c86a896900e20a3c8ea81770252190c00f801d012e219405f82c9040e01fc03e80fb017200c403283b707463d247d68f01058a1bdc75e812f1db9019601885e900ca1d7c37140fb8ade01ec03f82611d2e1cd42d094f280e3007c00e809712c243544b4856f025221941038899048a194430285f10f861d6c3fc831306220cdc040807b00e201fc7cc8f971d260e8c07d4129817e007c00e809700be029c052809900fe25bc41682ab053204a44b085c112b243544b4863b0c0e05dc7cf4129802a009434d81fb1b0e059a05fc01f003a479c04bd193247a02fc84580a50146464c91e8333012e017c053801500fe009403e8205047604a40f390d50c82014c098815103ca226a0a8c315062e21aa098cf030b4a3bea094c12910b103ee20180b901f5025e91e8097232602fe46a888d014a028c19880a7004a47a443986a9063e1a3434781d5040a15244558ee5115d025e05280a3247a0cc40538025012e02fc41b8315232647a441986a90d1a1a3c0ea82050a92212c772884e817f464c05280a3247a0cc4053808100fe0094354868d0d1e48240ea82050c8215240948053149e02fc1748ff309c621ea094c2e910fd025e91e8869247a464c174888880ab0e8c931401d803e01548c9801c80ef029c05191fb09a613242a0401da47a1aa434781d50456028c0538549004604a40528333003a02644b888111016206c406881510260c3c77240738436)) (q (ReplayFast.packedGroup 6 0x250c5918121099e0be44ef81fb20864ce4255943705ba149c1c294d700d6138c0a284890469138e023803f028508261048677259e2c8a104c4f70a3a082430f84e30a8a155662882f7162d151631986350cf619f42a28937126a35645d0852922260ca405a84cf14a5151631986350cfa15142aa8b61222624242948329115e22b48a388ad115e421c60f45558a8a19ec62045458c6a15142ab91130aa9155e33d8bef0d86155c26785588b430a6455087610c8d155e33e8b51111e22441948e5523e5151631986050cf619642a284210c8a1f3c3dd85f1048a16843618a6b23e6155c06a91b310520e7a2d0d11314d515162a285290aab19ec17b8b068a8b18cc31a86750d9215642af8185036219ec2678913122a02d2104c4f70cf619e44998d771262355c889828b0a8a18ec0508413099e08222a2c6790cfa2e7c33d8d570a52444c194893112661514823451d8cf619e433e801d0a3a138c30f86270c4a2e7c6bb89311aae14a488983292281151621e87588a3b19e42f08cb3195e19d42ea85450bc219f428e852f0d920ca45ba4545a17a24b228ec6330c6a178400e867b0a3a14a4652451d816a451c21c8c8b194a24242818c9689ef19ec33c867d0c5218c43178933173e35dc4988d570a5224248898d29065202d43ac8679087213a62818cf689c713946bd44e18102016c1449324899335eca168d9489470634a0c44a1a09a255c2ac449d8cd219c4170449b86fa16c224cc0c5203202d224acb3b0b922d0a189c05b0625124e06b905889070d5488b430382920c0c27a83bb217112062288f74885f181c2e5864483ef199c33581f7039a41242dc4403848a3dda1ffc5db0b210ff61e7860287d300bc81c944887874f9c9b343bf811a0d9c1fb43a38cde199c16f401f8c0e15bc00f439f851647221c0c18b28010dfe13f864d05550d3e24d84e9237a336a1a3c6370c7e1064301433f87da474a189c1bb04350bbe1f4844285a3071c10042918aea166a12bc0d704ad0a0636182e084e70aec9c0939284df09fc49482ac84af09fc866424b851e08da119c64d088908c602b80cf0169086e39091aa8433105c1a74215823e0b82107c3e9124108268308558840702d449494cd22310796151865701a208fa0ced25d18e105be5f38bfd061e2ee20a7cbe7062e0c545aa414d829a2844510831f147905365078a1f061e28a207cc0f90405049e98d9244823b047412d82571d09047674082591d9d03e631c823e81bf049c06dc69d09510316296911881874d2c4c8406f808201ba03bc617108101d60df81e2806700cc35440738a8a025c05a4035841201dc0398075041201dc0398e0e806700cc08e81790069023e4c1935d136101de104821f0446083c70d4075842a382a027d52d0c3a194201ac68f0cd210448328547280e06348b140338d5a136401a8033023a476429f907f09ae4fb201cc68127f900d6327861b023a00d40c680f9006a063403b864f0c360474266821b0a9100d6327811d006a135c118933c8067195c0a8811d0d5a023c03b8033019e418c0c6804f006900ce35684d70c9e185c01c8033018601d41cd83a3018a06346fe81931ca64cfc32b808f03ca38942d2827304321ca2062d1d9267e193c30d86ad011e01dc0a880b5023a036a061c0c50c9e185c01c803301860e8c1cd8de6818703143278617007200cc061839d1bd9031632786ad011e01dc30d933f02a204740c8849901b602d203ac1510c9e185c01c80330d5a023c03b80c3073a047403a8e5720c2464ca3c4075859a0544327861b267e195c30b803900661ab40478077238e030c1ce8e0902e203141ff811d0d521a44347814d031a380403a80df1eae09bc1398e3b206638aa0a6c4d90a8d030e73b864f0d5a023c03b861b02a20474354868f0186027406dd3690436151a061c64f0c364cfc32b91c71e6e418c8308191031a3fac77b8f0f06720b3406f90e2811f193c30b80390066023c2a980ad1ffe0e5c73b40ad873a0e44731408f8cae193c30b803900661ab430d8151023a033c354868f01864824242906320c200d409a818d20fe023c05640c38cae033c99f864f002a00f48e3906320c206440c680ad815a030c1c88eef1fba3aa4797819d1e11030e7878feb1dee3cdc0ce8eb0815b0e541cd8fdb1dda3cb4783819d1d4d00e624a91a509421a9a019c64f0c2e186c99f8657023a00cc80580390f7e39b493180c309b2135c26881e50a8e3e1c0c88193031a3bd47f28f0d04e61f5203bc015004e435403b8372807300cc805864f0c36195c08e90551ef200e47fd86a90d5a1a3c01a84d90a8e063402740399eba0e9401d900f026a1364268813b1dea151c3548ec503261a441628fe5015a0b341ad8a968067193c30d933f0cae054408e801d238e00cc06780b520c206440c680db009e41fc0638038809f41547bc86a90d5a19a426b916306d900e60278039074e3f647528eeb033a3caa01ccf3100723f7a08bc3a72011036e01a86ac809f3c2c1d38f0480733bc40ce8eac806b1364268853e80670544327861b267e195c00e91c70c2e047432187bf0066399c70283a7018a396c01c80350a96133426993690a920794830816f032206347108e4f009e378c6fc827300ea036c0ce8dce81b72e64022808f1cca0f7c2174035818a151429f927b0322) (ReplayFast.packedGroup 6 0x21ec562482f9676428456d482989722b6a3c9cb0f0f0703ac59484ff2885125627f8afe886307f40e6432f81d613fc59440eb81d60cba091c44f213903ae0758b450d1e2c3c23f8adb01d62d14218812316861a2c3468b470c6e2cec8d2860d0b960df480a432f81d640ec5a240eb90522d1c33b86a10862141c0918b4301d62bfc19784b11102133c3f18b0f279e40f42258497158a2074417929b061a4aa40868792865f03ac57f8829168e048c5a186a10862141c42d885f065e2c3c562881d05e22a6c1c28b3b092a18343c1432f835a03ac57f84b710522d1c218850702462b149e7832e905f2b144148b470862141c4308fa481d706b4075479385ba07ec59d40eb820e03aa197c49706723ce2075c4d510522d1c218850702462d0c42d885f22f21e4c23e8477028e0504587834508ae01040c880eb005e1524197841f27022cec24a860d1066070a414c6a10862216c42f852f0a5a2b1440e82f1153606b44178327016a01b44148aff09aa041c0a348298862148c414482f958a0bc454d86a1103a10c42918b1d0a522c3c227867b0a5a141c0918613105e32ac16e810d106e3b0424a887315fe12dc444cee90d4921ce26a908e906f10c42968523163a14bc42d885f016a13f427d8aed15fe022c4c3482f83f207ec31d44478d6a111c324443190e6048c5a1882f168e20dc576889311122c3c267855908622b144488b3b08b619fc30692a90e2922465629057168a0bc454d93390242410c40e4889905e222456292a9168e1a04449887302462d0c38a860d167622445a284d920ad224e091919b279e2d12448d28311132b140918f59168a22243f586d9279e048c5a18873111f40dc504488d835a1572444c82f168e1a040918b4315b612f4956488182462d0c258887fa55a2b6a43dc861168d201626a880490c30c54558482f905e218426c8b4490c32184439c42110d706b42af4861905e12c40918b4310c22a6c34b86c50c0a133c587867b15b64ab43f586d910e5218641788610c0a21aa439c12316864f3c322486b8cfa048c5a184b115b64f3c83992ac90c3048c5a1882f09621b1412492350cce2c3c59d849525621fac3b984d515b62bfc813835506b61654599482f958a20bc2ac855d14a6216c42f839f10c24cac5a2486190be216c529855d0ab221841cfc413073d20be74d86c9105e2d12434d05b1689218641786c4900b1e4c228880508e9048e091884f906e2bb2425d337086e06a40d889290d8a1b2c32a8697235d048e0918841835a4cda256c4cf095920de27e85010a062c74594953b15fd20a627d8b1c824720a421b8aed0246140c57f482f8d2e38da091c829086e2bb40918525105d048e41b8829086e154421a843d10822d1442d885f226e048c4948ac505e22a6c19386128247048c2a4917908a624e4aa84837905210dc576851f105f13f458e48298c9e21045a2850710b6217c302841f106e12c44178b470cee48340e187fd0f1a43dc42585250a56064c58e8b0f089e122c1bc8829132a2b141788a9b0d364702425c6571096418a417c837096221045a2850710b6217c29185290a5e187c4948b1d161e2cec227882f0ba2195c1518994906f216c42f88368f071e0c0e1482f905e408c56d484b85462072420d08b0d5a134c57f85510a062bb4420864e908f159c8bf48418aa2216c42f88410cae148c29789291087032c1e248418c9e107c87b48378ab6158a419c4bd15b520be9128b470a52002c58748298bce2b6a411c373008a0fd240fc1d723311d1e2c687470fb5207694489b5132a0bec562481b953a206c5b582f7177d206e17482ed1905206640c8dbd0c22370240cc6090c1a36ea40ac7f52871204e6df8dc50c0e370a119c4130465203629a94fc901718a437a48098c0617f4142863e8e2b1e64322455ba03e195a08ec715023a3a0a253c4530f26131c28f91250686083c2ad84a6900b1564828855c849707ac12547db856a0b1a3eac2e105c60a1c16847d3850e08123e3c50722511cd630687348f2f071ca6944e3824242bc27194d72aa91e5615b87088eff141c94d477b8a6648aa3bcc5330edf11648ab476d9432464c536474383ae1e943a193970b191d9e2b28659240e17fa3b0c3fd0cda458a06ec4bb2699002606e80088ebf0d5488e4759862a434a39fd51f02d91cd63e986b88e5b1a4c29686330d891ca634291d10b5d1c56041811d1d9a097476c4407a1d60e1a0b8c171080d1c4e014802d19c245441b9471184ba09647a3470fa19648b2381c6930d911c063ed86c88df310341ea4527848a4f6a207c5270ac2103c25646f7897a0df49a390a08de317c48fb83048ddb43ac1c546e385ee2cba1c2c69903f6429ca5a81210ce219bc25484ab29d2106c0c98385016a53c413e806b09c608d236bc61922551ac6358931c8dab4c6c5e046a7a6da4ef467d465d96222c222f6c9f31b590d3e1a792510bda176c2e78dae8bdb49442f68db68c73305c5bc82e915bd17ee29294fc8bdb161c92894708bd30ffc2ed93828b7b00b41278255050a465a2dac3cf221516ce2c183fc8b4b50842c645a3832642a22abc6190d8d155622884551d31151615090208a3b187488044f786ce11ea104c55509ee0824124867b160e13dc10482490cf650f227bc67b0cf219f433b8675128235fc6af8ba71b16))) (q (q (ReplayFast.packedGroup 6 0x3412169c2d32756412c83384b106f219ec22784fd1a0e1444245878f0fda4ab43278d0285a713f4646422d90ba08b4265838720d2106c8a593ab2096135c26a84b105a632ec6578cb90c9e452c4308cb7196a182493b901d1962420435342d3845a01742658387014e216c834841b22960e2c9d5904b09ae135425882d3066a35f437a914b1af2193c6bd85e127950cd62659069070e106c8a5805d0962135426b904b2756029c42d822d07160b4c3279069070e106c8a593ab2096218419a8d8f1b2610ac304901c866b41a41c3841b22964eac825867106f221ec19a908108f60d541b88d8d1ab644746c043718bc210ac3744335a2961a9c80e93a30c12140467d42d38ce20de402e8d5f1b2e35fc33d82d31b2a1784215886885a712c4337866b0ce233546c8847b06aa44746c2924906d616dc32994d7216508b602e84cb070e029c42d90690836452c1c593ab2096135c26a866f0cd60de41cf82d30d9a0dc442f8861066a176c2f385e10b6e1324329876b109e361411689de909f1434972822d13a91dae6ba89db045b08b4924433590be21ec1b884b10ce20cd4264887f0ed633fc2128d7e8ed70dc4440876b0002213a3b5c35526f21daa440c50d084a33b243fc87b10d10cd619a886890f719ec33b8d5e90d312c49be86e890c319bc2fe485f93e6365a19ac42b084e33d2169c05d09960e1c053885b275641a433785fd00ba132c834838b070e106c8a584d709aa12c4338885d066a0b4c23d476b9aea0d6467a42d386aa0dac1694335816202cc05394d706690b4e337866b0ed60b4c9d6485d89960e1c20d838b275648d242dc10126ed0e7e8a584d709961354258866b0ce2420437a839f08f613dc1aa94d70d8a1dae1b8876b109e216c6af8b951aba355434185db222d216e2868d85223a365a427cd750bda354c88e8d78906f046c70a439f88e60fc206ac0d5073d20ce3409348815b0e6c05646fd80521bf2376c66d0dd9169e2d390a88467035c119437f81ae0dfa417c07b17c507060e088fc9053132c7f447ef84fa526a3f3c699110d1e4e357956c8a9b1a842a641898d2a41120adc18902b51e0e02b8f268efb4834a644731857a53aa37ec01728b11bb622f93f08b4f427ca19454d8cee1cc2260c54b2855128e15d9392892b176c4f243fb86820d2c23d4371994a32ec2868cae865f4b3497f42ef8efa1bf42d341f789d6128a0ccc0472129061e022834307da0dc20b4c40d05dd0576334927c81d7199c33786ec807b03ac01e8495168606640c38b4481d706645a2803d092a2d0c56d85db00022cca01ec199168a03ac5948783161e12ec01e8b470a1a05a201ec0eb165206645a28783161e12ec33d86a509f22c743f287a5092a2d0c28084ff15da2bfc229803d02c611ec1aa83651666162c2b383fb03322d140758b290f062c3c25d8ac50cf61a943f78763092a2d0c186884f02ba216c42f82f1067a2a6c147869706520c9c10181978876195a0b4c199168a2b14430849682bb065c0ae8b33098203ac5948199168a216c42f9091020e2c3c33d8adb0bb61a943f287eb0f4a1dcc2808aed141213e42a68b1d08a600f423d84f702ae0d541f483b9241e0ffc8138379132a073c59d81f72899057624a8b43033200040758b29065e2bfc0838adb0f062c3c24a8b43098206645a2885b10be3ad459d815d0fd61f8c3b9878902d21e4c23d835506ca40c4576479381d62ca42248453213a142458e44c181d62ca40cc8b4509761304a218b0e82bb05740cc8b450b9e2b6a331c11b027d057624a8b4303322d1442d885f244a48cc0ae8b46892b190c0cc8b45279e1e4c0758b2903322d1425d867b03322d1435287eb0db22b1424a888e833303ac0cc8b28857305941fa4239840247542bc8596835714dc88c4197865e2bfa0c3cadb02d3216c42f85cf02bb3ad459d403d88a613d40758b290a022bb401e93d907da041c0b6403d81d62ca427c8b1d09fe2bfc229850115da216c42f815d1686058489484f5030e105c01e9279161e05a4504867b057211ec1aa8365041e2b6c59981ab0bd224a40e98655265e265201ec507168e19dc01e415d81d62ca427f8aff09f22c740ae850702c244a20aec4950c8603ac59484ff15fe140457684f9163a114c085885b10be065c5a38677277600f459d914b225252349e7903f0796057455894f122f22a6c258831f092d065e24a81970f2603ac594867b057208e443f449581d64a7c59443fba1522cea184c6c305bd0ae60758b29096212ec434403d81d62ca43c9882901d62b14594803d15360bc45a28199a432125201ec0eb0f2611fc29f8b47158a20cc35b88030ec61ff43c687e70ff61d4c558909b106e00f419e819905ba04340c8848d0a8e198c20b95370337052427a419994120a544ca919303f620ba01ec79301d62ca45a3847f0a7e20cc35b87fd0f1a2b1484d883715621fec3a9885b10be065c0cc82b105760af4a9b814909ea105c2a38191007a041c24a403d827e05b4063803d28ad06660758793168e11fc41986b70ffa1e3484d88370fce21ec0758b29158a06640cd879308fe2d1c41986b715620b243fe878d0ff61d4c42e8149031a0c2418385470cc60ae41fd848d1eae090c504487b81d614fc27a84170a8e064417086910d3620be4178b44906f1124926849c9067) (ReplayFast.packedGroup 6 0x108481b8a1290a322b44a4850310a230124a4c503192524f634b86c9064e242e194908710d5233e4678bd5114a242c486c68b09b20cca467cbdd119e2f0a485c4ff17ad23a621b88df8c32193a46dc64d181d233e17b8aa4914b22944678c97180e2b3c27c8c9905d23d645b848cf914a13ec6058ad3282213fc7ac8cae823341a408c48c590ea4802460cbd90baa2f6a45dc2b7060a1bc43aa86050f6609244b848a5914a22b68378ca0915344e4a3948a589f632e4605889d85ee2b4a445cc150baa305a43ec2f715b121d64a487ac90df0a0c01088391299084e88582131099218e006864f10af000c34b8613220e1b12428c2f7159921160018693246a1cb4364860505164afc8a3483d85e22dc241cc6692a2a24dc888483589fa325a418c36b121611ea411d52d101f032c1554807a2ce13ba3cacca128b6332a377c00308be1bbc01745f78a4619b433384ef0bee0b32326c2f715ad12be17b8ad4895719cc233c00321c10cce001852323fe156416642f3836212fa166c5230d890ab61ae8c068427160443b41a38c5248d20d0c5230ab90546411907e81cf19842f840aba55a17848da917a815315bc109409b8ace4ac43f287a50f2a119c66c4091a43607c202ec1a30122068202dc3971e61016630393fa80af46140b6400382a2017402d805911b6057404d8057000620c4255405780ae01640d681448137054446d948f01360544054805d0156218c17d80e7000620a443e93531089039e0a8886300b6016434b82e3056212c41568807106a016402d82dd061a2144164805d00ae549411d823d10ae499c8e185cf21423ebc77a8f870fca1f2c76b40ab8136054417b80ab09aa2434073805b00b2057402b860f035a058c09f40e789f624f2055c15101360bdc02e8003105221f41e140a991d20bdc41e409b8156026c02d80570152039c155823c855b016402d815d00ba45bc294948e81cf02a4055809b00b6015c40782ad01cd0b2e16682cb1da90b3e1678f7c81530ccc350887505e62304467889d066602ac054805b00b20b8c16e815d10a20ac419884af0d8a1934462894d1099193602e856f0c9a21f441488ad09f62292326c5071152000c25e86650a46113c45644af80b6016446782e3111602ac16e80a9066220e418682b102ba0ccc17988c10cf222742e7805d0c0a186436188c5095e15bc454800306fa16ac3ae87b1089e1d4c4568fed0292183a179c8cf015602a402e805b00b20bcc43782dd10a20cc430f85be85e7233c44e833300ba016c02b867d05e6203c2dd823b047a16e46c3857b039e193445d88c50f7e176c258934c919f233c34b948e919f0ccc3508875a5be20e2199c0ab0152017402d8059119e227443a84cd115226c4345868d0d220ccc460886f06fa237c77082cb1da126c6467903b10eb233c43a86a8934f181c3224995a25a19b48ab49798ace17042c549718d1232b24b5c96b12e236c42ef8cd092e3174c2e38cca92d7271c4f485c513d902b60568e771f76402a35dc5fd0c060a144b345e986b217a2056c6bb015a39b24b2c36524b511c607284710331258e2bc81bb0b2d257e1948f4292bb261417d8ab492b7266c4f9890305ee4eda4abcc010bae2f724aaccc71b6a4b8c6e0495380fa3ed2481d3d512062c5a4a4c73d2a9517662ec946f24e233242f389e68bb3176466d8a1513e1176693792710bb2271a4a2d24906e5250e27f84f91a5125066d484f91b250e5664d84fb1965045e1ca8116845f400c8078391203507860f08ab5134a0be460b41e183c20bdca7b41e195be0bec4c2403f807e06ec11781e09273505c1fa493789ce105ca8a49358d3a12ac923867100c10a7614a829d150524ce81c847a80c3481403041ff851207fa23cc85b08f124c62278c3081bb19ec06e492f8ce6117e230845f005d24b6363854892574c44615492193e225f414c89b892373cec79985a91e2524662ba889710111566364855d01aa156248acb2d0fb62fda06cc06d03620362488c9111829244e04e809f0a464484365491199b6242617b8adc920f36846d1490588323fc2078c46101e1019e03f806692072cbc2888b08913716042c1885a8a6b226c82f417582ea05fc76542cf859e3b9a0acc1590a6a464247fc0ff02d923f622c84a891ef075c37347058d8e1c14364481981ae1112409c819102519ae335866f0b6d23d621084be91e71a5c29186c891e31a0435b48ef879e1bd2472c4070b7d238e25c844f0a121992470c1f50475237615e90b691b3160c0e648d78c321b1246ac4f915790e2634a8341045a0e22468c5a715b1037e29580de91970cc413e92f4918f0a2c19848b7a8d22c12457c5dd0bce303a453c9b10bb62692451cc0b0bb6314a44dd507248d225e31686f4912b02941984893862a2a1a448d0e52a6d223e1878910910f4baca294881a5b62d2243fd30515d121ee4f48c7105ea2cda434c9a710c30bdc985485d9b3e36949ac8dac909f147c99a476b91424c5a374c2f718c91a9e3a487da8ca7303c56b82f7199514ee0a4915c899318648604335862a3fb2116c53b23610716337866b09960e2c11681c527590b4e2278511091508b611684d50996135c02e8387014e216c42e8387014e19c402e82d309ee535c19a439f89f235821b8d45f0d122f0219ac4f90d610b4e27c82d309fa)) (q (ReplayFast.packedGroup 6 0x17d628f88fc894f45dc25344158c562fc420a86f48137473c12a400b80161aac04d43e3831644a2144c5690eaa1d5c3d0873b0f72163c00783e30be9066e1dd819a8017194c665800b0136270c6608289148e2f7456f82b5182e18e417a89c7107e33442b384f90a0232e464984530b6a4dfc66b87390eaa0914aa583370ff120fe083861f246e261c0fd908f08f6018c2dc46538016026c3298c0f008a30345628453113e041c848847b18121f141aa867b0a0230142da8c1310de445a329c6530136002c4e182f7107e041c8488ad1153a19ec43987d308a616d423d803d06aa214488b4aa18ba23312437c5c30b4e3042109c5570d8a21bc109480b84820ff208cc6290af6202c349811892ab1e8c3db9426913b227465c45598ab21b12367c6290d9d23061229134906f249c2af46cfa32e0e1c7f746398d9e18e2089c113106e1b22445d5212156221e29786c890eb1b2482e86c6906f452ca90455589fa32ca005c09b2432002a0c3c3271d81002e005889f062223aa005c18700162304329888b110e026c2ec834f05ee20dc33685550c7120de66d809b020e0d3c847847b00c60d547f78289148e255414c88752371002e4e1809b0ca6002c04d845313862b5a005d091020e423c23d84b106aa002c5ee8c1719b633042808c930512291c2c8829909f21eb43d288c519721cf43e78cd704ca40dc1e780832531002e23d83551542042ca2486cf0d2e279433985650b161ea43f58ab100151b3e3678b5905da2ad22eac10b07d10dde9748754830f270c04d81870d2e041c329891106ee17542ec834f28a2261c0fd847b0a02324c0859449106e279417143778ca6026c0c3869713860ddc2298ad790e62b5c66084f919712b5e17b8ac5981a13e46054377820e11ec1aa908f09624244550810b2892279433985650b161ea43f5800b1562336c66084f91972452ca469157077629ac66b83770c0e3342558c2f70d4a19ec604400b95be002c5684aa18fa62a84649850119812a8617b8c050a02303254ed3df15a921ce54e8ad48fa72b542808acc830f270c04d818708a61f4c35841c7a09207a4366418793861ac40e3809b020e11ec3498aa50136061c8a587d389f20cba0e3c09b020e11ec1aa908f0962270c1a78653038e19d4358881b0c72445c35287e50a0213e43d2876b065e25e48ab8ccc851321cc56f41c78136041c23d81c715420bac11d823700da2ac20e3c1c7040a1f4c14486cc95630aac13e827f0d992a9638083810d912a8683588c8918323045ee49c3808a026a4c3c66d0aa92396336867111c921ce0eb8a46808b261c439810709aa06b423e85630aba01141f7811300ad17762ee85c313852a7627c8ad288e30284a9182028007000c2384933800624ca033c00300cd254e0018952926b000c49a492f800624ba22fc00308bd1566001855880c3000c0304479800611e244dc0031135066600181988e0b000c382485b8006216a41bc003106d138e00184e281ab000c06a455b8006156a54dc003265d1c4e0018712952f000c8a34a6b800640fa1c2c0030709234e00188d28933000c24c451d80061472527c0032185086e001821a8397000c0e542578006095a137c00304dd0fa600183e88407000c1014a49800653c2514c003229901ce001807292db000c4b64a218006411a50cc0031ca924a60018928942b000c9604a1380063d42507c00324612826001914293cf000c84349e58006535a4efc00322a1276e001908293ab000c8d6448980061222064c003019126d6001913c9363000c89b490980064182468c003220d22b60019062816b000c05a402f800600ba452c003207121462e188d08d9f0bdc36747b18f761ec2425c90918290fce291860f290e13ca04dd23d115a2294428809b10960fcc25745b58c320f3c2da912d0042199c4b8c2830aad212e001852323fe212a49ec6970665242e30c87330d8a19a4333869709e2468c42648f5a2920b32473c0030d2e1b241949142919f186429182cd0bee1ccc3348697109a468c307409ba47a026a45dc5670d0a5172187c46b0e85026e46788a50ca6214404d8ca1061e12be27f8cc0861f000c2918ca111d624f460b8b79056e0c3c52388bb19ae15a412284af0de2112c3028249195922ee29183cf0bee455c27983fd0cd2468c36444af8ad2091445d409b8136327c45284af0a4620f2257c09b193e229442884af107b13fc65f44af8006305447382f116ee1a5c16686c90516242a04dc09b20de0fce27f8185895e30320afc3cf1015026e45286530baa233c04d8c07030a057c25883330d2e20f20c2c5230cea19e433d82cd0d92326c64a8605061a18a422c921f1939057e35287eb0db20bc45b88697059a18149fd8a408137229404d84b1096e0ccc34b869529060bc45b9409b914a233c42886530136000c8ff85230cea19e433e867b059a1b24145815f0652421c0c2872d228d06160018ca9123e451a0afc5230e022dcc22c85fa8137148c2ea86a50fd61b640af897101360fcc34992350e061c04302818511ea19121f9c2f11821057e00191ff0a461a5c16686c905160ca484384bf02be1cb48a2415f800647fc34b82cd0a461b241458329210e12fc2ea86a50fca1e940af8355222e3364666862f228d057e83f863b078e506c0af83f292e3148c2ea8b5910d6) (q (ReplayFast.packedGroup 6 0xafc2f085c90092326a249c57303f6124c6c347ef857e01242e485e10bc60de400e850309f6323c65987ef26f60da41b087d993ca1f6401747ef86f200742ce859503be19bc27d8a2919661f6608d80ff01e101262f183790d3607ec6c385730092124e5918e98857f0afc2498379221a178c2ba80490d3607ec6c383411d310afe15f84928d4732ac27744939456174220ec91726b10e8622f84ee857f178c5158379003a1a6c0fd93b91b0e0e8415f841d016a09fc34d81fb1b0e15cc00e83c1046e01865918b3a80930de42f1806100910d1659e85cf15b9018634e801d0aea3de48868b3326f62cec0e583450d7501262f18379009207740ef8121168a007424984cf0a6a24d42ca834100c1124e51583790bc62d1424985c90bc232f427f8c9a892727142e78cbf09fe327a1cac341126905662e885c90bc22032024c5e306f24dec2cb8577003a2d1409095750a6a133c024802f0b3a1a74337911f02b2124c2e485e10729124e51583790bc62d1424985cf283e32fa249c9431b3905663518a2b06f204842f18b450b2e14d4267866f286e07e42b2801d123e056491580b50a0e01b411f849301960fd42e883bb0b9217843ec8cd3244e3332024c59d00d6012411f87ef027d174635089110b9e17425a2c57303f61f9ca60801d1687492459dd37b03be00ba48bd3270a0e245a4f5c4fb0a0633ea2f1c9eb0bce178c5158add05f227ae51593d305ee26942f089b6938b350427f8d9c8ba34abc59e45cd93d61a842e689c50ba2333a4f5c5e70bc2173c4f548d18a6223420fed0af275a07f44688594939f4de41bc49bd937a4fb24d2c9a50bc630524dec5e70bc226f44e748d18ae60dac4684b0f803a0de492485730b2a012c1b08b0f08ba2922587c01d06f215cc2ca924900960d844f281210d3600bc4b182e2939b229442d8d20802f005c00e937b114a14c44e649d78a4a157a00bc01706d6066458749cd803a15cc52441998a6200742ca866d0cce066220dc9cd13ae106c25b954493af179c2e784bd13ad2cd62e78992966715d4a604b318c361c5a100c20129a64e72586c57904020e8a0a1c01d161a046c51440e582360b8c01f80e5028504ae34e812a96530bdc56784ff15a92c8e1a08594963b11bc3394b11aa92269223cc531003a1654336857908f12c363378b0c961f00742ce859706d628a2574c01d16150b9e2ce85950cde199c2bc8ae905cd2c363338aec961700bc5148aff86c216524efc01d0b3a0d844ef4a2b8d4200041bc49f993f228aa576c2e305c2258ca864ae9a9a647543284adb803a2b5e298836512ca1654550c57910b5120626584808a6b15dc29a4433887610cc05a48878d2e0ca44434a219442272654d843d0cad270e17b8afc93830ca429c86c890c70bdc800464d803a186443141978a8a00744af81891536065c05a45c38822193a1bcc9c106f2173c2e1864c93830de42e785c3181d0de62e18379107d26fe17b8b0c90fb0bdc5a045c38bb6170c1bc880d90fa30422eec4591019125624a85dd092a2a844e04021804218024dec4ff0a0627224bdc97b1319264604e940892bb185c327490988a619ca468c8a5149122be09982e2914f047c16e48a3864e02d244ec8d10c9d210e23b847506be216a311c455114a216c1b3847c8b73151c0c684f4883726fc25b89bc86f30de420d82fb05ee25742ed89908b6f2854082813e8917210c8be444f9f0211da20dc8af114d0de6227841b06f106660cc847a883707ec34d801d0242011ea1b88d3296a19ac035861f0c4608eca4d8047027d0de620d848b20f60de425884b715b62c421bcc44f0afa122c2db8909083641ec58781fb06f216e455e45b78b6e10d432745b9889e15f420d8b0f20f61a840fd83790916242444e85db1631106e24582f7083612c456d94828837113c17b8b0b0afa270c24581fb06f2228c37689090b7216dc834841b09dd2426311862115da07ec00e86ed15d2149456b890895d34b742784adb83f61a6c1e0801d15b516de0fd869b1d8d15f60fd869b0c3e48dc2db85b90afa40b2245caff091607ec588898715d22b542ed8b2495d31a6c1e0801d15d2176c58b87d295d314045748b1789461752588cacf0bb62bea587cae10bb62ce2585cc450bb6302257fc48b0d3607ec00e83c105ee2bfc2ed8c07130e128c60685d50a02301257fc1fb0d360f04245801d18be30d44c384a30a02308c2eac1070ba9270e60c85db18e523f622989c28917113c00e85a703f623f42ed8aff05ee3034604848b18312bfe56a8ae109162b42576c1fb0d36007416f91c105ba19ac20e811f0c4602d456bca9b00da017a47ec1fb11fa0bdc59c8b2509162c2a47ecc5f188a122c6394511832602d2227cad725d623f21bcc44f0d362b14288866f06f12b6e4c38d2108ea04245358e9906825492272c4e51ae12b5ea3e88fc8dd31ba459544bba476312a245c44b0a1a12ec34d83790cde0e8c171830d021a3e2a1bcc6770d3654942db83790c0a122c86d920c95a71d645f545598a521562562c511089e0b7c171830d021a3e92558c10d091d0f0615e83c091fb23f454ecc6f166903c60ab80f0938f18d431980b493874dbc3ee48fd8bc2236a437d1bf161521469648b3880c32794030483f98d60bdc598473b959e13ec5694653879e3aca263c4c72235) (ReplayFast.packedGroup 6 0x1bf601586fc8aef15dc57f471388aa512237bc69d11a5173e2e786f680330064389408989460222445d0d512d902a634280a890af109c81b404d811a01323afc4bd0ebd20165d784ff171d1fbe2b486f08fcf369c27f8d4a8faf2e2427f8ba88fab0c549254783a6d613fc5ce47318c124fea326c931185d179e30488328bc32c9c27f8afc8bbb2bac2818afc8ba314a42b045cd8a461cb491a8635152d164e0ab95428a7b1a4c199423da22644ec124416f8a7a1f5a0a7c14f02dd03e607c823c8aab14e48a5455398be13fc61a44ad8bba14cc38041598cf20562251c4a305da4b1a251cb6705ee2a6224cd3f715f2140c57344799706140c5c9447196ba140c5ad441b88362dfc2818b8688c72eb427f8b8c8837140427f8b7a871331a427f8c3e84030804969437985ee2d7a0acc67b0cfa2e5a0a1c1590b9e050c00b8379258e2a621bcc5cf0286005c17682f716cd08162a28204868b15cc7b243418a56201202ac0550aa6396c1d38e668613216c8fc42e7928e1fea140c6770d6909be44581550a461c0210dc507084252ba0a1c1590286005c35085e11035086627d8b1e82871a8400e81430b4e0002100c4ff0d6107f65af82f7152106fe5c284fd16f5056600b8158836f00742d3419985da4ca20acc6a10c71050e02b801716c9015e00b86a10bb618e2024cabf0a022ada01fc0af2785005e1bc8049007e005c00e81430a62077c0ee88a50d2e279402b414380920de401f9249002e056434b801d2afa0864298937b13ca229402bc6730b264f62024c379007e015c2e685730286012400b8697003a07f202bc01d002e00fc02b85f30d2e221c26a849880af0de400b8697007e050c3bb81bf040206dc3128adb0a6217cc00e85a70092086c19495210502066423c836b0b26000c0b6805721ba195a0ccc379037e1ddc01f80170d2e066411cc5931639086e34b8aed0d92047c2a042019212164c0cc4143807e0de42ce836b2492050c2cb412583ca24a40db40e58982296c27d8a6e807f049400b803f01ca08040ac40e5910e1a5c00e80d58be603144e480b4807f0de400b812504021a8402484db02b21a5c00e81b70432077c0728a2902360f04aba91d5007e195c06a814481cb08640ef81b70c4a4dec34b801d0b2a0b9c0728ae9043608e41378329292a1b22072c2bd01c90b9e10c81df036e18949bd8697003a24bc15e8ae904722704137c625003a24a454d8f608473475401f82d70cae0b940a24219836e18942f98697003a165c0f2866f016a0856194821480c31cc40304201802e04941bc869703f601240cb89ce8323004c876862f07a90496092819127a5065e2b98d8706824eb20c8c2f70aaa17844d24125847204940258017003a169c1a281912159049600b81b7024a1b0c0cb41b7803a193c42b8650824b005c11c801d06f2169c1a2819122ce065c19485950cde1a5c83582010d8a24a40928a53087a22bc2af4125802e08e400e83790b4e012420d83450322459c35084db0eee012400e801706f2169c2ca80eb0aee1a5c3c181b70249065e00e801706f2169c18485948323012400e801706f2169c2f986970d4206442c9804b28ea0d844f2867304320ca421986570c9e415413786c301a64cdc26d8196843317cc32686970c261b2410c82e708c600a4100949e85cf007429c84331252195c06583f4832317cc0c883290fcd06462f9801d0b4e1a5c36482e703221f9a1a2c5d10bce2cd211cc379002e00742d385970af2080433785f30d2e08e444380c5016a10f432783450d86239a1a2d2bb002d08e61bc8017009216742cb85770be61a5c35084db04723efc1b78041068a0ca41408146868b007400b83790b4e165c184c5f316190a0600e847121120b9432b423986f2165c4ef811b003a005c2d38308832f1efc092c2f7162101261bc80490a86114400e857309450126092834505020122092c34506f208e4140801712be065c256812522ce0e248b78533154d0c26337866d0611178e46885968ba34d044c242818bc6150c14045c992be06242f981e501690a062f180170b920a04294838908b912b600e81891441117609084ac8257117409542818ba2178c14045d1802e08e41bc819722ce178c2e4838922de14cc66f45c986f208e42f18017024a0a0617b85d10b92178460841258d2e00744af81890b2a4c4c54d866f0aee28a43289501024a0a048b643098d2e1f5211cc2390bc6150a11cc5e312220de411c8ce128161fbc2cb42398bc6005c2e68911071206244af801d0be602d432683790d2e0da41b0843313ca195c327823901960c242c98a0f12710c2600e85f312be10cc327869713be0c248b6491186f2178c2ca88d18af21fbe337950e8fcf0074219865721ba0fe22f9c3270c4e184a2f1c379003a15cc1a284510947128c4688594868b0de42b994c1003a0d140fd87e7167616644a28041047515564d285e7136d0d161a280170d2e00742678558868b007400b85a7161e26f2024c5f30689005e3f780170bc2172402485e306f224441b283631d6e323c2f085c90a0232f4a9d855492230de42f18049002e17242f08adb003a4de464785010b3a32f40ef81dd09aa229423a47ef8092178c1bc8b450a85196e22b8b3a802f28ac2e880490bc6005c1bc45f38b924f4215fc2452026196c2f940498fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40d2109c6190d2a13241094a218c32084a50dcbcb09fe2f1a1d4c24102921d821a6d1872296541c1a691a480b7380c92783a900b5285e40191cc9423247c1e7880893e7055c23349a78a0e18144ca487181ae21c24c2ccf30a063492433c56910cd251e23b91650cd2513a488c51d1381241ea958650874b160c1d24871aa5a0aaa410cbf9048a29ea38ac09f10410e9623383a500fe21c237dcf7b08be13c231fcd9709f635422fccd4d09f6364a2d5c5670b5646542c644b3845e13fc4838da109661f9a2facd490bea2fb2117c22f252e351a2dec6fb1f6d160633887148a9f16042de854e8bdb027c050863e874b18dc23385f9014a17b21ccc27f05550e4e0368146845f353c6a28d4a828b01b40d88144822f045c7fa83931ffe0e647fd4117845e045c7fe839b1fed0e4e1d28393201520b61e9835286af20b41ab8d3c90db180c14285fc86af0d5c1ad8d08905b0d641ad8ce882ef05dc4164429a05210a242fcdbf1b3e14346b348199df215ec66a861720e91fce057809d05551efe6d2850d1ad912ce3068d9a845708ac4878951096624921a3c24f068d17bea39939b0bdd17b62c0887120da18fa2a7c3cd0c050ede94984f0876327cc2f6885f0a1235ca1d6c4ff1a990eae215854e85530aa440c43a785164452154c0b301420aa21cec7bf0fe60eb41d383b707560ec472e4397873a24441cb83a91fbd0e767ed8e4d073a3f621d9c3a9073a3f221d6c3a707660eb41d28e768767398c1d98ffe8e6b172c39a43af811611121d3c86d075e0e9c1d48e7a875f39d41d7901a8853336c6498429198124b630b8ba29223393c1c88e5291db41a48e291589153433c5424347868e17fa142c285049d21c62ff86010102119a436d0031ffa0ed472f484f8ade181c3ae4835816624b23afc2171f2502b672083911c85015602a80ac8e63109c2158cee8e2b19bc1a946dfa34a471499545f5848a299a212c4251a2d164e1ad844b20ed156634e84cf024217d2289c9eb19cd044e22b8112894b20d464444a38d2e0b3223cc7a50f7622a491642f3910e1cb40c389e705e602d21e2c437078a4cd2238c453130a0d0c27a43efa3520c965358a48840319e433d8c4683fb05f493c83cb02ae00ba0dfc67b122106860058ae0829f053c4764199866e191a0a7c20103fa133c0d691dd0ab2053c0cc83250ebe050c35082eb25a6206c31c881509f618242618677259a42c435291b7224a47ac2c983cb0fca0cdc1dd8b430f764f1a0a7c199064a08040fe84cf0ebe050c23881bf035a147c89283ef034252bc1dd840d065a4f8423c84210886035c74f84a30c121b7c38a856f029d128e5c784c316ed0fbe28f912508b21292192c20103fa156435084cf035a477400041fd8ebe1564100819902861a840d681fd25a619ec25b844b0a0613ec31c86a511424b343f287eb0fc6213c3a987850f761ed436c903d103602a425185730b2a0d5423680f307de251c40a873110da21c45448b6b14222dbc5b093bf231e18248db85070a2a144c149829b057e0c9249ad52f07e613bc334826e909f480c4d3475f808a080233ec6d9206d15665b2820102861a842b4867d099e4244969850309f62284966851f224a213c8f594af0776206c2ac8421102a182436f41bf96fa06fa33ec20103321a840fe867b14421a8426a9091020e07f423e875f0c710806350867d126a08041b280fb02120bac507c1df03ba22949ec49a5942e13fc50d410981f6381c8b08101021228a249ac1990d4208043588b6509f24b3484881070c7207f43af91748cfb1a8435885011141131e19b954a894f33e449a4199833223b210dc4a7098d066650781990cfa050c3509091134a133c0d691dd10364b4c40a821b257a18e24d2c19921222692510d2d31f0a18e2256c6950959283e5078199212226944e6c4cf1399287e2678558941f283c0cc82f1212206b4267855d0a3e307a10dc7e3207a1fac36c860927ea086c32244a5a6061292156c3590559283e1788a0e93bf277c60d85011865283e0cc90912586277e27f8503184106661788198817347ec05c49cf939e130c25e8af4939f2b4425b8ace939b06b48af43ef8b9a1a4c29183ef154927264fe84ff1405271655484ff1555270654d8654937b0d548ba49b78c1245ea311c3651eea4fac31149118ade173a32dc53113991936a33864c8907148c91a43758ad241da0ccc2ed0cb606b433e81430d420bac55d883b156a12f41ba84830332011496989a710364ab43f587b5122215cc92485950aee4dec0ef8b3b01fe13ec966815708be523492184f4934f000499b84370a4614bc245c48b1159120e25e86a11f0a4b4c08384d5090611f21bac6a1114201141ba465b8cb626964d286a10d61269635084ff25a5196e81786a10d620bb40a1867d020e1a8435287e5134a5034175883b00920d94703865b27b126963d2810702862a4c8ba8355245a06624c2c45329fe44a24b6c3611f992116291884492d745d44c6408fa6ba023c0e989f6928f287c0a6924a928b28bc61d8c370a4e2f1a49cc42b134d24d667284fd1a5524c60058ca2922f0164525491195762b0c0548ac691a70df47d745cda3fe173229ac5730a69156634a8558892b12544b543718cf60dc2169c68105a50066012801891a309f4829422d8d2a08b2032c0650b4d) (ReplayFast.packedGroup 6 0x1f9c27f920114d2075c582492b914a12aa48cc3cf02aa13ca48bc971109923961878f90914742c44d3849690c33a442d48eae90af27f427d8a0088f3181423c4151879e054240fcad5100f0d6c57c47e18fe22322139c66d04e51f4e0fa94368ba3133c2e8452d910e1a5c31886c50c2614b4451470798222ad440f89f88c531a5c31481fb14551bbe2bd8a488b9f090479445b79596169c56143798b6e0bb41bc45b795760bc45484391a7620e443834535815e0a0c54c45138c0a28aa23fc5671b65110e306835c82570344221402b805604aa0e4c57f03910dc623f837089d3256c4c744a7802a16da144c1d7051112967bd86ee87c302cc48c43a190d224aa1aec67b0b9d080e575835d15f90646280898e8083492402040ab815200f2020c041020e02ac8ba8045045902ae02090910156011440840ab86aa080c020909116e2050c0c8804501561a5c24f822da70e0bdc55340ab84021a943f586d90f6a1f943dd80ab074106461aa822d04060104848820116e2050c02286a50fd61f8c3b986d9207a064405583e105ee239457943e1984230746128c2927fe24ba055c2010d4a1fac3b9850107260bdc6348c6518c202ac60643938a021f4c5938b2b1f8e2c220c8c107281a0dac86a89e50aea1a5c5378673072607d40c8422d80821a840228981131d080e020810716e21a8402280011f8a1a5c577836b093e08b405c85970cde19b41018b22845b1a844c7850110c24e12020c22d00822dc44e785350d9908b65b987e100820a445b88143035a14d41008807149a08b452186a50fca1fac253851309d2307c3dd87b50db2129405483e1122d201e02082910286080435287eb0db21ed43f287bb0742140c4a282f716ee00f21d0c2011542288c516839585ee2392020cf7916e2050c3f0804116e508be9538afc808308bc4e781ad008108be1aa822f045b06b41168a4d04021a943f287eb09d2307c3dd877313660bdc4f58ae2845f06b402082010d4a1f943f587e30f761b6481e822f0a26307c4f58a24845f06b4020822f0a0e21ac107880686df284c1d0422f8d4a1fac36c836f0a0608bc0e1885686df1a943f1903d0fd61b643da8aa1125a288c81293cb184d010667084cf0242209c0a0804106de009c1ca47e196e62dc435080010d2e221c0628a090fc226242818861183d2dce4ef82f709312cc619381f92969127e1b1836b23f6279437e8a291211080e2f98697023642dc1e0821503ca058483e8202880b005450a8404872711bc34b82df042a127c890862f0c6228541c94aef8aea1a5c2f98b7b0c3217f43628937926e259a516cc27178a28b42938c2495a31b14898855e949b128c47984bf064e44c2504d1ff0a4628224f5c4fb0a0629344f584e919f2149c5ef4aa199e234646888c91268a342a055c60d015526ce28184fd19ce12947e38d1c907726cc17c8ac2902340bc17b8b7280a7204417d8052902320ec17c881093f719cc5508476937f216c8ba42538996094a497cb7d190923964fd8aef14962baa43ec5750c062cc40094839a5f62b1a22ecc49007908f65688248845b08f4294822d08b91f867df8b7f002a2a6a100c67b0cf226fc100470b90fa31ea366c6a10e1514d629a859a896f1a84aa941918aea4354127892f0321127e3f089370bf9114617c89f6886317f449b86cc84e720e42fe4255931212dc4c5425388a23e24414950706c611d20e4c2bb0861021634d81e9010a09541299049013607240598273202e127c4724b7f847e3efc020859c8a6b04842678534822719a40894b7d98f630b460c8fc7189d086610c8b0096ef2b3c5bb8b0096f718640094b77936e2c125bac50721392dcea2584c527bd273ea4182f7139d2dc67bc814e96df06a40d8851c94af3504691837d193d215e61f8d4f14d233ac42b8ca29447295c6168d0f00b23452496cbc514462f849fd4921823e453a444d06912590e7621f839c853b0a7449043f3a66e0fca41ac67b1111071e824825303d2071c057883496d743543184b678aa2279c19386c896c32d6c2a082a5014e080a5adc09d27910a7614e8c83053a2d6a5afd08902d925564aa92008c6318c431780b4855f0adc808404380860aba5adc29714751a263448b9b0d0a2eda344c6870d12359a5acc5011a2d2d5630c910b0bfa199c4b843b381ae1102056ce47076602b25a8c9e707e92d1ea988cdc938318648f784331381085634b8214968b0da42cd4971961a25c43864b3585161fa2599cd251a860df46504b239452165a3cac7591ad90d5e1ab8794906f526caae8837066101c603888fa833b06746dc470d8c321c342ab40d98d2e221c0628a9b016a10f406c4821904236d2416c82d005d2c7630185fd0c6241e20c8c191068643b2588ca550a06299a0b7c16f15352c3e2e28d9e8b1f163c8dc85671b752c3682481e90d8d2bfea9090ab031a1b2a576cc2b0a0630f2574c53929f91c3638686c495cf1c849324add8d3607ec03b4a93802a2a4a568c88712512ade29484cf08b52a6628e85fe905b117c4164a97a3861942549c02706e60a323f4d2dd2aba13c23e4c6e70fd21f22537c697064e436252dc35519b113a667184fb09d107f68f881fc8b5b159c2d64a53883e2022525c60d27f528ae2bd90b4928b251461c4a25845e4fec5128a61292229a2447c88f0752)) (q (ReplayFast.packedGroup 6 0x80e0228811131619ec35287e50f4a1a844c7810705ee0bec1b782030b2213e41aa896a840719ec02286a1131e041c101835522ea13e44bd42038d4a1f943d286a1222e162c40e856509f2185c896897a836b016c0228811020e005c164820705b6080435287e50f4a0dbc0da91990b2231841aa917509f231520dac81104021a943f587b50fca1e94350870704062b0c55d82fd0ace0df41ae874b0b5e09d439181b48407075c51c856719b226f4101436f808a204410086a50fca1e9408382f706de46642c88b2706aa45d49c5436f85ee011440882010d4a1f8c3c4836f05ee0114408810706aa16249ec9175089219a4439839709f22c241c98b26872f2c1c58d8393a13a0d74283934f12050dbe35287e50ea61e9488b8cd90b1600f4593856509f22c6c35e845322c60ff45a09539155d0b6e08387130d3607ec4c38e99078215fc2ea41c980b6005c0e480451316455425e867b0d4a1fac36c87e50f4a161c35081e3020e263c156808f0b224d341aa881d27b245d416091990cd210542d642c18a7e13a47b3408f8b0e023a156c2f705f6265c9e289748393011440880450391080e0eb82c1147228c451a88e31465072602d81070e26005c10181c90b2248042c6919906aa159432c93d922ea1a943f586d904ae0a0c51681c51cf90a0e338866903f6410c86b862904ff047c096833084af1a84959803c8393016c0838017039e07240c883550b1208049ec91750d4a112433486710fca1fac3f187090f6a1b643c482c104ae235455f42578402005c2c381e504ae002c0e2837d091e16bc08681eb05c5095e0f282011206092c84e81c483cb079425d420380b6005c2c387a90f4a1fac3e789530d4a1a5c33d82010976064447e81e5188613e462041e585ee197481b89fe8393016c00b81cf0322080435287e50fd61e9436c8cd9101a071451c81d71585071617b8b27140e4f1459e4191820e1c4c34d845503f60d9c1e083e913ca072486b82e3023e0214050c1c9050618a4198405b8142051c00b951916e6273c156819100b6073c2c887a90f4a1fac3e789530d4a15f442284e483230ab44e782010d4a1f943d28785040633642c585dd02c3197c09e405b8142051ca8c8b7300b6221c0c3857d0e5a173405a80d7025608fa0a3cc1f14860bdcaa0405b81420ab44e7858706da005ca8c8b7312a61f943f587a50f0a1b642c8922d0b16159432f813d144a00f40fd869b035a28ac40c86050c5618b441b82dd1956047c35d80b520d201b411a828f04ae191c02d839706722b1a09ec2f703ae0b142368a2e8143011405080170402204408386a5027a26f4116413d8fca1e9466c8591138e140453a81d7164d028600b8895102202842c3869b03f6169c03b89530fca1e9406381cf11fa480468040c7820e07ec0f285a70476251ca6c80c72ae204d4150957b02d902863508191002e041c1c9869b0bd2161c0fd83c108aa1fc4050806d018e01ac535802f114a0fec84785bf027a04d40b682dd03160a2c25440a1802e17a4083839308aa0d540fd88110b0e08d414780a10cb219ec2c584bb0f521e943f587cf12a6192c398800a8143005c2f48107072611540fd8235028e11bc2c387f12a560a3c1aa869b0782204435291170fca1fac3f187a5045a1b6481e87890b16159432f890902c2006c0e285bf0c0a0e6413f8647014212ec253810d05b620d428387030dd214044198d1882c3284c1b784f50c06141c0b0845d249a04fa22ac1fb0d36041c9ec847d0cda19c422a9043195622bc08f8135025a1cfc40782348727204410086a50fca1fac3d28773045a45d41aa8cd9138e0e4c28082f71f2228d22f4c8110b0e005c0e785e90d3623f411645e9840217a20a3c107211e051c4688caa8bd31a943f287a50bd228b241dc4910d9f07aca204415882a1b3a2d6c83b05ee0bec4c94391a09e22aa1acc58906b6267411783911a59092e2c3884b06b2203430685ad04964a8a415ca2d10560d6c1ff482b933a34b40f889c3105528b642581f110192806443869716cd080e2c89199138e080c28192a68bd31a943f287a5233217a44e343cd82020f340fc83c0938f4c3457548c78a060e8244ac6a1032306441d044a9938e0cc21c2c69b26760b7c2df811f118d037e0fd869d099e0484a5a90430952037c294889507090d6660c82f703410ab6156835b06b24bf450042ad944a0bdc1568c04944b2b342818ace94030d6c1ac8c1a8b03005c40889530b021f8a4a9d47f24a9190605780b10c8116064a9803c825b02cc1459252820322941e682bd0236040409688dc879b229401784ab06be465c1e691c50b01210e4528843027604d438982dd102e00bc29a92dd11b9254e3c4903d05ee204410086a1182632047b7845d18ea434c286837d061a510424848a78652229a48bc331093920ae61b882b185d244613b90f9016906be334866d122d034e0698952834f069c0d78910825304a41e7845329461aec4f983b6922305ac1fa8081079224420b7d1db0c3206248f7816e8fbf079c0de87de93d706f40f349b38cda119c0ab9162934f294c2fe4981986213e461946bd88a60f3c085916322ae055c233912d0d7a1aea4b8d35326ca2be24add48d094914de22985368fef02cc1e4892f004114de29b87f6925f0f2420983f0925b091413147e78f4a) (ReplayFast.packedGroup 6 0x2f943ac8c2a870b0c3c3e7805b06b32cb4188c50115e10c3e1878da918ce10a481b430f8a02324c68b93c51855095e6d685011a3500ee01d8257008a04c42c38a930a06075217ec311113d095e01d824704ae0a3627f813084af00ec00b8256848f091c4294257a122204484883910cf647ec35280b90fca0a343d283550b1648b42b281f304ad0a060fd933a84ab18449704139a6de27aa099c13902661c4c16e849d03f207d427b88dd20da02d2125c3c9004108260da82f913a6278a0fec43d1e3d016e3d2874326e63e4201dc05b03fa00ec2ac90911312082427d92d68413016c0fe803b0ab242444c482f705f613ec4c641fd8076424402d84b6837311444bb405b8076161c02d813d811e048426780df028a06b450f840f104e116c035852b03ce02d40fc94b521ce08da02dc03b00b64244366808f024206e409e8389166207240edd3e3130104f6a9a808f0242005c91287e50fc61e943a98785207a04f40fd94b5286e205c186908514360ac424b8281060e0c1428386050292137c12291910bfe315a0dcc08f0242005c17b81b9166225c40e4c91f03fa01ac25341b985ee2ca44b881b5244a1f8c81e87e50ea619dc4e28315204a228c283803d23223e140a4917313f906d659784ff1609016e01d909100b606d42ac8c1e836b00ec8488b7280b700ec848805b0ab2051a047c2bb0fa5016e17b803b2122126201dc1b500b600ec4c58255002e262433d86a50fca1e940dc808f039216420dcc017131219ec35287e50f4a06e42d68cd903930d6c8aa41b9802e262433d81b905f61a943f586d90fca1e9433d89890d42161c8aa8f8506b613ec40e83ff12f615ec1e7854f225a33540a88605257e265a0dcc6a50fca1e9417b82f911ca25da0d0c0dd0469048e17b822f133a27f45258d2c81bb032c4119123074500ee0da805b002e161c4e7803b01ba080435287e50f4a1e1409e82f70342221c005812306b648bc27d8cd9007a2c6c2968161879e027c0458b5082471a5c00b82010d4a1f8c3c4822f15ea159c1ae86050d8a128c283812315ed04f6383813d03b62b0a09ec13d06b605820d0c9cf04021a943f287e3207a1fac36c87b50f4a161c17b81b903422b6466c91990e760d540e781ad049610dc99b907f0a0e220c01e41b985ee080435287e30f121fac36c87b50fca1e940dc835b245e13ec66c803d16361c2c4518315155d06e6100822f15ea2674a5f8cd928264d1457b835506b2194c01e40dd8076152c0da89cf00b6005c2c380dd110e0bcc00581870e5a02d44f3811903920bdc0dc87e50d4a19ec10484fb185d06e617b87a50f0a06e40b0835b187107262a5803d03721f94352867b041213ec57a41b98f4a428c91640dd83f603741cb81c9156a2ae47c284fb007a2af42bd81b88393005c4e789530fca1e143d2816103920d6c18789f883930e5c00b89cf12a61f8c81e869b133a28bc61781d7269a30e45158605276648341408c310a0e0c341e786a282c305842c840dd802e273c4a987e50fd61b640fd858705ee072406e89f91096068414c9037236e108439d803d0433153c0a840dd802e273c4a987eb0db21f943d280dc839310dc4ae933108f200f206ec2f70d36005c06e835b245e162c01e8565145618140dc885727f608620dcc69b1456153c1e793ab10da0aec1c240dd85ee34b44ce89fd27f602163028609145600f201dc1b5139e016c00b85870076080435287e50f4a021406e86af001607240dc85b703b7211c55c41c9802e273c10086a50fca037435084db05ee161c00587a50bc207244038cd883931a5c2f084ff26ca2bd44fe81ab06fa16d4554838d161a00f41228fac81bb273c10086a50fca1e9406e870706de06e63d2813d06b63e44a9a40dd939e080435287e3207a1f9459482f70f4a178466c835b15ea2be417b84ff138a1d644ce4085939e080435287e50f4a161c042800b01ba0dbc23784ff027b08bca0a8a2e81bb1a844e782010d4a1fac36c84db05ee07140f2856706fa0d741c9900f0c0a00f48cb838a810b1a844e782010d4a1fac36c87b50fca1e143d284db1056073c12583592006162c0e4865f027a25c201dc6a109b6273c10380170d3607ec06e857d1f1a01dc00b89cf12a61f943d286a109b60b240428fbd03721da4392871f00760bdc1cb9535143611543a1824508d630e201dc03d138a0914900922d0076076a06ec1fb01ba005c4e789530fc640f434d82fd12e20bdc32683971a6211bc20a8c2f09f63102237cc3318ca28d460681d71091105600b90d30a1a0c34a20883481bb273c00b85870016046420a80dd185e13fc62140dd8cf654d422a835b157230cc61c81d701b9115635287e50f4a445c7c8803c882b0bdc01e839315ea13fc584439385ee19ec3528f850fd634b457c945513f90bf64e789530fca1e9417e839707264d342c8835504060fee61c84ff18c50e5e33b931887270bf4a9a81d706df2afc27f8ab883930d540e4816182c2162a17ec9cf12a61f8c81e87eb0db21f943d282f703ca19ec0e48203007a271417e881f222d0bf63ac87e6840728ac83f9223125e0eba0e4c58706aa445c2c5803d0aca153c1e792f310d906d602d80170d42161c08387130392011440881b503c6262c8aa867b0406023c9a6881d04ea16b41c5837d1eb909d634d888919a9))) (q (q (ReplayFast.packedGroup 6 0x4e425883550382232433a869b24e60ff40d981f503de163c3d1903d0ea21e243db827903d20e8c17f8b4c83d3114c42f81e9083a2d320d2c093006e4e7c01d81a5038e076427c81ef961e33020ecd09105b5071e9cf90911972171416d8d88834b041c389804d13ca4e7c2c3845304aa0fbc07e834e81274e7c01d8587082a024a063c1070fc211ea049d39f00764e6401b8107212200ec2c3917508a623e43f880c70126069423840c7820e45e426b8cc128a217140638d9e8127041c8bc84d70076024c18882b50a022f920d2c4f5076e0f4450980af0809024e083917909ae42440a480928343076411d409384ae14041c98be5112230aa01bc03b0b0e0b6401b86970d56024c53b84f914e604b647e809a81430b6c53f4093806e161c08382d90d2e00ec050812d0ce229bc10a88fd039e1aac38981a1034a11f404981f5115e1cfc041808b038e07bc27c8da917ee2cb4633900d1edd07be21989290c9d071e5fa8b21125a363a0d2c03b0b0e23f422b8671039e0d54189859119561e8c1868751034a13e45fb8b2d254a3dba0d2cbf516424a946c741a1a0f219b40838b1d0bfe0f243188a1501161cfa096c4f70fb902862c3809b020e1c4c02689e514de085434b909101424f6423e893303ea07bc0ae88af038e04d439f87f713820682050c6ab0b0e026c0838713009a279410a869721220d540968449114a07d40f78cab038e02840e684f917ee2cb46b081a51b3d07365fa8b211aba36240d2c2b503ae04ce34290ba825b041c389804d13ca423c33985650b161e8c3d687510e7a04b42ea846703ea205c4578135292e08d4041828f04c209940eb94e2825b046c6b482e102920c3409684f917ee3fb4596412d97ea3fb4590409b820e1c4c02689e514de085434b917508a614dc35e890904aa276c05a858500da238201bc2d9007600dc04d81cf026648640968a768267041c848917922ea135c1aa8a27147629dc5368a850b22432c3ac409b8076486453b809b025b13e4539409ba12248645368a77150a14340838713009a2794523858708a6095407e83ef15060d3453f4037a43200ec16c809b006e073422b8449020e1c4c8488587026604b423e84b1012607d4655815d061a04341d881911f4a0e7c6ae409381264b9a0cac6710cda19a40fd904304fe435a096c3b10ce219b433481cf06aa0c4c2c88cab02ba06443d1830d023e40f435b8331025a1e4a099c66d06b21fdc141813303ea06f4655832502b904ce3fb810708fa115c33690910a7e024c1fc8347087606548558a9913aa04cc39f4195834a0e048208194868f1c541a342838cda041c389909105050d6622b86710cda19a41b388c906261f7c0de8cab02ba0f24192c5ff29d20e9a0e6c1cf2122041c389858708f650a427b8355038223241d88591005206f43d1903d0322073419287930efa217435b89af09f20c5462d41cd8dde17fc302877c832336b427c8d96806f013401b8153114900de84882db24320ec4083847b006e0d54094805b0ff6217427c8bf51b2e316c3ac8d5c809b041c03583670099054e0fa81ef195624840ae4037a122064416d9219076214fc083871307be081c164847b09ee0d544f283590cce054c0d981f5039a090401b939484d313e4590403783ae3e44a118f411d761eb401b873d04be02f413480870dc207b20a9d09105b6041c27b871313ca0d64333847b07d221b46b48153079241341f68a9b078e02d40fc884327410f1e036941c86b30d643394191a43242440c8853f07623d9c0eb8b4d16922cb459f8adf069b10ac76f409b820e0b643899091040e00ec2c3917922ea114c25884d706aa0d9c4f2809b05b60d3412a83e9036607d407e81bd0b66073c47e81290b2219d402d87a30f161fec3a887b703d2217413c82ff07471acc20e86b7298e26ba17fcc031ae636fc8798b4720261fe47b586dd092109e66e18c7f0f2a2ffa0f4c4530a0e217c894814903d210748098c0283d31efc6e140fd820e45d41b3871313ca09541f481f521220b6c229917901fa199c03981e92136073416e827925dd095608d80f083d3041c389917506ce27942299179291a452ca7e83e9078e07d454d81cd046a07a40ecc13505b904a65a6803d167e538c12a4073a25a458c8ab861b0c3a05544c8807281fb041c8ba836708a645e43899091025219cc2c281f505be0b8c3f481352741026e083917909ae00ec16c917506aa114c1ef909108ca081c2c382c90136073c47e8139038223242c886750d360ff40fa87a30c6e204c7c9903d0f6e3f043b490f30e4a1acc42f84dd0a0a143420e8d6c8137041c8ba836722f2135c229909108ca081c01d82c90322026c33383850c6e204c7b48ec903ae076407e82ff0e9e1bfa1c2d157079e269a04dc1070e262794848867306b2026c31b88131f823da47ea8ec886b3160c1e642d980760d64355845100760d64355939906b21a5c08390910076161c47e917922ea114c3f884d7070a0b5e57486970be615f40d580b5142a2a6c036813f046a0b5c16c87210ce6155c2c2435980760d641d1810722f2135c228ca770a02295220ad39907ff041c3f09174874748649cc43598076464c9cc9193020e42448ba835504ae0d64229805b1f221fec3d1875107262fdc6338d61066a0c5434081490f8e1ada1c9c50119e6) (ReplayFast.packedGroup 6 0x81c2c382c906b6175c25a837520ee140c27d856b0ada00445198a8114aa0f3c2a7889702a206542fd89e680d3075c15a874080231a0422581d71f221e8c3d587ad207a1d443c387630e7a01a423680f701ea004418a82990d6e0cf413285150e31004618088cd002107be2c38cdd190e2a14601835b0bae140c0eb900d274a18fc68d8dc30842086209acf590d3607ec08b85871b8a35bca328c010d020ad428185f90e82345c6e0854f079e05440ca8897294610e44884117987a35446a68d251942299c5f68dab0d02175c0eb900d1a92144c048c79927f5011e0489193006e00ec08b804703f202448c98117008e04d401b803b078613fc9158b2d18ce33040f78d9f14ee36b45fb850706b619fc7c883150db5011e090869d03f6011a09ac1170122464c01b803b026a17cc0c4895f153602d4036805f03f31dec1e14135806e00ec04891931a72328408b8d51232636ac581812114ce04d40eb8d4303b2504c33f86da83b3141c285922b1a5d04d68c981fb15ba0a0440b94811a922fb46d585f5056218143f74117a32600ec09a82d9006e024409a83550b0e464c01d8357187a00ec8c98b031942349426d8a6703ae076434b85f30afa350c2e2837d0d0a16ac30286130d8a0ca48d28433022d076601d91931606299c0eb8d391aa22fb415a87590ff61e943a994131e52350c56e85f4826b00dc0489193007604d40ec857d09fe2cb40f78d9f1ac229dc2b3844b0d0a3e443d186d317ed07668c98e890076076456e84ff165a07bc6cf8d6104e229da0ecc4ff165a358453b8dad1b4a2fdc0e0c1d704c104d601b809123263a2401d8d2514ce328461e8b0303ae04d42be8d430b8a0df434294130b561eac3028775077210843274135807634e46508d251aa22fb43ac87fb0f4a46e4a098d4904ea350a048c2e123b20242056c47f0f6a1e9c3ff87d10331024601b81f904060b8417186910b0e02441ad800b09fe09fc65e8ca715aa2914661844b0d0a075c3e482b12175024601b81c103f2080c17082e306aa08540488c9915f230cc6998a5d1a3e0df42b381d705321a140f885ab0b4a1e8c3d286050c1a181c04187af0f9e34ec69a85af206e416c36f932b211a488c0f5842116b60c9c09a82ab015902461718355042a0bfc0488c95185e2bd416f8a58812307640488acf12e207a4183803c83b3076c60381e9060e30e2048c58703b2002c21581e9012213041838a6283d307a449c4307a4461fdc1d7907e83b307640eb81f10f461e9481e87cf27fe40dc2158ca283b329040ec8a6885ff08545308c9b186e2bf44a181d7085640dc3e787a50e6e1634900902b0aca202c69f42e385c60d6c41e42e3840e348c6a08c9f18762c0469b8a6514ae1a142b385c50972075c2d594130c0a1e8c81e87510f121ebc2d782e305924cac8468507061a2fac92084910ff21f2c18342e39a6e2b4c6a742e1840607e401b803b0b0e0a0c1a782d9187a2c0c69c8ca114ce350c16fc42b0123075c04890368407464c0fd81f9038200dc01d8203024252d4821881705061a6c4a682d9187a2c0c6508a6717da175c0eb900d07860ff46a4420383f20d540e0803700760a0c10182d986b612ba101c1fb0d3630f45818a67194234e421584f91a5e175c81b81d70f9e1e9490082031a910a0ea428d4c84ff17042eb8cbc84f3112c5ba427188961a1466c81d721761eac161878708d9098615a823b8d021d0211bc57b0a9e4eb20ccc60d033108562e085d7193507e68c980370076161c0fc823b069e08dc27f8d9f12f21e8c81e82151b3e0f0c3bd922b0efe36b210acd9f1982136c74482151ac108de01d8c3d160634e4650842b046d08ee0fc81c1006e00ec11d84ff28a209840fd8121102e52d40478c67165a0f0c5fb8a77210a075c1fe900d1b4909867448d611982319c596859f07be29dc225894b129e075c14c8f91274a49b43d187ab0f5a108c216903d0f0e1cf42368265205603dc04382710dca2fdc3b2872b2a96185418c851511e108ee61e8b031a72328421585d7046f4e945334215a0060df4a3a900e83f300ec6d48037075907a69fc80a8838f10ac97b419983323eda0e0c03b006e07040e341d98856143476f41c7a1323e6a0e0c0370076071c0e04135914e1a5c035806d026a0b740ae881705c60c9c4f280b527ba0d4a0e3c4d11f3507068c984da836717b41cc4137826e04ac2b14037808a00da0d2c3430d7506863a28914831b10a46d4842519b50406229889b00cf455c89683fd22c626440c680668127114c27b871313ca45e42a188fd1212024c0fa81f902021612049c2df05c6047c09a809327424b7209ccb471b7d0496679837d1a19031e5a68b2d15922c4c3ac8ab28127114c1db404da2ea114c0e08072806f00ec2c3803701261a5c06381b3009a23f40e3404d820e1c4c9cf8587009a07644f2834f042a0492063d39f0b0e04e41ff80c70b0e002c4c385c5034904e62c381a1273e161c00585c5027206960d281ee8273041c84881fb0272251a0d2c4f91b1104e60fd857d027106869cf8107212245e48ba84530fe20b5c1a781fb027308dc11d81a1014301b48914093806e4e7c848803b0126069409c8a470b8a028209cc1b3273e041c8488139038f13e40e341b3a73e424416d81ee8273073c38982070b0e45e48ba845311fa)) (q (ReplayFast.packedGroup 6 0x1e8c3a8800705ea268c15a88c5048a0cdc18240079372001c5e9400d8be61a5c00641cd800a464c4cd898f0076071ca3b81cd103a13fc27c81f713524244a5594ba83ef48043d18751207a15a486981ef05ea2f4c122874720260c8c177826283df26e43ac89a2839b00148c9803b039a52ec17a81a8839b07040029193131e00eca3b858703c6424428083a105820f3c2299163077e27cc039400787ba09143d189550ea2181400387f8801b18643628021001a07dc86e8b5e838f25f417a8a3a8383464c01d8587000a078c0e08b491332282c14b81d3054e3d4a0e0d1930076161c00281e328ee0a9c14e8f528363177c56f40778d363be404a80768353278427f89d0832b2cac27f8b00832730dc27f8c60830f319427f8c3a826b0c343674133a63e07c2094cdad09fe354207acda50a02344a064c0f50192019a08fc2bb03ea41ac8e788d8822f367c2808d0c81ef2d646d440f5942203268b18157074902de0fd933b05ba057459a866a810f182435a85d70e1d0216443818713ce1cb405a808b2471011e596801189fe2c0a002c005002200ec0234055899e04846b28ab7122e3f82023cf590b0e01144878503152623ea002d193007600440028055002200ec4b088eb124a2544432856711320ad4471804680ab25440138023002a00946b288292421011e49f91fb242100168c981fb014a028c0238005286e52d4335861f06610016492895103f61a6c05380a30102009c03e88eb0afa0e1c9d684b90a8e25cc002866d158a0e0a023c95103f602940518047296a0cc48f89214808f25bc4a880a70132009c00a858711d6111427c893f23f6243c1b984db06b6071a01cc1d7117500de3d287850b220b142364011808e00dc2c3801100721a5c443800b0be6031406c8a9b016a0334064806d0ba2017c1c6805480d313ec5904055a2fa0db402a40398022011c7ac80370076161c042803915be2c0c5058b3f06b6171409484fb0a062c8407a8af0807300ec01b8047002202140438f590b0e0b2409e80b700d2305c5ee8cdd195a334401c82b5062a112c2b388790a06141c4208c9280d3161c2e28d6717f629fc93a850309f601a46868d891b7603d621b8218816f02dc5ee8cdd195a33445238039056a112c0eb90ba816f02dc5f98d730eda359c15a879303ae159c85d84690e8d02de1ad844b24ea12d428180b714fe289c2b382b520ed02de27d81d71f2207343d187ab0ea21e1c23682c306ea41dc85d8dbb0aca31e46df8bfb1a1a173c1fe40879eb2161c61e8d511a8632845338bed1b56171433f81d7056a504c85d87a3089204f481e875126be1adc29d8334810b3d6416480df03f602b40428af10a062c0a042c819010a021c4c285031a36209468981c117c902b60fd933122fa188454d811f03520b740c99336810f2064042808706b62f7466e8cad148e070466b40879032021427d8503010e2fd45f286ed22fa43e42fd8a9a810f021415a8087189a35cc3b689851ada0c549988569048a18143784087856a112c0438a8515021a041ba4087856a075c7c887a30f5a40f439e8087266245f4302828f04be552c879868129ca1ad2043c5031a3608ec6894085987a35445338bed0bea352418a82b50ad21bc43fc860505124cc46744011808e3d6401b803b0b0e00440058085069e287c0438b0314162c4c22584fb0a06073407b8af0810f00dc0238a1f1eb200ec04380ad06b63d6401d84fb0a06045c7c887ad0e9203d40d680b681eb075c28184fb1eb20ad43ed846901ea073407b8984822f3d645198a5501ef24f42918a0110d503d64438f5903ae073445d852311e63434435832713cd02b66de946518020ad450f8d6f089604ca043cf590b0e30f46a18d4d14ce2fb42b381d7056a16343d2813d0f9e34949fd88bb0c0a128c9af40858022011c7ac803b006e0214581850309f62bc41798b20810b011c06f85870022002c7ac803b006e02140568887030e1cb405a81b11eb200ec04380b78bae0d6c5e98a27274a13ec21084bf17e9021e2eb835b110e061c39680b5016e167c3578f590076140c27d80f5010e28cc1798a54810f075c7c880870f5a03dc35340f59eb2316c1798c2a810f3e443d287cf0f5a1cf40eb8299274a403481593fb04ca100412180870c2a1e6c37540ad9eb2140c27d8d1705e6364a042c587001630f46a68a6717da175c0eb900d02323522008c0471eb200ec0088ac915be2d245058b4d15660c542eb8085167e183433f8090810b3d6456f85d715921a6c06f81fb16261a040428090802300ec0238f590b0e00dc10382c901ea0d3c08b8135027a152c0f7801117f62f745e980ad17e500463c982030022313453681951acd080e60b8cd1148e065618a860d0121004622582b506b612d483b85030ad615b42b3801114fd04d62c3834f050637146de94651802159c33f82b50e8e11a483b4117987a35446a18d4d14ce2fb418a88f681eb00ec0238f59006e1a6c06f81fb022e04d407a8cad189a2fcc53685d70532075c806942f0a2635b207ac03b006e011c06f81351eb21a6c0fd811703de03d44ab8bdd17a6289c1ad829903ae49b428184fb0c0a18245f28bf511de2ffa07ac03b006e011c7ac80df03de1a040fd869b01ea291c0348cd7046e252207ac2b5007600dc0238f5901be112c0f786810a96) (q (ReplayFast.packedGroup 6 0x80406480ff838a3182078c6e3071103263f1903d0fd61b643da81990c1a4fbc955929b116222d46218bcb085a108c0c08321019103ae113804103be041ca068b3b13ca046c078822c819343241ae849b0e4e15c40f64077a796182428382be80b303948c980051b322cb453b80590d3a03d42a181211f360f0c0fc922908b2141c03b8bf680b329dc6338299000a36643218d610392367c06485cb06fa03ac26d8e891f360f0c06e8f6f01524fe402c40dd8aea23b41fe83cf03623f3c04a823301ba0fd2075c69703ee06349cc830f01d6114c3e884b101fe4f6210ac355204d07de34b836502124fac0fb41c98d3615cc9248e9903ba077c2bb81e91f3503266b08dad0d02319c53b8d9f0b961834048831517ed01de6cf8dad0c1a19fc32186b300ee1fec21087bb1f66149c0648da481eb49240fd81df0ded03963219193000a039427c84ff0a0203d400b84c513120e8406183650902262c33d86a50fd61b641569513135905ce9b793a681eb27a40d489dd03de272a072c42b09fe03d426280e5024a05cc10a8121011e2cc45b981c90433076c17b8970842b1a742408211808207740fbc1df03d105ce00b9091133a48949f787eb045e1b6480393b8824b001484881c081cb03d409281730d2e039402081dd03be2dcc0f4c107114a5034499847713ca08e2072c12501ea089c07281d98ae607362bb8e9881cb131400b84ff0856190c100822f0d4a1f943f587bb0db21914325842f0c0a03940d88a63278a25120b9c12501ea131400b850109fe10ac32189530fd61b643228605277205cc4e393ef04224f1461641738c0a089c25981230362076a092c0f50a0213fc27c9193000a049409481c102e621fa0e0d435186905ce34b812c82534b2c9c44125800a131400b842b12a61fac3f187ed0db240f43cf86450c9609ac092869b03f60f0409481cd14bd04a626293c5053631cc45c88bd188a0e5c287850d21a605cc1d54125898a10ac41f81c127de4f1463940f589fe464c00280f5022e049411b812902fa0f2c3bd857329822d0a094d193000a13fc07a8117024a08dc0948481297636ac5338299024202dc27f81d90e6a350a092d0911f35045e8488d3c81eb140427f919303ee1a5c10a849309fe14048c981f7042a049410c8225022e03d40f48cf2844b07bc11b42199a4a35246a181e98b9607a2092c4ff0a02464c0fb8215024a172c886811706ca350a092c4ff0a02464c0fb821511da10ac3218219087e0494805421989f2140410c857509fe10ac11290370f9e1f4439b8771046e0ff4120902b039e0a448b083551d1234948138d42846f0f0c113c365141e0422112ca330d7a299a10cd4bb18b61af461542158d2e464c002938f1a7a04b468441f7842a04a40fb81918d36124a094c12904ae07bc0c842158a0213fc2158005271e36e469e8d091ac6114c286868127b2042c03b810706be27946d8825507dd084651e82f71419018634d8573249207ec03085ba83ef140427f84f908561e4c0fb80771b12045c0f78d4283ef0ec42868cf31a4a07be22981d386ca4f620e6ca7114a2114c58b41c194fa29e49f78a7a821f3d3c110820b1c863dcc08791d71d3a096c7cb41b78422089479f8e1323ae043c7a482591d1506c62ba912c81ff0d54a8d40eb88a6462c227836313ca27ea072c1db05320392063c0eb28ea165203bc60d0de500ee1b0836913c900de31b88131f261d7c1088e7f20aa001e31b88131fad00168c98005007601e400380372326001401d80c70d2e221c2c389991592078c505804503a60a54581807709f6282459040c7806e001c8c98005110e1a5c01d80c7008a2824a5b84fb26a900de01d9193000a00dc4cc8adf0bbe2d34003858703c6282c0e981ad15920a5403b804516060d6c2c8850309f61e945788b21266e273421b85251626232c22581b080ef0a9c0104037800a464c4cd8037007600148c98007008a52dc46380052326001c2c385d9035a273499b843722fa4cc44d480770a0e4cfc3028681103a43742b483d9244d00de01d80052326001c02294b7118e001c0029193133606b401d80ff008a52dc0e38587139a457c99b8437135212c422584fb26aa149446581b10e8611ac01b41b1835a4cdc29285210d02141c8af84b1086e01143c587fb091a1acc086860505ba195413d90df019e20bc5a890a5094e2a2a07fc03b000a464c063d4770b0e078c153829d004317647a94007a326001401d8007004206c44cc4021800e008400291930b0e03fc0db849480ef09d424a4021800a464c003803b0042424406381a8804300148c9899b13521a0401d800728ee071c01081c105ea171c1138bd318f20ad403b881d0ad2552c39c87a10f6652ec0839126838300148c9899b131e00ec00385871372268c0f783150ff613e43a9850126aa06a47f683a1020e114c0a488dd162e125207fd193000a0082063d19300760bd42ef8c168043161c2ec400d9006434a003c0052326263c0e0803b000e0034564899914160a540e98ab3118a00f40fb8010801b2664505898f0022424408380c70ff613e43d28b21137a483a003c1c1039a00148c9803b038e51dc003881d03ee003426483c2801b17cc30c80210d2e1b142ab8329001a2d8408280ff07a6139c4f284aa83ef4244083800c800f464c002803b2402) (ReplayFast.packedGroup 6 0x848c9801103c1008601b80210022061201bc0370042004427f80eb20dd01b684b8a36806f0084008800511b5008600891931982008400891930a0213e427f8c93197207bc6504021a32600440028cca8023464c01b898f006e004401086e900da17cc07f8011006e419c0028f1700421ba403680bf018e20449bd80f10be6094400b919301ba136c8078fbd01930df407e406da326008400880370dd200140008f16806f0044010919300da00dc06481010b4e16b4072825313550396262801724661fac3da86790be61a5c4c5837d021220742b781bf09fe16bc302898903d6140436288a7074203945b041098d2e18642ab8b7b0d8a4564194894d082e139c2a0410190720bdc7dc40c9806e00440028092806f01b400880370be6032407fc18912be2a6c05a865708760344172882709962dca064c0c900da00dc2d380c700224dec2f980f104a2131400b919301ba136c8078fbd01fa0df422e84ff17d2091452c40fd90c6083206ed37b0d2e55f456b81e900810326008800500da1a5c27f84f90a020704094812d10fd026e0dc82fb29c101b604d806d0187464c000406d802201b401084ff212234b204dc06d002213fc092409598a60bdc58c406d8022131400b919300da0254026854d0d4a1fac3f187b5207a1e244cd898b0b5a434c1be850d061a20ec3944095800a01b4008809381860bec17c8ac080db01b48c980010022001404a80930022001428082db10fd024e00880050126025627f81c08127004400280930a0221fa049c005002201b400b84c50a9a1a943f287e3207a0254428883f08a61eec049810b083a03f40f381f50b01024e22981010126019a04ac011000a13e4094406d8042004401b8017098a35c435287eb0db20ab441c40378022008401b84ff1a5900de010801101d600da02cd47507e100de0028a9c802300848c98005002236a46cc8a77006e17cc2d38d9f012a4dec02c80f112be06242e481211b4a02d454d81cf17ee15bc03686570ca2091450c86050be204fc3de80f3034102568c9898e80b300448c980211b5200146cc80370be61a5c53b937b01e2094407f80051b32169c6cf937b1ac20df41e18d7d1b4a169c063853100b234141ed8bf7077a2b92026c69b26f2037408440378022464c0108da9000a00046cc40118042464c04d8037012a2d242d380110a663e240fc4011809a02548c9803700422d242d38b3f01361a5c0d585f314162c4c1c6837d15920a540088697040e114c064811705a2043c110820b054a033c71040958042013401b809b040e464c04a853325b648dc3bd4095809a0bd401080370d2e026c1039193021a17cc0d585a7071a02543e289a918f207442e9837d022e136c80741178d2e081c22980c905a206dc79f88a71e9e085c05a80cf1c25043610392da806f464c01b8021169200140ae41098d364de49248197009622ca01bd193006e000402682f5232600146384037813601340109193000a36dc27f80f71a9a2b6c01b409ba32609a40268207232613e49aa404da32613e4026809b1332277408681a8813701340029193004213fc08b86970236026c9bd80f101ff03fc0848f9a8137464c0268005004213fc08b811b013634f208dc005271e08dc9cc4117823e2502026c0212326001402689f1000227a2026c0052326008408d84ff023e045c026815d80022cda08bd193000a000408b404da326000428084ff232600146dc8d631a7a34240ce8bf921a60ad408380fd0ff601343a988210609047e6db80f703de353208dc94100024e3a07fd37b0a6207bc07f410d8042464c4f885a70be61a5c0d584530192259c2a1919312fa268c01089f1000a27a45bd89ef048a169c4f689d9071a0df47a482c5020e3af2084d37b1e9615dc3ec40f18d2e155c8428b7a8137026c2998f8881371a5c04d81ef01e214c49bd80ff893e26fa04dc4530d2e23f408393d901361fc416b40f188a61a5c2ba8629023e242441888ed057a27940d2882c81bb07ec0cb40938cce024a02cc57710b62592024c5751ec900868c98059040e263c02c802105f20bec103800509f213fc96b80dd0d2e2624560804901cb032408440dd898a10ac17c82fb0bca001406e80e508a6074c02440e585f2081c4e494050411037659c94051409008602c8207232600844c74037840e042401b869b0191008602c8207232613fca5b919300b21794215850101ba114c002802101ca0bd40e98c2a81cb074c5784021840e190c0f18a7b147e0a5c7af82a90041037627c8207232653e2064c45302e502560e38a0a806f081c1b2810912ca4434878803680b3464c0728059131d01de91287e50f761d4c03b405981ca190c0028059002e025478b80f50a861b3410c8b730ef648ac0788507038618140d884b2812b016407286432326001478b80c90236136c10c80950ae64ee492481fb0c6a3a6431981df114e02d42bb806d0739025640880170c8608049568b730fd61b6407f881104024ab43f187890fd61b643da84db000a3c5c00b8643012a0bdc0f28a0306fa02a414c80dd007902560028f1710222afc6218c3306fa02a47c786d11ede141c086857507fa455c04a815c8237032434b800501ca016478b82270421032600280e500b23c5c40880170592254c07580f1019215cc0e68b7281931fac36c88110c86))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac27d873b0f6a2c7c58380a91635028610082f728ce028425d884b18ee31f45e8837d0ade0ad43ae943f0cc9028635086a50fca13ec3dd8a3318ae31542938bc880ef08044e78d2d045e1a943f287eb0f761ed44a282f70e7602ac57a4031800e004402c8045139e005c4a987eb0f6a076404a803101e201dc01e80a10e162d2c58a80a915c102863f587b50fca1eec1008017252a028425d884b268a2cf2050d1b7066e2a8c561852713ed01de02c81d9000e00440228095139e00c4078801712a61fac3da82f700ee1c2c6428c4f183202a46404077800e0bdc02c81d90022011404a89cf006203c400b89530fc640f43f586d90f6a080403b84bb109631dc9a28c7c80ef06b400b807725364aac30693ef0a0e0c343238421291a15841478fb312da00bc59d81f525e101de00b8a3918ea01dc5e7403189f6273c00b89530fc640f43f586d900620bdc45b8b1f03322c6a018cc5d18b2519c62a8c410062302a04ac9cf002e254c3f586d91a5a048c4ce8c37180e30bc221865f006101d626a862280b3001c0088005153a0164036c87f008a140c0e04059802206b4003800501fa070402c809100c313ec04a4059800a21bc0e0844b11b6005c42884fb006220fc34d81fb012a21bc33d88db097a4ab43f586d900da01640308ac1007a1f54556406185ee2f3403b8c6c80b328ac2a786050c8a4fec210815118a500c633d84bd255a1f8c3c487eb0f6a005c1be92ab0c1a123c09a85b0800f00c40088f59008a52dc46380310022001c7ac8045296e06b404889ba800f00c40088007099a156484894f909f652da003c03100223d6400380452ab5001e01880111eb2018400081ad000e1a6c2b98577249216549d6877700ea0c4a003c1e11102266ca778681053a0a9c02c8ad7296e028421084fb29f202dc31b8813000e3c8c22385e5067226e2050c1e1053a0a9c27d94f9014202de1e790f4814318dc40980071fa20e6c7e9408fa1de548c2a4406b939613f44ee4061806200440028f5910f500c605b803101ea00c40088a1f016e030c00880b70062133c090802b006e01760d688270282103c09b4037811e133c01b81ad104d00de0358b0a80630044018803700771a5c44380d4806f02dc0618031816e01840758011232600dc5a48b03167e00ec56f81ad00620244034403b806e00448c980eb160613ec5908b4d16922b2459f8b130d0a282c56f805d27ae0df40d6810c806f03ac0089193006e00ec6a680a1035a02442fc403b806e03ac00880b7232606b401d80ef01ba464c4a48031930a172c44382070a96112c34284b506fa555c2818cfd14aa128c47984bf149a017414c86050c6218bc18680cd0256035c9fd85a11c863a743e8803102e21e3424740ef8d2e30f45338d251666350c6508ce90532172c21390370fa21dc43d380a91a9214b44768cfd066612fc25880cd01ae3f1c1f28e9c807706b48c98091007603bc27d8d8881df464c06381ad01224d7c9b080ef09f63572077c5cb0d0a0df427d8bf51b1e0ad442740c7835a024434b852d0aea153c04584391f6642944f28ae70ce603bc47f403b835a024461e8b331a8632845f682b50075024634b81088077172c692868514ce1a5c9af809127f61d743e885650ade1e9c6a4849b0a5a07ac21c90a5078200ea048c1ad110e1a5c30286070d8e3524193852d0aea004c4f3808b214a3d8c47f803b80762b9a01bc0eb002202dc8c98037035a336c6b78d4d1b7a0df464185f9012202862818d1681230164078863710263cd419d83391fa23f9c3f990e6806f464c01b8cd114fe359c63c8d431b7e49d414c850309f634346c480f100ba18dc40980c70122111c1da839b1cde3f440508fe6818f0c545fd4037a32600dc5368d73195a31343c9860d0b96024418a8bf2806f464c07f8037035a2bb406389491941031e93a837d0b9633f402e810d1aa2140c68d405da34a0d241c5834b09dd00de07f919324ea017466e8ca1089613ec65c80f1018e335c2b78bdd1e3a00da063c20317b9017607f854b232606b402c805d24ea0df42e5810d0c7e03c4063410d8532183404883391e6a06cc78d405d840e0b2460b8c3d0602321c1be874d0c1a1c6c27d805d18b63cd4078863681ff464c5238a67096a0df408680ff0a06295207fd193148e28ec0d6805901e203fa086ca85146622a416990db253503fe542860d06fa18dc5408f3501520ce42de40f18aea0f3c1fe838507c2093c83c815280b30d24546805881d702dc008957d26f6196a05bc011027a004407e80f1000a358c69e80b701d636c405685031a1103ae69e81ad01fe36e434b8887141203aa07fc6851a7a332c25a844b0a0613ec6848d83086e4cdc28385250a42427454d878f0caa20048b840b7800a358c6658a7b1b6e03fc05b850309f634241798d82816f00146388299096a112c6dc86810a0613ec6848d83021a043c22380910d6a0e6c3fe80b70f1a2ac2087c00503390436302860911de36d207fc0051b6e06b46d8834f0d0a03fc34b850309f634246c181098666280425f40ff800a31c46dc860d033a024207ec045002103c67ac801081d713ec6c140e585ce1ad206ec5031a19031e4098dc519ba2d346b98dbf1aa2300c6e1813924ea172c22582b50ade1d7201bc5cb17ba149c66b40218aea0a441e78b1c8023) (ReplayFast.packedGroup 6 0x44347bc805d0e2e0d0c03b843d0182013c2299129149e060c03683410aba01e42698ef9007501e64828a9680ef01848868f79081a1c5c02e857501820b94220912901a201dc0dd81cb01c603a409f4077800a01848868343081a15d47bc87170182114c02e912900da41c4934805300ee486434f407780c2443420685751ef21c5c060845300ba44a4036868f00ee0774175407780c215d488680c106860204184406d8ce641ac07681ca80c34c1c107835080bb014c02cc0330001014e02987330c32105c886864f0ca21c5c29c888a80a74adc0294055800a0baa029c3d727e61064365404d87ea0fc404683728077001434f4037800a053a018c005011100ae0188b90804b00945df85b5079e00945df8cd5176e00045da8567178219fc5ab8a9f056a287402a802b1722114c8a5937f0a0e1b54a31402b805600c627f8bb080570f3c0128bbf19aa2edc8bb8eb317361a2450e8355008a2a7c5c88b570b6a112c0008bb500a6159c36987a2804b00ac5da8037004a148c0184037804a2ec444284ff0d7a2e42015c02b004b00945b6402b804200dc5d8836500d9009e33085cf0ecd009636a8bc116ae2a7c01d80270a0e00ac5d8850d173611648ab8024804f009c54f82b529421ae412087fb0ea60cd40a48761004b009450e403b97020174280953b176100de2918036804b2eec304824516f201645da806100762e0402680251721016602a85d712a900ee304805910ce2ed2012c2450c121abc0128ba5043600eca2f83bb0daa43ea026c6090a0613ec5c08ba5153e0134015c02b16d9018602c8b81048a2de45d8842b00c210bc5db834500db13fc5c840618c121f3c3e687530f7640f478891a10bce1984283850b17360c2c9878ba480bf43b41f0907880b314045d88609048a017c8ad87c30e7a01840e7805880c309148158b6c80bf09141dd83bd174a00ec02ec503172100ee229914b09ea00ec0a487fb0ea61eec073830a80b318248ad87c10f761e043e78b79136e109c2e58649176e09742cc835507cd01560eb8a9e80a7075c884404d943a148c5e0803b0ff62d5c3a982b5048a3ca45b6403b8a0e147ca2f86b2804b13e40128bb0806f52345ab80451722190c5b68885095a2a7c5cd82b5143a112c14c80371776091401d826f0e021b24a0d84f1031e1fcc3388407161a3e7476c84871f2d00ee33486750d2613bc5db83bb24bd00de4ca891902c22daa018cb6d291a21045df803117760f3c8ab84f30cd22a7c137802b178100c60228b9100622f0401b87cf10d600ec3028607246a2eda01dc4210c8a175c5bc40378f4a3afc5bc403196da2a7c015cb57004e00c43fd802b294e2eec8bb945e80630ad43a987bb066a3ca40a482410ec22eec15f8a1c80572db45ab931b294e1ae4a2f85070f21009e30286090c1a2eec4778bb6804b13ec0228b908047075c15a824523721e8c3d687510e7a131c1824017a6fe1d5200ac09f013a0caa008c93b260d001e04f872e800b0044002800723b200c406f80a7014a028c0138023002a009402a4005800e47640188005002e02940518037005607ec05f9308806f001c00291d9002e43540188121014e029404c807b00fa00ac0fd93b9208652d431e83990d86017c13680da8057001c8ec80370056484a01bc0271f12541c4144011800e00140088f59002e0134003800500223d6400b90d500a600ec00ec0a7004e0e3c00e807f12c22494475803711a5014e022801080770074040807b139e080417e839102621a943f587730a0607548ef83f708420d54813885905ee230a008c007000a464c00b804d000e00148c9801721aa004411580a7004e0e3c00e807f09b6403c7de803705fa03241c8403782ee25a2018c05300f100ae1468246802f215445f82f712b10046003801101f602e40034011800e47ec002817a800f00140088007002e133c015809309c649242f1402b802e04840088559099e001c3508005028a00ac11e800100c20492015c011002e0484267805d0022005c06f84cf005600dc09e40178062001c01d8011000a024c02090af10d2262c00b86a103c2013425e85030b5a0e2c4c4837d09aa403a01dc01100760014003803101261a8421b81ad000201142af80910d2e221c2f980c5018e07f405a403b800e00c4008803b10d2140c02289888077001c0188101131619ec35081e1097a4ab43f587b5000a024c00881ad008a00ec0638091103a021405485ac8077262c4c481010cf61a840f084bd255a1fac36c87e50f761d4c04d80050126005c4cd84fb007602dc40e86092796500c9fd850713060afc4d0403ba5ae0bdc9a84031802200c400386a100b200ec0004059800e004400288db00da00c400880590d2e221c2f980c501b2022c05a4059800e00140188011015a20fc21b886f097a005c4a987e30f1201144358279038100c602c8007006201040ee81df002206b403b80950a46128c25f948d094a0dfc209812b00be293204ac031000e0044022814680ef01640038031008207740ef8011008a273c00b89530fca1fac3f187bb0f6a1b6481e814708be0644100809500ee140c55080a1072a288a050cc25185a1074613407783ba077c22f857512b6269c1e984eb167627946b44031800e004402c8045139e06b400b81d9040200c434b8091018e01dc050803d0d4a)) (q (ReplayFast.packedGroup 6 0x148c00587030d26008400f84f28043002c8ff8a1f0a460014486869320d20084276810500aa513437d40218016148c38186930c1e007e0c58700803b0014137400b921a002c0d684bf00e2148c00e80af003e249c48c863a803f00740d684bf00e2055402c401d801606b425f91ff011e47fc00581ad097e287c0318523003e008433486970d7e13bc30791a70039008629186c900be0014195401f835a12fc03886670bee019200ec3bb143e181409f80d10c6213840b4814f0b2a013a005c523059a19a42778667265606b425f807123fe5234489800b002646740b483cb00aa2cec2cd400b8a461b2c16686690c1e062c03181ad22420a1c13384a3235e48748d18249234e13bc1a48667265612fc357854b09ba002c04f85ff029e00c400e9337069e392448d8175013a01dc04a8020803b083c983835700360074588811d0142007c02880bb0e2200dc7e440a19e321c44743409f859a19a40b2860e813b218475c407981a204fa03bc51b0a320dec205901480e3148c206841311e9019602f863b0599018e031866902c6183a031c5230d92018c0c580050e01018e29186c900c6001400a40638a4613cc16681ad00be12fc209805915a20f3c8ce40598a46233c1f9404f80160d3c03b80311d462efc5cd80a90f6217ba01bc17f0812121c4918516803f3a9475585a91d1d00767bf90050b523fe2009c037018600dc00e81ad0026013c2af85630a42195c87b801f24924de413b90b300c619a46c3401f803a004c0d6804f0abe14844eb8563006e193c32b90f715364de400f80632932361a027c037003a004c02c8435000254bc027817909dd013e2299166806f007400980590dfa06b425f852323fe10d4473893480572cec02a401d802600dc00e84d500b2136467e401d911a01e4015809d009e14bc2a2806520b606b40098563136200dc00e404f80561ab4000402b805601c4027402b8aa200aa027c0790aa2195c151864f083e01640d680130002019429786c3009e2a6c021807d003a053c0b6812f2aed023e21e892880f3027403c8055013e169c82b808f0aa2195a04fc055013a01e4009923d011e027c3208650813f4da485f88ac80f301e404ec4cd00e101e602a80a7014648f42a440718a52000202cc1ad086e016425f8e69266e480c009848a80b306b499b843700560002027c92924060104038403b800a1daa009d0d5002610dc027803b009e004c2ba84372a9a069c844404f802610dc99b88df00b100ee5b7865480273de48c480130ca2435432b843d0a3a15d4027859500760304a8e807907c5004e04e85751ef2165401d80c102222134009887d21d244a40028114813b15d47bc91c30c05026e54b8012804b00945d24095817602f479040938d420246002881a811b26cc896401b805a006c0f34061936a017e29182cd05161b2201ac0350f2e017c0308e7f043a3da2030c229043e385a02fcfd71c96088c7aa404da0d6165a023c5b90a7d00ce32b90550b2d00ae3278033247a107c9a140218f3a1c740cf401f92c607fa00cc0910032007c164814f0042286c1fd94bb247a1aa41c4868d0136100c0c9875b0c22285a010c0910032007c1748021138a00f492b875b100648f435481b50d1a4b1430885e08043007c1648019029e011a00cc02b018a024c1e7804d0aea2c7401090ed03620064142404d818a00ac04985b5003e01340ca82e9030d0136062802b0122024c0af83cf0a9e007c02f82e9138a02b42f0888f0b8201343ab84210cf9017e062802b0122024c2da877902be1abc00f8a1b0326154c15b86870b82159c1b781d70e8e0bb40f890bb08d252ec3d58c33185e416c3ba806109620c1c21582148057024c00f80c500be00ac039c3cf063e023430289950c02141c120909321ca3dda02fc095003d00ae1c482e90369007e00280bf000a01cc402809f018a02443c180b7056a0bdc015801f0fae48f402f809d08c6020e18a80b8803f001404f82f7005602440eb801f2116034a00fc091013e00140398805053203143c180b703e217042b3801f0f4a169423187cf01060f3c94c864a80e701cc00280c50f0616d40a7923d005501ce04f800500e6034c05f82f7211600aa039c073013f001404f4073800a02fc3c1809d018a02dc050846305ee00ac06386a9019219a4347807281a700145c584ff175503361e7912d134e202427984130571017e02f8f788193160c0708906818f0ff4336803322ad031624c89df000a0ba420d405f879e017a05cc245017102fe54a84ff151d02e630483050de21d6c32c8803231d02de5a784ff16a502b659284ff15f502ae0d886050119028615a83150cfe18442b791cd0de21fec3a98709066a11241814095812a271204fcb5d09fe2d8a04ecb9309fe2eca04dc31f062e286a04ac2e91435024e0ed8971000a0ba43c14091812200144d24091aa6a0ba44e4408d8d060c7c35a87fb0ea63ddc1d490d0811700148d740538d06014a044c00525a502160028b6480ff001403dc3791626349c5cd40798822144203bc2cb059d01b626e853e80c3135c27f893080bb0014196405388060c7c480404b800a25fa01dc03b0102195c327933f083224742ca85970e2e012c021805d00a6156c2b1816d08e6460202ec4eb01a6157a029c55f09e242240ee845e8077014c20680610aea) (ReplayFast.packedGroup 6 0xdf403d40bf80864dec1024043a15202fc021827d01de169c06e91f10afa0caa06ec5a7006a017c84584f901b903be84580548087187c32840359cf203c40058035008603bc02f84fb09aa0302078ce790025010e73c80f10196004e0098002806b1864005803511d2288400582730cce010c2fe403580d200d2078c00b09fa017a077d15f02d60f12076c15700bd02de1748092807b544c02f401b800a2da405b82e90079000e001801a80d7000c035402580060092054c003015103ae00180f681d3000ca8b40e78006095a071c003024d0386001939081bf000c43240dd8006254206dc003119903660018b1281af000c5e940d58006319a069c003190503460018ce8819f000c5c040cd80062952065c00315e103260018c2a818f000c56440c580062aca061c003153d03060018b02816f000c63f40b580062db2056c00314ed02ae0018a3a814f000c5d840a38006321a050c0031ae502660018dac812f000c5e0409580062f92049c00316ad02360018b4c810f000c50e40858006282a03ac003133101ce2e2806e80e3000c5a6809900c1018ea46805e80af114c02f40358c3247bc01a4003800a000a025c1f323da19b46904049871641a466a403789de017a00dc1ad000a01dc02280890096026c093806b03ae006c5e98b6d056a1a0c01b806f06b60124018881918fe0ddca944049808a02242b385c52176164c226807f00be133caa34037813600145b68bd3056a01ac048803718fe0106281803b09f601cc02f401b80ee01ac0eb8005065a049c04d808905d22d5c15a80490ac6015c04880b90dce0a645dd80310af621c47a6801b00de4a341ad804080af457c281803a8093018c02b804880d700149ba40578112140c27d803b00be10dc99b8a9313ae1484026ca9b22f9012603b80490121012e02280890067002c0194049800a049c04d84d5099e0224054806f0a060d6c01d808709f6009402f82e917a601cc63f40419f860cec79240278016017a001c6a1004e0104024800180060002024c027014201060a7804b004e1a8486a8575009201340208057012a140c044405783ba01ac32d404d8092012c0138075009a01c401380490286012c350806f00ae130c044405780ae021417886a1011213ec02f80ab1545021654784fb00be228c4498a8880af024c04684210cee1a943f1903d05ee02142ba90d522d225b42308056811b19dc35287eb0db2025c17b808c812f19dc35287eb0db2025c81b89f4812f19dc35287eb0db20236322860503620216053805e80af2d0c04640498032009c02486a1003e140404a403389f6017a013c0a3006601bc042804d0bb6053c178809709860d6c03882f7244a1f943f187a50ea640f42c58027150d00ce0428057015a54ec0428057015a002c03785db029e00cc261835b00e2140c91287e50f4a0254451943b1f220532056c05f0146029e27d8032814702140228056813f13e402f40998c1200f202fc05f243202dc02f408f8bae01ba045d41300df02ec060406b83be030a026c01900161a84026808880d301bc03580190116002c345806881170064035800b009901be03580190016013400c868b001601ac27d809e80d71a2c044404d89f6023a012c0251775010e26a84a108e900d632886c7113a1b12019c019012e466c61e402f8142000e027918d00060624a97817d0145000e019918d018a013c009853129b2026401a8453000645d41b586fd1452013401740358066195c8c6801329b20344328861f0c0a48f406280430b2e0104336823f006a01aa021c0130066195c8c694d901a2026432886270c3e031406482e50a6202d459d80030cc603e2001c53110b615e42ca80030b2d00ce083808b231a010c019816c8087010c06591d30b3900ce009804f018a4634064853107ae0ecc99f808b02ce029c0b2815b022604fc9ec8033019e0dac063806e814f114c27a855522ea0594118849f2799028e009923d0159022e00980c50192029c05191fb011621d2064c6250b864462063ca29298a2a6a062c0c50d16004c056c0ad003d031633385310b2e3d94345804f23f61bf401540c3968a0102060c0050c710046008919b0181004600880c1840e0152006c00d0ff102fe2d19236809f186402740bba43202de8cd8018816b48f402a40b38af60ff204bc6a10111023600580cc801b1d6c006405780ae1a8400f8005029e13fc04484f90a02017c04a91fb0d79015e00c80050d424244038814f003e01fc02b93a90c0a02cc2808095021613e402f8097011902ce3508453015902be059824a815b13e402f4077810a01dc59b40a9a8be0dc46b940a789121c12052c501004102860098018813f001497c407581f601d204ec0a50a69026e0028814812b0014450408f800a4b3203cc005275d01de00291ca80e300143fa406582b21a22031c005133d01860498b4880bf001419740598cd210c2013c315004d01460098010809f026c7bc4021804200445964037863e02e2010c6a1003f0014358401d800a2d4c555801105da2fda008c6ad09ae0062005c01f0016120c31a85230e061cb434991ff291a173403080110ce2183c2fd826f016a0b5403c4011803e002c34991ff0b9a14f4291801d002228041f58aa48023007400585cd0a46068c3498010803b002c3498523291a0074279401f800a))) (q (q (ReplayFast.packedGroup 5 0x312013c04f0af61bd4301860504820392009c0110182030c27d8019004e023404280410051004600c80890026037c28180cb09f6210401f80430022013403a4071800a038a037c06f0a0200ea037c01f004e13f427d804501a1002e003800a80730ad401c406b818a00be06b8005016d00560478090801f001c0eb800e8017005400580ca802b021400a800f008a01aa00ac0850052023400a80c1008a00ba00ac085011a00a4020801480d70214007802709f60302034c08100a1019e017808c80cb00a4042406180ae11da02fc03100e601da02cc0e101321424050402980e200a201bc057006d01561be806e80a712e4037405189ea017a027c3cf00bd010e290805e807f149402f400180a2000201ac42b00dd00be010802f0a0e142c286805f0ede0362017c021005e0d94183809e805f0184010806f085601dc76f80310af61abc27c805f079e02cc229889700ce1a644b3400f801e008406f802d803213e435e805e801f031c03080e9018a008400c800f00de00149e287cf1dc6030a005c4fd0a02017c00580208053006c062808d00a6005200bc56903ae404c15a8016802b0014061400f80de2b6c2eb8076800f001491e803500aa0194007801b23de00a42da80070cce235c2ab81ab0a722a6c8ed801529a9001e2da8035109a00b4a95824f000e476a016c6190bfa0f4442685b523de013c01a81bd005a1ccc02c80190a722a6c3f880dc805b213412686190bfa16d448586c1126d00a6007801b0c3200a41098a210cce21342fe802f005a1be443b83d50caa1ccc05891ae805f00d41279085007e1cca014c00f0036015430c91ef006a2d541e480430caa05bc15182a115361c343338019109a093c014802f15fe0cfc08394c28087003c00d8b55035e47bc01a843b209a00bc34a86d70e1a02743378583003211ec0858103125500be007801b035e00d49ec80690e1a00fc46b402380d60212007c035017e00bc03b80ef001e021c05a801900460d54053803d89f200f2007c0bf01de00bc021803100aa081c01a864300d60ba406d801900ee075c2b780f100be003c3d0808a801f0ba40eb8245056a1ce43aa87bd001e552c1579529284e230405e814b06360a7a078c1d7056a114c9bf87550f7a0abc0cd88c081df00bc03b80bf008600c42f580350042030c04280e9018e40d43aa87570f421ee400c84f91182017c03783bb2a7a171452d40dd88ea11ec09d8234817f02940624093856a0acc0494065806a007c01a801909f2017c256845300c9029604982e901ad01ee05280ca80cb015405f8077008600c403785c500ca159c0f593d906aa33643d187af0b5e) (ReplayFast.packedGroup 4 0x31401080e90eb2143402987fb0ffa1d4c3c692411e510016003801100160044848800700b201b4001800500e2003c2a7804900ba3f8a002c0670021000e00180050011002e0098019083e02ba002c00700224244002807f00d6008c00f80e300ee0ad4340801121a6003427c87fb0016015c02f805a801f001c0089091000a02a4071800f013601fc03580c70186008c02282b7003e01ec86987fb00aa1d4c018800b2069003e0088007000a038c84880a90126000c04d807f00d6007c00685010076015401880230017091427c80270035002604d8007801600bc0038091001600240188077000e00a41a78023056a1a14008806f00aa001c0eb8039026616ac22480f30c0e348400d8079009600b2004c011000e01dc84881190016006c01980150046004403783df000e003c90087a30f5a1e943a887b70e921f3c002809100f2024c01a84f9058e40dc325864500ae035c05a82930536182c00b952911820c7400440338006002e00580c480530044848807e803b00742808094804b02b428080cc8033424402b804f008e004e0278036802300140448011012200440098093005200640718033012e021c05c84fb0a06009406740338126038c17480d3016a028c05580b90082006a00cc019011100a60528012803300cc00c40138026)) (q (ReplayFast.packedGroup 2 0x4f62006c0110012015c005806f21220034030800f01da018c0288417090a05b4a4480451321003e00880030012015c015807d00d10036083801080170044004805703a6000a004c4f9000f0044022801e800700140018501003d000e01d8003000b011400840038006001400780070022424404680c701b2) (q (ReplayFast.packedGroup 1 0x4401e80d4800f14040034001800600247bc800b0022000c000806f00ca011400d806f003a0ad401280eb0106039a004c0110012015c001800d06c6) (ReplayFast.packedGroup 0 0x2ec0008011000e03240018365000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30394 : (runProg 6 (evenMask 217) (s30394,get4 s30394 0) p30394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h78 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s30394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7812,(R u1 Z4 1)⟩,⟨Z966,(R (R Z5200 u86 86) u90 90),Z966,Z966⟩,⟨(R u7 Z1987 7),(R Z5584 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6777 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4356,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5308 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z5649 u96 96),Z2194,Z2194⟩,⟨(R u57 Z3030 57),Z6903,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4562,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5379 u90 90),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5734,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3422,Z7336,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5074 u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z5825,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,Z7612,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4202 u86 86) u96 96),Z7850,(R u65 Z27 65)⟩,⟨(R u28 Z984 28),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,(R Z5601 u96 96),Z2030,Z2030⟩,⟨Z2857,Z6811,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),(R Z4426 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1215,(R Z5326 u90 90),Z1215,Z1215⟩,⟨Z2232,(R Z5670 u100 100),Z2232,Z2232⟩,⟨Z3071,Z6991,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z529 76),Z4614,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1568,(R Z5395 u90 90),Z1568,Z1568⟩,⟨Z2429,Z5757,Z2429,Z2429⟩,⟨Z3491,(R Z7442 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z781 u12 12) u14 14),(R (R Z5102 u93 93) u96 96),(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨Z1827,Z5484,Z1827,Z1827⟩,⟨Z2619,Z5846,Z2619,Z2619⟩,⟨Z3763,Z7653,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4270 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5248 u86 86) u100 100),Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R Z5617 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2877,Z6831,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z339 7),(R Z4450 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1290 28),(R (R Z5346 u90 90) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,(R Z5691 u100 100),Z2254,Z2254⟩,⟨Z3256,Z7144,Z3256,Z3256⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4646,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1689 65),(R Z5411 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z5780,Z2449,Z2449⟩,⟨Z3563,Z7498,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z5132 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5508,Z1894,Z1894⟩,⟨Z2667,Z5869,Z2667,Z2667⟩,⟨Z3808,(R Z7687 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4304 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5272 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5633 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z6860,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4488 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1390 u92 92),(R (R Z5362 u90 90) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2304 46),Z5710,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4704,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1744,(R Z5435 u96 96),Z1744,Z1744⟩,⟨(R Z2505 u128 128),Z5800,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3617,Z7561,Z3617,Z3617⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5176,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1925,(R Z5537 u93 93),Z1925,Z1925⟩,⟨Z2683,Z6756,Z2683,Z2683⟩,⟨Z3854,Z7778,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4128 u90 90),Z7823,(R u1 Z11 1)⟩,⟨Z971,(R (R Z5204 u86 86) u90 90),Z971,Z971⟩,⟨(R u7 Z1995 7),(R (R Z5589 u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,(R Z6791 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z271 u14 14),Z4368,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1174 71),(R (R Z5314 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R Z5653 u100 100),Z2209,Z2209⟩,⟨(R u57 Z3034 57),Z6950,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4578,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5383 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z5741,Z2402,Z2402⟩,⟨Z3428,(R Z7375 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R Z5078 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),Z5467,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2570,Z5830,Z2570,Z2570⟩,⟨Z3716,Z7622,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4224 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R Z5234 u86 86) u93 93),Z989,Z989⟩,⟨Z2044,(R Z5605 u96 96),Z2044,Z2044⟩,⟨Z2862,Z6815,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z327 71),(R Z4434 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u86 86),(R (R Z5330 u90 90) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2238,(R Z5675 u100 100),Z2238,Z2238⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7014 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z545,Z4620,Z545,Z545⟩,⟨Z1598,(R Z5399 u90 90),Z1598,Z1598⟩,⟨Z2433,Z5763,Z2433,Z2433⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z791 76),(R Z5117 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨Z2632,Z5850,Z2632,Z2632⟩,⟨Z3780,Z7667,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4278 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5258 u86 86),Z1046,Z1046⟩,⟨Z2083,(R Z5621 u96 96),Z2083,Z2083⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6837 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4458 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5350 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2271,(R Z5695 u100 100),Z2271,Z2271⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7172 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5415 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2453,Z5784,Z2453,Z2453⟩,⟨Z3570,Z7505,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),Z5141,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,(R (R Z5513 u93 93) u96 96),Z1900,Z1900⟩,⟨Z2671,Z6715,Z2671,Z2671⟩,⟨Z3823,Z7705,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4312 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5276 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2143 46),(R Z5637 u96 96),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2956 121),Z6865,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1395 28),(R Z5367 u90 90),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2334,Z5715,Z2334,Z2334⟩,⟨Z3375,Z7264,Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4716,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1757,(R Z5439 u96 96),Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z5810,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7566 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5181,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1951,(R Z5542 u93 93),Z1951,Z1951⟩,⟨Z2692,Z6760,Z2692,Z2692⟩,⟨Z3861,Z7783,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u96 96),(R Z7830 u116 116),(R u1 Z18 1)⟩,⟨(R u28 Z975 28),(R (R Z5209 u86 86) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2012 71),(R (R Z5593 u96 96) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2836,Z6797,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4392 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z5318 u90 90),Z1184,Z1184⟩,⟨Z2214,(R Z5660 u100 100),Z2214,Z2214⟩,⟨(R u121 Z3048 121),(R Z6969 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4586,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1555,(R Z5387 u90 90),Z1555,Z1555⟩,⟨Z2413,Z5747,Z2413,Z2413⟩,⟨Z3445,Z7392,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z5082 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5471,Z1819,Z1819⟩,⟨(R (R Z2586 u54 54) u58 58),Z5834,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3739,Z7631,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4254 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z5238 u86 86) u96 96),Z1002,Z1002⟩,⟨Z2058,(R Z5609 u96 96),Z2058,Z2058⟩,⟨Z2866,Z6820,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z331 71),(R Z4441 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5336 u90 90) u93 93),Z1235,Z1235⟩,⟨Z2242,(R Z5681 u100 100),Z2242,Z2242⟩,⟨Z3231,(R Z7029 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z577 76),Z4630,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5403 u90 90),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2438,Z5767,Z2438,Z2438⟩,⟨Z3521,Z7469,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z802 76),(R Z5121 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1835,Z5492,Z1835,Z1835⟩,⟨Z2638,Z5855,Z2638,Z2638⟩,⟨Z3786,Z7672,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5262 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2112 121),(R Z5625 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6850,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4464 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R (R Z5354 u90 90) u100 100),Z1358,Z1358⟩,⟨(R u76 Z2278 76),(R Z5700 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3324,Z7220,Z3324,Z3324⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨(R u65 Z1704 65),(R Z5423 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z5788,Z2485,Z2485⟩,⟨Z3589,Z7518,Z3589,Z3589⟩⟩,⟨⟨Z875,Z5155,Z875,Z875⟩,⟨Z1911,(R (R Z5518 u93 93) u96 96),Z1911,Z1911⟩,⟨Z2675,Z6725,Z2675,Z2675⟩,⟨Z3828,Z7717,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R Z4319 u96 96),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5286 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5641 u96 96),Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z6869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4516,Z436,Z436⟩,⟨(R u28 Z1401 28),(R Z5371 u90 90),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5722,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3385,Z7273,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4730,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u100 100),(R Z5444 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2522 57),Z5815,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3654,Z7577,Z3654,Z3654⟩⟩,⟨⟨Z942,Z5190,Z942,Z942⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5556 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6766,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,Z7793,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4184,Z7839,(R u65 Z22 65)⟩,⟨(R u28 Z979 28),(R Z5213 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2019 71),(R (R Z5597 u96 96) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,Z6806,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R Z5322 u90 90),Z1197,Z1197⟩,⟨Z2222,(R Z5665 u100 100),Z2222,Z2222⟩,⟨(R u121 Z3058 121),Z6978,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4596,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1563,(R Z5391 u90 90),Z1563,Z1563⟩,⟨Z2424,Z5751,Z2424,Z2424⟩,⟨Z3470,Z7436,Z3470,Z3470⟩⟩,⟨⟨Z768,(R Z5086 u90 90),Z768,Z768⟩,⟨Z1823,Z5478,Z1823,Z1823⟩,⟨(R (R Z2610 u116 116) u122 122),Z5841,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3754,Z7637,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4262 u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1019 u116 116),(R (R Z5242 u86 86) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2071,(R Z5613 u96 96),Z2071,Z2071⟩,⟨Z2873,Z6826,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z335 7),(R Z4445 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R (R Z5342 u90 90) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,(R Z5685 u100 100),Z2247,Z2247⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7036 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),Z4638,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1612 28),(R Z5407 u90 90),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2443,Z5772,Z2443,Z2443⟩,⟨Z3530,(R Z7484 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z823 1),(R Z5125 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,Z5502,Z1839,Z1839⟩,⟨(R Z2662 u116 116),Z5862,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3801,Z7681,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5268 u86 86),Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z5629 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z6855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,(R Z4476 u100 100),Z386,Z386⟩,⟨Z1384,(R (R Z5358 u90 90) u100 100),Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z5704 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3335,Z7227,Z3335,Z3335⟩⟩,⟨⟨Z638,Z4688,Z638,Z638⟩,⟨Z1724,(R (R Z5431 u96 96) u100 100),Z1724,Z1724⟩,⟨(R (R Z2501 u110 110) u128 128),Z5792,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3595,Z7538,Z3595,Z3595⟩⟩,⟨⟨Z883,Z5163,Z883,Z883⟩,⟨Z1921,(R (R Z5526 u93 93) u100 100),Z1921,Z1921⟩,⟨Z2679,Z6748,Z2679,Z2679⟩,⟨Z3835,Z7769,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5298 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),(R Z5645 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4546,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u28 Z1409 28),(R Z5375 u90 90),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5728,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3412,Z7287,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R Z5062 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5452 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z5819,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩,⟨⟨Z948,(R (R (R Z5196 u86 86) u90 90) u100 100),Z948,Z948⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5575 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2758,Z6772,Z2758,Z2758⟩,⟨Z3881,Z7800,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7813 u116 116),(R u1 Z5 1)⟩,⟨Z968,(R (R Z5201 u86 86) u90 90),Z968,Z968⟩,⟨(R u7 Z1990 7),(R Z5586 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6785,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5310 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z5650 u96 96),Z2198,Z2198⟩,⟨(R u57 Z3031 57),Z6905,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4564,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5735,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3424,Z7363,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u90 90) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z5826,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4204 u86 86) u96 96),(R Z7851 u116 116),(R u65 Z28 65)⟩,⟨Z986,(R (R Z5224 u86 86) u93 93),Z986,Z986⟩,⟨Z2036,(R Z5602 u96 96),Z2036,Z2036⟩,⟨Z2858,Z6812,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),(R Z4428 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1227,(R (R (R Z5327 u90 90) u93 93) u96 96),Z1227,Z1227⟩,⟨Z2233,(R Z5671 u100 100),Z2233,Z2233⟩,⟨(R u28 Z3080 28),Z7005,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z531,Z4615,Z531,Z531⟩,⟨Z1569,(R Z5396 u90 90),Z1569,Z1569⟩,⟨Z2430,Z5758,Z2430,Z2430⟩,⟨Z3498,Z7443,Z3498,Z3498⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R Z5113 u93 93),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1828,Z5485,Z1828,Z1828⟩,⟨Z2620,Z5847,Z2620,Z2620⟩,⟨Z3775,Z7654,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4272 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R (R Z5249 u86 86) u100 100),Z1025,Z1025⟩,⟨(R Z2079 u100 100),(R Z5618 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2878,Z6832,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),(R Z4452 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1291 28),(R (R Z5347 u90 90) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2256,(R Z5692 u100 100),Z2256,Z2256⟩,⟨Z3257,Z7153,Z3257,Z3257⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4648,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5412 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2450,Z5781,Z2450,Z2450⟩,⟨Z3564,(R Z7499 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R Z5133 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1897,Z1897⟩,⟨Z2668,Z5871,Z2668,Z2668⟩,⟨Z3809,Z7697,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4306 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5273 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2131,(R Z5634 u96 96),Z2131,Z2131⟩,⟨(R u57 Z2947 57),(R Z6861 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4492 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R Z5363 u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4706,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1746,(R Z5436 u96 96),Z1746,Z1746⟩,⟨(R (R Z2506 u110 110) u128 128),Z5805,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3619,(R Z7562 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5177,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1931,(R Z5538 u93 93),Z1931,Z1931⟩,⟨Z2684,Z6757,Z2684,Z2684⟩,⟨Z3858,Z7779,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4132,(R Z7825 u116 116),(R u1 Z14 1)⟩,⟨(R u28 Z972 28),(R (R Z5206 u86 86) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),(R (R Z5590 u96 96) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4370 u93 93) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1175 71),(R (R Z5315 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z5655 u100 100),Z2210,Z2210⟩,⟨(R u121 Z3045 121),Z6952,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4580,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5384 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5744,Z2404,Z2404⟩,⟨Z3430,Z7378,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z5079 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u100 100),Z5468,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5831,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,Z7627,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4246 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z990 28),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2047,(R Z5606 u96 96),Z2047,Z2047⟩,⟨Z2863,(R Z6816 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),(R Z4436 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5333 u90 90) u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2239,(R Z5676 u100 100),Z2239,Z2239⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7015,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4624,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5400 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2434,Z5764,Z2434,Z2434⟩,⟨Z3505,Z7461,Z3505,Z3505⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z5118 u96 96),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1832,Z5489,Z1832,Z1832⟩,⟨Z2634,Z5851,Z2634,Z2634⟩,⟨Z3782,Z7668,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4280 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R Z5259 u86 86),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5622 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6838,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4460 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1346 28),(R (R Z5351 u90 90) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2272 76),(R Z5696 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7200 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z615,Z4665,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z5416 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3581,Z7508,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z856 65),Z5146,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R (R Z5514 u93 93) u96 96),Z1902,Z1902⟩,⟨Z2672,Z6718,Z2672,Z2672⟩,⟨Z3824,Z7707,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4316 u93 93),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1139 7),(R Z5277 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2154 46),(R Z5638 u96 96),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4508 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1396 28),(R Z5368 u90 90),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2336,Z5716,Z2336,Z2336⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4720,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1758,(R Z5440 u96 96),Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z5811,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,Z7571,Z3645,Z3645⟩⟩,⟨⟨Z917,Z5184,Z917,Z917⟩,⟨Z1954,(R Z5548 u93 93),Z1954,Z1954⟩,⟨Z2719,Z6761,Z2719,Z2719⟩,⟨Z3862,(R Z7789 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,Z7831,(R u65 Z19 65)⟩,⟨Z976,(R (R Z5210 u86 86) u100 100),Z976,Z976⟩,⟨(R u71 Z2013 71),(R (R Z5594 u96 96) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,Z6799,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4404 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1186,(R Z5319 u90 90),Z1186,Z1186⟩,⟨Z2216,(R Z5661 u100 100),Z2216,Z2216⟩,⟨(R u121 Z3055 121),Z6971,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4590,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1556,(R Z5388 u90 90),Z1556,Z1556⟩,⟨Z2418,Z5748,Z2418,Z2418⟩,⟨Z3446,(R Z7421 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z5083 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z5472,Z1820,Z1820⟩,⟨Z2596,Z5835,Z2596,Z2596⟩,⟨Z3743,(R Z7632 u116 116),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4256 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R (R Z5239 u86 86) u96 96),Z1008,Z1008⟩,⟨Z2059,(R Z5610 u96 96),Z2059,Z2059⟩,⟨Z2868,Z6822,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),(R Z4442 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z5338 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z5682 u100 100),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z7031,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4632,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1604 u96 96),(R Z5404 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2439,Z5769,Z2439,Z2439⟩,⟨Z3522,(R Z7472 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z5122 u96 96),Z811,Z811⟩,⟨Z1836,Z5493,Z1836,Z1836⟩,⟨Z2639,Z5857,Z2639,Z2639⟩,⟨Z3787,Z7678,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5263 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),(R Z5626 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6851,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4466 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5355 u90 90) u100 100),Z1378,Z1378⟩,⟨Z2280,(R Z5701 u100 100),Z2280,Z2280⟩,⟨Z3325,Z7221,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z626 78),Z4672,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1706,(R Z5424 u93 93),Z1706,Z1706⟩,⟨Z2487,Z5789,Z2487,Z2487⟩,⟨Z3591,(R Z7520 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z877,Z5156,Z877,Z877⟩,⟨Z1914,(R (R Z5519 u93 93) u96 96),Z1914,Z1914⟩,⟨Z2676,Z6728,Z2676,Z2676⟩,⟨Z3829,Z7726,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4320 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5290 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R Z5642 u96 96),Z2177,Z2177⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6871,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4524,Z440,Z440⟩,⟨(R u28 Z1403 28),(R Z5372 u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5723,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4732,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u100 100),(R Z5445 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),Z5816,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z7581,Z3656,Z3656⟩⟩,⟨⟨Z943,Z5192,Z943,Z943⟩,⟨(R Z1973 u118 118),(R Z5557 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6767,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,Z7795,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4188,(R Z7844 u116 116),(R u65 Z23 65)⟩,⟨Z980,(R Z5215 u86 86),Z980,Z980⟩,⟨(R u71 Z2021 71),(R Z5598 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z6807,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),(R Z4420 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,(R Z5323 u90 90),Z1198,Z1198⟩,⟨Z2226,(R Z5667 u100 100),Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z6983,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4600,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1564,(R Z5392 u90 90),Z1564,Z1564⟩,⟨Z2425,Z5752,Z2425,Z2425⟩,⟨Z3471,Z7437,Z3471,Z3471⟩⟩,⟨⟨Z778,(R Z5087 u90 90),Z778,Z778⟩,⟨Z1824,Z5479,Z1824,Z1824⟩,⟨(R (R Z2611 u118 118) u122 122),Z5843,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3756,Z7639,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4264 u90 90) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5245 u86 86) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2072,(R Z5614 u96 96),Z2072,Z2072⟩,⟨Z2874,(R Z6827 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),(R Z4446 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5343 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z5686 u100 100),Z2248,Z2248⟩,⟨(R Z3237 u61 61),Z7092,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4640,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1623 28),(R Z5408 u90 90),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2444,Z5773,Z2444,Z2444⟩,⟨Z3531,(R Z7488 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z5126 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨(R Z2663 u116 116),Z5864,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,Z7682,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4298 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5269 u86 86),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z5630 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4478 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5359 u90 90) u100 100),Z1386,Z1386⟩,⟨(R Z2289 u100 100),(R Z5705 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3341,Z7229,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u93 93),Z4696,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,(R Z5432 u96 96),Z1726,Z1726⟩,⟨(R Z2502 u110 110),Z5793,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3596,Z7547,Z3596,Z3596⟩⟩,⟨⟨Z885,Z5165,Z885,Z885⟩,⟨Z1922,(R (R Z5529 u93 93) u100 100),Z1922,Z1922⟩,⟨Z2680,Z6751,Z2680,Z2680⟩,⟨Z3837,Z7771,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5301 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5646 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),(R Z6879 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4548,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1412 28),(R Z5376 u90 90),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5729,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3413,Z7323,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,Z5454,Z1770,Z1770⟩,⟨(R u121 Z2544 121),Z5820,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3666,Z7602,Z3666,Z3666⟩⟩,⟨⟨Z952,(R (R Z5197 u86 86) u90 90),Z952,Z952⟩,⟨Z1977,(R Z5579 u93 93),Z1977,Z1977⟩,⟨Z2761,Z6773,Z2761,Z2761⟩,⟨Z3882,(R Z7801 u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3966,Z7816,(R u1 Z6 1)⟩,⟨Z969,(R (R Z5202 u86 86) u90 90),Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6786,Z2825,Z2825⟩⟩,⟨⟨(R Z268 u14 14),Z4364,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1171 71),(R Z5312 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R Z5651 u96 96),Z2204,Z2204⟩,⟨(R u57 Z3032 57),Z6906,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4568,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5381 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5736,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3425,Z7370,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5076 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,Z5465,Z1805,Z1805⟩,⟨Z2556,Z5827,Z2556,Z2556⟩,⟨Z3708,Z7615,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4210 u86 86),(R Z7852 u116 116),(R u65 Z29 65)⟩,⟨(R u28 Z987 28),(R (R Z5225 u86 86) u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2041,(R Z5603 u96 96),Z2041,Z2041⟩,⟨Z2859,Z6813,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z325 71),(R Z4430 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2236,(R Z5672 u100 100),Z2236,Z2236⟩,⟨(R (R Z3092 u58 58) u64 64),Z7009,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4616,Z535,Z535⟩,⟨Z1574,(R Z5397 u90 90),Z1574,Z1574⟩,⟨Z2431,Z5759,Z2431,Z2431⟩,⟨Z3500,Z7453,Z3500,Z3500⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R (R Z5115 u96 96) u100 100),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1829,Z5486,Z1829,Z1829⟩,⟨Z2623,Z5848,Z2623,Z2623⟩,⟨Z3776,Z7656,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4274 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R (R Z5251 u86 86) u100 100),Z1032,Z1032⟩,⟨(R Z2081 u100 100),(R Z5619 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6833,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4454 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),(R (R Z5348 u90 90) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2259,(R Z5693 u100 100),Z2259,Z2259⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7156 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4652,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5413 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z5782,Z2451,Z2451⟩,⟨Z3566,Z7503,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z5135 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R (R Z5510 u93 93) u96 96),Z1898,Z1898⟩,⟨Z2669,Z5872,Z2669,Z2669⟩,⟨Z3818,Z7701,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z164,(R Z4308 u90 90),Z164,Z164⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5274 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,(R Z5635 u96 96),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6863,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4496 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),(R Z5365 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2321 u61 61),Z5713,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4708,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1755,(R Z5437 u96 96),Z1755,Z1755⟩,⟨Z2507,Z5808,Z2507,Z2507⟩,⟨Z3620,Z7563,Z3620,Z3620⟩⟩,⟨⟨(R Z914 u90 90),Z5178,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u46 Z1942 46),(R Z5540 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2685,Z6758,Z2685,Z2685⟩,⟨Z3859,(R Z7780 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4136 u93 93),Z7827,(R u1 Z15 1)⟩,⟨Z973,(R (R Z5207 u86 86) u90 90),Z973,Z973⟩,⟨(R u71 Z2007 71),(R (R Z5591 u96 96) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2830,Z6794,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4372 u93 93) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1177,(R Z5316 u90 90),Z1177,Z1177⟩,⟨Z2212,(R Z5656 u100 100),Z2212,Z2212⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1553,(R Z5385 u90 90),Z1553,Z1553⟩,⟨Z2407,Z5745,Z2407,Z2407⟩,⟨Z3441,(R Z7381 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z5080 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u100 100),Z5469,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5832,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,(R Z7628 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4248 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z997,(R (R Z5236 u86 86) u96 96),Z997,Z997⟩,⟨Z2049,(R Z5607 u96 96),Z2049,Z2049⟩,⟨Z2864,Z6817,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),(R Z4438 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1233 u96 96),(R (R Z5334 u90 90) u93 93),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2240,(R Z5678 u100 100),Z2240,Z2240⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7017,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4626,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5401 u90 90),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2435,Z5765,Z2435,Z2435⟩,⟨Z3506,Z7463,Z3506,Z3506⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5119 u96 96),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1833,Z5490,Z1833,Z1833⟩,⟨Z2635,Z5852,Z2635,Z2635⟩,⟨Z3783,Z7669,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,(R Z4282 u90 90),Z87,Z87⟩,⟨Z1062,(R Z5260 u86 86),Z1062,Z1062⟩,⟨(R u57 Z2089 57),(R Z5623 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z6848,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),(R Z4461 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1347 28),(R (R Z5352 u90 90) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2274,(R Z5698 u100 100),Z2274,Z2274⟩,⟨(R Z3263 u125 125),Z7203,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z620 u14 14),Z4666,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5417 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2469 46),Z5786,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3583,Z7513,Z3583,Z3583⟩⟩,⟨⟨Z859,Z5152,Z859,Z859⟩,⟨Z1903,(R (R Z5515 u93 93) u96 96),Z1903,Z1903⟩,⟨Z2673,Z6722,Z2673,Z2673⟩,⟨Z3826,Z7713,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4317 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1141 7),(R Z5283 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z5639 u96 96),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2961 121),(R Z6867 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4510 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1398 28),(R Z5369 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2339,Z5717,Z2339,Z2339⟩,⟨Z3382,Z7267,Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4722,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1759 u100 100),(R Z5441 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2516 57),Z5812,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z7572,Z3649,Z3649⟩⟩,⟨⟨Z938,Z5185,Z938,Z938⟩,⟨Z1957,(R Z5549 u93 93),Z1957,Z1957⟩,⟨Z2735,(R Z6762 u116 116),Z2735,Z2735⟩,⟨Z3863,Z7791,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R Z7832 u116 116),(R u65 Z20 65)⟩,⟨Z977,(R Z5211 u86 86),Z977,Z977⟩,⟨(R u71 Z2016 71),(R (R Z5595 u96 96) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,(R Z6804 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),(R Z4408 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R Z5320 u90 90),Z1193,Z1193⟩,⟨Z2220,(R Z5663 u100 100),Z2220,Z2220⟩,⟨(R u121 Z3056 121),Z6973,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4592,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1557,(R Z5389 u90 90),Z1557,Z1557⟩,⟨Z2420,Z5749,Z2420,Z2420⟩,⟨Z3449,Z7423,Z3449,Z3449⟩⟩,⟨⟨Z754,(R Z5084 u90 90),Z754,Z754⟩,⟨Z1821,Z5473,Z1821,Z1821⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5836,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3752,Z7634,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4258 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),(R (R Z5240 u86 86) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2064,(R Z5611 u96 96),Z2064,Z2064⟩,⟨Z2869,Z6823,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z333 71),(R Z4443 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R Z5683 u100 100),Z2244,Z2244⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7032 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4634,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1605 u93 93),(R Z5405 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2440,Z5770,Z2440,Z2440⟩,⟨Z3527,Z7473,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z5123 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨(R Z2660 u116 116),Z5858,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7679,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5266 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5627 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6852,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4468 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5356 u90 90) u100 100),Z1379,Z1379⟩,⟨(R u76 Z2281 76),(R Z5702 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3326,(R Z7225 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z629 78),Z4676,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨Z2489,Z5790,Z2489,Z2489⟩,⟨Z3593,Z7521,Z3593,Z3593⟩⟩,⟨⟨Z879,Z5157,Z879,Z879⟩,⟨Z1919,(R (R Z5522 u93 93) u100 100),Z1919,Z1919⟩,⟨Z2677,Z6731,Z2677,Z2677⟩,⟨Z3830,(R Z7728 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5293 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5643 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3018,Z6874,Z3018,Z3018⟩⟩,⟨⟨Z450,Z4528,Z450,Z450⟩,⟨(R u28 Z1405 28),(R Z5373 u90 90),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5725,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3388,(R Z7276 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5057 u86 86) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R Z5446 u100 100),Z1763,Z1763⟩,⟨(R u121 Z2538 121),Z5817,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,(R Z7586 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z945,(R (R Z5193 u86 86) u90 90),Z945,Z945⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5564 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6770,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4192 u86 86) u90 90),Z7847,(R u65 Z24 65)⟩,⟨Z982,(R Z5220 u86 86),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5599 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z6809,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4422 u96 96) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,(R Z5324 u90 90),Z1200,Z1200⟩,⟨Z2228,(R Z5668 u100 100),Z2228,Z2228⟩,⟨(R u121 Z3060 121),Z6985,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4610,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1565,(R Z5393 u90 90),Z1565,Z1565⟩,⟨Z2427,Z5753,Z2427,Z2427⟩,⟨Z3475,Z7440,Z3475,Z3475⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5089 u96 96),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1825,Z5481,Z1825,Z1825⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5844,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3757,Z7640,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4266 u90 90) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5246 u86 86) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2076,(R Z5615 u96 96),Z2076,Z2076⟩,⟨Z2875,Z6828,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z337 7),(R Z4447 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5344 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z5688 u100 100),Z2250,Z2250⟩,⟨Z3254,Z7111,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z590 76),Z4642,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5409 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2446,Z5777,Z2446,Z2446⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z5128 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5505,Z1879,Z1879⟩,⟨(R Z2664 u116 116),Z5866,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3805,(R Z7683 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5270 u86 86),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z5631 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z6858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4480 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),(R (R Z5360 u90 90) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,(R Z5707 u100 100),Z2295,Z2295⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z679 78),Z4700,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1729,(R Z5433 u96 96),Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u128 128),Z5794,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3611,(R Z7550 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z894,Z5170,Z894,Z894⟩,⟨Z1923,(R (R Z5530 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2681,Z6752,Z2681,Z2681⟩,⟨Z3839,(R Z7774 u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4342,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5302 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5647 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z4554,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5377 u90 90),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5730,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R Z5071 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7603 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z958,(R (R Z5198 u86 86) u90 90),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5580 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6774,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3883,Z7808,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4126 u90 90),Z7822,(R u1 Z7 1)⟩,⟨Z970,(R (R Z5203 u86 86) u90 90),Z970,Z970⟩,⟨(R u7 Z1993 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6788,Z2826,Z2826⟩⟩,⟨⟨(R Z269 u14 14),Z4366,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1172 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z5652 u96 96),Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4572,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5382 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z5737,Z2401,Z2401⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z5077 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u100 100),Z5466,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2560,Z5829,Z2560,Z2560⟩,⟨Z3713,(R Z7616 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4212 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z988 28),(R (R Z5233 u86 86) u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2042,(R Z5604 u96 96),Z2042,Z2042⟩,⟨Z2860,Z6814,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z326 71),(R Z4432 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5329 u90 90) u93 93),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2237,(R Z5673 u100 100),Z2237,Z2237⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7011,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z538,Z4618,Z538,Z538⟩,⟨Z1597,(R Z5398 u90 90),Z1597,Z1597⟩,⟨Z2432,Z5761,Z2432,Z2432⟩,⟨Z3501,Z7457,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z788 78),(R Z5116 u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1830,Z5487,Z1830,Z1830⟩,⟨Z2629,Z5849,Z2629,Z2629⟩,⟨Z3778,Z7659,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4276 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z5256 u86 86) u100 100),Z1038,Z1038⟩,⟨(R Z2082 u100 100),(R Z5620 u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6834,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4456 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5349 u90 90) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,(R Z5694 u100 100),Z2269,Z2269⟩,⟨(R (R Z3259 u125 125) u128 128),Z7167,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4654,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1695 65),(R Z5414 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2452,Z5783,Z2452,Z2452⟩,⟨Z3568,Z7504,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R Z5136 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R (R Z5511 u93 93) u96 96),Z1899,Z1899⟩,⟨Z2670,Z6714,Z2670,Z2670⟩,⟨Z3821,Z7702,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4310 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1129,(R Z5275 u86 86),Z1129,Z1129⟩,⟨(R u46 Z2141 46),(R Z5636 u96 96),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2955 121),Z6864,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4504 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5366 u90 90),Z1393,Z1393⟩,⟨Z2332,Z5714,Z2332,Z2332⟩,⟨Z3373,(R Z7263 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z689 78),Z4714,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1756,(R Z5438 u96 96),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z5809,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7564 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5180,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1947 u54 54),(R Z5541 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2686,Z6759,Z2686,Z2686⟩,⟨Z3860,Z7781,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u96 96),(R Z7828 u116 116),(R u1 Z16 1)⟩,⟨Z974,(R (R Z5208 u86 86) u93 93),Z974,Z974⟩,⟨(R u71 Z2010 71),(R (R Z5592 u96 96) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,Z6795,Z2833,Z2833⟩⟩,⟨⟨(R Z296 u86 86),(R Z4390 u93 93),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨Z2213,(R Z5658 u100 100),Z2213,Z2213⟩,⟨(R u121 Z3047 121),Z6963,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4584,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R Z5386 u90 90),Z1554,Z1554⟩,⟨Z2409,Z5746,Z2409,Z2409⟩,⟨Z3443,(R Z7390 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z5081 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,Z5470,Z1817,Z1817⟩,⟨(R (R Z2585 u54 54) u58 58),Z5833,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,(R Z7630 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R (R Z5237 u86 86) u96 96),Z999,Z999⟩,⟨Z2054,(R Z5608 u96 96),Z2054,Z2054⟩,⟨Z2865,Z6818,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z330 71),(R Z4440 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5335 u90 90) u93 93),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2241,(R Z5680 u100 100),Z2241,Z2241⟩,⟨Z3211,(R Z7020 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z576 76),Z4628,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5402 u90 90),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2437,Z5766,Z2437,Z2437⟩,⟨Z3517,(R Z7466 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z799 78),(R Z5120 u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1834,Z5491,Z1834,Z1834⟩,⟨Z2637,Z5854,Z2637,Z2637⟩,⟨Z3784,(R Z7671 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5261 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2095 57),(R Z5624 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6849,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4462 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1349 28),(R (R Z5353 u90 90) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2275 76),(R Z5699 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨(R Z621 u14 14),Z4667,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5421 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z5787,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3586,Z7515,Z3586,Z3586⟩⟩,⟨⟨Z864,Z5154,Z864,Z864⟩,⟨Z1905,(R (R Z5516 u93 93) u96 96),Z1905,Z1905⟩,⟨Z2674,Z6724,Z2674,Z2674⟩,⟨Z3827,Z7714,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4318 u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1143 7),(R Z5285 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5640 u96 96),Z2164,Z2164⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4512 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1399 28),(R Z5370 u90 90),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5718,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3384,(R Z7270 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨(R Z1760 u100 100),(R Z5442 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z5814,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7573,Z3651,Z3651⟩⟩,⟨⟨Z940,Z5188,Z940,Z940⟩,⟨Z1963,(R Z5551 u93 93),Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z6765,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R Z7792 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4162,Z7837,(R u65 Z21 65)⟩,⟨(R u28 Z978 28),(R Z5212 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),(R (R Z5596 u96 96) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,Z6805,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),(R Z4414 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,(R Z5321 u90 90),Z1195,Z1195⟩,⟨Z2221,(R Z5664 u100 100),Z2221,Z2221⟩,⟨(R u121 Z3057 121),Z6975,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨Z1560,(R Z5390 u90 90),Z1560,Z1560⟩,⟨Z2423,Z5750,Z2423,Z2423⟩,⟨Z3469,Z7429,Z3469,Z3469⟩⟩,⟨⟨Z758,(R Z5085 u90 90),Z758,Z758⟩,⟨Z1822,Z5476,Z1822,Z1822⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5837,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3753,Z7636,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4260 u90 90) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5241 u86 86) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2070,(R Z5612 u96 96),Z2070,Z2070⟩,⟨Z2872,Z6824,Z2872,Z2872⟩⟩,⟨⟨Z334,(R Z4444 u96 96),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5341 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5684 u100 100),Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),Z7033,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4636,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1611 28),(R Z5406 u90 90),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2441,Z5771,Z2441,Z2441⟩,⟨Z3528,(R Z7481 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),(R Z5124 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z5501,Z1838,Z1838⟩,⟨(R Z2661 u116 116),Z5860,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,(R Z7680 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5267 u86 86),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5628 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6854 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4472 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R (R Z5357 u90 90) u100 100),Z1381,Z1381⟩,⟨(R u76 Z2284 76),(R Z5703 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3328,Z7226,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z632 78),Z4686,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1723,(R Z5429 u93 93),Z1723,Z1723⟩,⟨Z2498,Z5791,Z2498,Z2498⟩,⟨Z3594,Z7535,Z3594,Z3594⟩⟩,⟨⟨Z882,Z5160,Z882,Z882⟩,⟨Z1920,(R (R Z5525 u93 93) u100 100),Z1920,Z1920⟩,⟨Z2678,Z6741,Z2678,Z2678⟩,⟨Z3833,(R Z7732 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4330,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5296 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5644 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),(R Z6876 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,Z4536,Z460,Z460⟩,⟨(R u28 Z1407 28),(R Z5374 u90 90),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2347 u125 125),Z5727,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z7285 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5060 u86 86) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),(R Z5451 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2541 121),Z5818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩,⟨⟨Z947,(R (R (R Z5195 u86 86) u90 90) u96 96),Z947,Z947⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5570 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2757,Z6771,Z2757,Z2757⟩,⟨Z3880,Z7799,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4196 u86 86),(R Z7849 u116 116),(R u65 Z26 65)⟩,⟨Z983,(R Z5221 u86 86),Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z5600 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2856,Z6810,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4424 u96 96) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1207,(R Z5325 u90 90),Z1207,Z1207⟩,⟨Z2230,(R Z5669 u100 100),Z2230,Z2230⟩,⟨Z3069,Z6988,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z525 76),Z4612,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1566,(R Z5394 u90 90),Z1566,Z1566⟩,⟨Z2428,Z5754,Z2428,Z2428⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5100,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1826,Z5483,Z1826,Z1826⟩,⟨Z2613,Z5845,Z2613,Z2613⟩,⟨Z3762,Z7642,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4268 u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5247 u86 86) u100 100),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2077 u100 100),(R Z5616 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2876,Z6830,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z338 7),(R Z4448 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5345 u90 90) u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,(R Z5690 u100 100),Z2253,Z2253⟩,⟨Z3255,Z7113,Z3255,Z3255⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4644,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1672 1),(R Z5410 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2448,Z5779,Z2448,Z2448⟩,⟨Z3545,Z7494,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R Z5129 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5506,Z1893,Z1893⟩,⟨Z2665,Z5868,Z2665,Z2665⟩,⟨Z3806,Z7684,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u90 90),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5271 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5632 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4486 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),(R (R Z5361 u90 90) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2299 46),Z5709,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3353,Z7233,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z680 78),Z4702,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1743,(R Z5434 u96 96),Z1743,Z1743⟩,⟨(R (R Z2504 u110 110) u128 128),Z5795,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3613,(R Z7559 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z906,Z5171,Z906,Z906⟩,⟨Z1924,(R Z5534 u93 93),Z1924,Z1924⟩,⟨Z2682,Z6755,Z2682,Z2682⟩,⟨Z3840,Z7777,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4352,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5305 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z5648 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3029 57),(R Z6883 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z4556,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5378 u90 90),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5731,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3418,Z7334,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z723 7),(R Z5073 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5457,Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z5822,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7609,Z3670,Z3670⟩⟩,⟨⟨Z964,(R (R Z5199 u86 86) u90 90),Z964,Z964⟩,⟨(R u7 Z1984 7),(R Z5582 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6776,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3884,(R Z7810 u116 116),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30394 ok30394)
