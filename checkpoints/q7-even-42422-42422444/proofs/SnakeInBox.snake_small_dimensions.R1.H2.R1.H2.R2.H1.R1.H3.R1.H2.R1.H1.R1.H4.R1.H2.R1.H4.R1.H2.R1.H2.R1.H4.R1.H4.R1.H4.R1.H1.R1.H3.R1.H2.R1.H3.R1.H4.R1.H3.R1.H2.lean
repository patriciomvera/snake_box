import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s18458 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123153356161064) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 7305586267904576503816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8120901719) (lf 792724799788285990) (lf 8120901719) (lf 8120901719)) (lf 9060401163)) (node (node (lf 1400971) (lf 105559961894966) (lf 1400971) (lf 1400971)) (node (lf 11437260579666835947542) (lf 6493929530858903093260) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7181492323) (lf 102263641784378)) (node (node (lf 10134634630) (lf 900825486644019264) (lf 10134634630) (lf 10134634630)) (node (lf 8412670172896167502018) (lf 7305658332095684329492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040845503) (lf 123154362990688)) (node (node (lf 53330676293661) (lf 8634058127770183745620) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707800064226900869260) (lf 720660608680460314) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293509) (lf 1026906485001322524))) (node (node (node (lf 1597579) (lf 8264979109117012951084) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 6272640657369000624136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558295504352788506) (lf 828755795830571050) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 9060139048)) (node (node (lf 81605370723245044590002182) (lf 123151745466422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 6789122472035066576908) (lf 32439015923739) (lf 32439015923739)) (lf 1867976) (lf 105562176946240)) (node (node (lf 5972860937) (lf 1053947873035206720) (lf 5972860937) (lf 5972860937)) (node (lf 1646665) (lf 8191246162823429537812) (lf 1646665) (lf 1646665)) (lf 3178765) (lf 954848888546983964)) (node (node (lf 11476967587) (lf 123152148201558) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 7453277323980437848090) (lf 16040714439) (lf 16040714439)) (lf 3359063) (lf 116553870131240))) (node (node (node (lf 10000375941) (lf 8634031084182186917932) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 882780299661443080) (lf 12819243183) (lf 12819243183)) (node (lf 14832804045) (lf 882806687940509752) (lf 14832804045) (lf 14832804045)) (lf 9329115176)) (node (node (lf 5435957257) (lf 128650914381878) (lf 5435957257) (lf 5435957257)) (node (lf 12819325103) (lf 765688908372852748) (lf 12819325103) (lf 12819325103)) (lf 15906726061) (lf 1026932874287022156)) (node (node (lf 1286173) (lf 954873077937373256) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 720658409657204758) (lf 13490495625) (lf 13490495625)) (lf 3522845) (lf 837755298369716252)) (node (node (lf 30239724216359) (lf 1026943867188707424) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399313) (lf 6494001601647080685604) (lf 14027399313) (lf 14027399313)) (lf 3457381) (lf 105558888153128))) (node (node (node (lf 4899020805) (lf 94566053888044) (lf 4899020805) (lf 4899020805)) (node (lf 106114751766673) (lf 6272559594774731063308) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288977) (lf 8191291226307494019142) (lf 6510288977) (lf 6510288977)) (lf 105562176487478)) (node (node (lf 10134659219) (lf 1026922976333447226) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 6272568606372032331796) (lf 13624713411) (lf 13624713411)) (lf 1958097) (lf 9060532310)) (node (node (lf 121506572181645) (lf 981896877006602316) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478226456714) (lf 828744800714293270) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3211569) (lf 8412670146501176623132)) (node (node (lf 31338833158153) (lf 7453115184498247565320) (lf 31338833158153) (lf 31338833158153)) (node (lf 120960574849172) (lf 828752497295687716) (lf 120960574849172) (lf 120960574849172)) (lf 3473779) (lf 1008922871206674472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974825000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 6272586614173472079880) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865737) (lf 828753596807315494) (lf 66526426865737) (lf 66526426865737)) (lf 837755301926486044)) (node (node (lf 42334217707533) (lf 109959216431158) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543159) (lf 675616915825278988) (lf 4362543159) (lf 4362543159)) (lf 195719848542276) (lf 1026922978950807610)) (node (node (lf 1543675913) (lf 8633995066380284166208) (lf 1543675913) (lf 1543675913)) (node (lf 8412670172895966150788) (lf 7231916391796985692180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 794689) (lf 1053967666459263076)) (node (node (lf 123708011454609) (lf 8634085149367948017748) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465223) (lf 7010501423015074758682) (lf 5436465223) (lf 5436465223)) (lf 3260743) (lf 837764092583575592))) (node (node (node (lf 7158066364012550996100) (lf 8412580083304722071596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 747672310840082440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245001371) (lf 909820589123387434) (lf 122610245001371) (lf 122610245001371)) (lf 109960223064104)) (node (node (lf 1695889) (lf 1008926169741606966) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 7010501415318493364236) (lf 105015911211163) (lf 105015911211163)) (lf 1630363545429098570) (lf 109960223178824)) (node (node (lf 5973155873) (lf 981890279936835648) (lf 5973155873) (lf 5973155873)) (node (lf 48933703852103) (lf 999880487445659668) (lf 48933703852103) (lf 48933703852103)) (lf 3162383) (lf 85769960357916)) (node (node (lf 24741763391493) (lf 1053967664244621398) (lf 24741763391493) (lf 24741763391493)) (node (lf 12396576851988690042896) (lf 7674674281662374150170) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3359067) (lf 125351036895272))) (node (node (node (lf 13221666949) (lf 1026915279752052780) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 8191246156226359771144) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 909828285704781880) (lf 1826911) (lf 1826911)) (lf 918828891312324652)) (node (node (lf 10805715085) (lf 8633941019886220738618) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389089) (lf 792710506137124876) (lf 106115691389089) (lf 106115691389089)) (lf 15906676941) (lf 112159515148364)) (node (node (lf 18143888187405) (lf 109959216545864) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829174317131) (lf 6789140491931134230550) (lf 58829174317131) (lf 58829174317131)) (lf 3162407) (lf 864776896133988380)) (node (node (lf 88859811120685952352403462) (lf 123153356210272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 747687704002871332) (lf 6107603027) (lf 6107603027)) (lf 3408231) (lf 105561169854504))) (node (node (node (lf 79791760605864921497911300) (lf 954865381221548086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 864788446912544912) (lf 7231790286609372577804) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944728738332016672) (lf 119856096297014)) (node (node (lf 46731190509587) (lf 981886981401952314) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 675621313871790100) (lf 46734412161093) (lf 46734412161093)) (lf 15906513073) (lf 1008926172627337306)) (node (node (lf 990878240020267148) (lf 1026932872072429644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921925) (lf 882787996242837526) (lf 44535388921925) (lf 44535388921925)) (lf 3424567) (lf 1008892084881113116)) (node (node (lf 10920724719606218145800) (lf 5903624711100845686792) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 52232641372183) (lf 936838888352776228) (lf 52232641372183) (lf 52232641372183)) (lf 3375481) (lf 116556286296104)))) (node (node (node (node (lf 1335429) (lf 954857684640120876) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 6789122469836043321352) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510288969) (lf 7674737338654227218470) (lf 6510288969) (lf 6510288969)) (lf 981870490002604060)) (node (node (lf 81000833945388945089052676) (lf 1053954470104891446) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639543) (lf 6272586616372495335436) (lf 8120639543) (lf 8120639543)) (lf 15906676933) (lf 102263910498362)) (node (node (lf 3825475607) (lf 8265096213702441074752) (lf 3825475607) (lf 3825475607)) (node (lf 56630687899719) (lf 855765298966937620) (lf 56630687899719) (lf 56630687899719)) (lf 3227907) (lf 9060679782)) (node (node (lf 123158188531856) (lf 1053958868151615572) (lf 123158188531856) (lf 123158188531856)) (node (lf 6375989319) (lf 7453232287984164061210) (lf 6375989319) (lf 6375989319)) (lf 3293515) (lf 981879282806915112))) (node (node (node (lf 4630585349) (lf 900814491527741484) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 792708307113869320) (lf 4228259887) (lf 4228259887)) (node (lf 120960977551514) (lf 7674737344151785357360) (lf 120960977551514) (lf 120960977551514)) (lf 9060401192)) (node (node (lf 1695879) (lf 1026943867054456886) (lf 1695879) (lf 1695879)) (node (lf 12550750362) (lf 6272640659568023879692) (lf 12550750362) (lf 12550750362)) (lf 131407411765419) (lf 1053952273296474184)) (node (node (lf 50031738724379) (lf 1008911877701107776) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120437257) (lf 6272586621870053474326) (lf 44535120437257) (lf 44535120437257)) (lf 3277079) (lf 8412490002516081475612)) (node (node (lf 10773348921001831055364) (lf 128650914381910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448521) (lf 6272640670563140157472) (lf 14027448521) (lf 14027448521)) (lf 3490139) (lf 918836583665713192))) (node (node (node (lf 188423) (lf 8412697176895033917484) (lf 188423) (lf 188423)) (node (lf 26941189365801) (lf 8191291192222633558024) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070927) (lf 1071961172301512766) (lf 14967070927) (lf 14967070927)) (lf 981879286095626284)) (node (node (lf 11879456905) (lf 8633995063081749282874) (lf 11879456905) (lf 11879456905)) (node (lf 106115624272032) (lf 828739303156154380) (lf 106115624272032) (lf 106115624272032)) (lf 13503516619794991923246) (lf 1008922874092453972)) (node (node (lf 1279039888305586188) (lf 8412670172889455689804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 99740291179273090748661770) (lf 6272640665065582018582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3424553) (lf 8633941003393546321948)) (node (node (lf 26940786663461) (lf 128650914381926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531272257522516036) (lf 7674611236765148987428) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3441003) (lf 109959216431144))) (node (node (node (lf 109960827576454) (lf 1053944574500094006) (lf 109960827576454) (lf 109960827576454)) (node (lf 1507476) (lf 666609716570521612) (lf 1507476) (lf 1507476)) (lf 123709890896033) (lf 9060532278)) (node (node (lf 10537312389) (lf 1008908579166224442) (lf 10537312389) (lf 10537312389)) (node (lf 97926681079912863791333380) (lf 7231817312605183361044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 811059) (lf 1053962168901124186)) (node (node (lf 4228128799) (lf 1053954471044661324) (lf 4228128799) (lf 4228128799)) (node (lf 114912724082885) (lf 909809594007109654) (lf 114912724082885) (lf 114912724082885)) (lf 3391803) (lf 8412697168098940895260)) (node (node (lf 90068884478223274941366282) (lf 7674512142180183867400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106603593) (lf 6789167522324991524902) (lf 48934106603593) (lf 48934106603593)) (lf 3473785) (lf 128649974693928)))) (node (node (node (node (lf 1335431) (lf 94566053494828) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 6272631650169745866760) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232909840411) (lf 999890383050309670) (lf 52232909840411) (lf 52232909840411)) (lf 1053928084040663068)) (node (node (lf 7526974222789667537028) (lf 1008922871206674486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639529) (lf 7453178237092054122508) (lf 8120639529) (lf 8120639529)) (lf 61029808136231) (lf 1008911878707740736)) (node (node (lf 5973155863) (lf 981890277923536960) (lf 5973155863) (lf 5973155863)) (node (lf 113812943986883) (lf 882786896731209748) (lf 113812943986883) (lf 113812943986883)) (lf 3383707) (lf 85765531172892)) (node (node (lf 2886000675) (lf 1026940568519524438) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 7010528444612839030810) (lf 13893198023) (lf 13893198023)) (lf 3424597) (lf 94566053412904))) (node (node (node (lf 9463472261) (lf 918828890037256236) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 855758701897170952) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 999895880608448560) (lf 14832853149) (lf 14832853149)) (lf 125353654517800)) (node (node (lf 1140957193) (lf 1053967664244621366) (lf 1140957193) (lf 1140957193)) (node (lf 34638576148511) (lf 6494019602851450667020) (lf 34638576148511) (lf 34638576148511)) (lf 129758144315562) (lf 112159246434380)) (node (node (lf 837755303000948874) (lf 1053947873035337792) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12101460473106039095304) (lf 7453178242589612261398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3375389) (lf 1008892084880850972)) (node (node (lf 15369347237) (lf 1026940568653824090) (lf 15369347237) (lf 15369347237)) (node (lf 15101206733) (lf 828750298272432160) (lf 15101206733) (lf 15101206733)) (lf 3514795) (lf 1026922976333217832))) (node (node (node (lf 1237127) (lf 1008900882584829996) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 5682263784414951669772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690018337) (lf 936856480538820676) (lf 53332690018337) (lf 53332690018337)) (lf 1053936880133685292)) (node (node (lf 1204243) (lf 8634031091878768312378) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 1071933684510818316) (lf 4765294659) (lf 4765294659)) (lf 1958095) (lf 116557561659476)) (node (node (lf 121506572230797) (lf 1008918473160179788) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 6494019608349008805910) (lf 129207314800843) (lf 129207314800843)) (lf 3309867) (lf 8043699236229295472668)) (node (node (lf 26940786663433) (lf 6272523563778688778248) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330671253) (lf 7674638258362913259556) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 1053954470104891432))) (node (node (node (lf 352267) (lf 954868679756480566) (lf 352267) (lf 352267)) (node (lf 34638441930775) (lf 5903633720499123699724) (lf 34638441930775) (lf 34638441930775)) (lf 123709957996704) (lf 9329115190)) (node (node (lf 3691175955) (lf 102262635282490) (lf 3691175955) (lf 3691175955)) (node (lf 117111747322053) (lf 6789122476433113088020) (lf 117111747322053) (lf 117111747322053)) (lf 1933532) (lf 1026943869671735392)) (node (node (lf 6375596055) (lf 116555078352980) (lf 6375596055) (lf 6375596055)) (node (lf 114912724033677) (lf 6125039693076896153626) (lf 114912724033677) (lf 114912724033677)) (lf 3522875) (lf 8634085118581622439964)) (node (node (lf 129205167055019) (lf 5903633718300100444168) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769431) (lf 765703202024013862) (lf 66526963769431) (lf 66526963769431)) (lf 3416479) (lf 119854821228584))))) (node (node (node (node (node (lf 286725) (lf 125351171489832) (lf 286725) (lf 286725)) (node (lf 8633913990596238000266) (lf 675614716802023432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332287332425) (lf 7231952430489609371686) (lf 53332287332425) (lf 53332287332425)) (lf 85771235426332)) (node (node (lf 1663115) (lf 1053947873035026486) (lf 1663115) (lf 1663115)) (node (lf 11437233557518980268054) (lf 7231799293808627335180) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6913024067) (lf 981886982677020730)) (node (node (lf 10134634630) (lf 918839882871832640) (lf 10134634630) (lf 10134634630)) (node (lf 7822338331541218279556) (lf 747678907909849108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15973728446) (lf 123154631426144)) (node (node (lf 6510092321) (lf 981901275053113428) (lf 6510092321) (lf 6510092321)) (node (lf 8707854109071898132620) (lf 6125057707475405668378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162439) (lf 85769960865820))) (node (node (node (lf 1335443) (lf 837764096744439852) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 6494001586253917896712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350219) (lf 7453340383171314171946) (lf 122610379350219) (lf 122610379350219)) (lf 9328574504)) (node (node (lf 1187979) (lf 125351037157430) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629418) (lf 7010483400919983849484) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1925227) (lf 105562445381696)) (node (node (lf 5973155861) (lf 105561170034752) (lf 5973155861) (lf 5973155861)) (node (lf 44535120453701) (lf 7674755343157132083220) (lf 44535120453701) (lf 44535120453701)) (lf 3195149) (lf 85767678656540)) (node (node (lf 11476983971) (lf 1053965465221333078) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092566125297862) (lf 792718202718519322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3408215) (lf 5771804712))) (node (node (node (lf 11074117765) (lf 954857687056285740) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 8191237149027105013768) (lf 16040468655) (lf 16040468655)) (node (lf 14832803997) (lf 7674737348549831868472) (lf 14832803997) (lf 14832803997)) (lf 94567328563244)) (node (node (lf 5436088337) (lf 8265006138411358617658) (lf 5436088337) (lf 5436088337)) (node (lf 105565935583406) (lf 6789194529629104635916) (lf 105565935583406) (lf 105565935583406)) (lf 1941733) (lf 1026932874555457612)) (node (node (lf 18143888236565) (lf 8265096218100487585864) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399305) (lf 6125057705276382412822) (lf 14027399305) (lf 14027399305)) (lf 3359011) (lf 8412553052910864777244)) (node (node (lf 56628540153895) (lf 8634103170363527299168) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206673) (lf 6789149506826970382372) (lf 15101206673) (lf 15101206673)) (lf 3506533) (lf 1008911876090232872))) (node (node (node (lf 2751602697) (lf 1053936878858616876) (lf 2751602697) (lf 2751602697)) (node (lf 12953460909) (lf 6493920523659648335884) (lf 12953460909) (lf 12953460909)) (node (lf 53332287299617) (lf 999907975236354118) (lf 53332287299617) (lf 53332287299617)) (lf 109960223064118)) (node (node (lf 10403094675) (lf 102262635151418) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 6789077440436839301140) (lf 13624729795) (lf 13624729795)) (lf 1958065) (lf 128651921014870)) (node (node (lf 720662262378037388) (lf 8412724216084984234060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 855766398478565398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3309873) (lf 8634031075386093895708)) (node (node (lf 31339370061833) (lf 7674476113383164837896) (lf 31339370061833) (lf 31339370061833)) (node (lf 52232775721031) (lf 7674737337554715590692) (lf 52232775721031) (lf 52232775721031)) (lf 3506547) (lf 1026937269984591912)))) (node (node (node (node (lf 1106053) (lf 8053899304) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 7010456377123196321800) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973385289) (lf 855775194571587622) (lf 5973385289) (lf 5973385289)) (lf 900805696709787676)) (node (node (lf 42334217674757) (lf 954875276826345526) (lf 42334217674757) (lf 42334217674757)) (node (lf 66524816023607) (lf 5903651734897633214476) (lf 66524816023607) (lf 66524816023607)) (lf 195719848542244) (lf 102263910350906)) (node (node (lf 3825393685) (lf 918839885153534016) (lf 3825393685) (lf 3825393685)) (node (lf 8412670172896167501956) (lf 7305703368091958116372) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3162371) (lf 125353386246244)) (node (node (lf 105563922071696) (lf 1008922872817385556) (lf 105563922071696) (lf 105563922071696)) (node (lf 7449747535) (lf 7453223280784909303834) (lf 7449747535) (lf 7449747535)) (lf 3293511) (lf 864785690750451752))) (node (node (node (lf 1089541) (lf 864785693300752428) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 6494019600652427411464) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122060556427466) (lf 7453313364872084783152) (lf 122060556427466) (lf 122060556427466)) (lf 112159246352424)) (node (node (lf 1433739) (lf 1026940568519524406) (lf 1433739) (lf 1433739)) (node (lf 12752216234) (lf 7453223273088327909388) (lf 12752216234) (lf 12752216234)) (lf 1630363545429098538) (lf 981894679258415176)) (node (node (lf 5973155849) (lf 8412724209487914467392) (lf 5973155849) (lf 5973155849)) (node (lf 44535120453641) (lf 5903651740395191353366) (lf 44535120453641) (lf 44535120453641)) (lf 3211535) (lf 7527046286976412385308)) (node (node (lf 55528357437477) (lf 125352379449430) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502259728) (lf 828746999737548826) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3391835) (lf 8053506088))) (node (node (node (lf 13221798021) (lf 1053936877918928940) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7674755336560062316552) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 936849883469054008) (lf 53332690034775) (lf 53332690034775)) (lf 954857688331354156)) (node (node (lf 11879456909) (lf 864793391090106426) (lf 11879456909) (lf 11879456909)) (node (lf 106115691323553) (lf 7231952416195958210572) (lf 106115691323553) (lf 106115691323553)) (lf 15906676909) (lf 116557292945492)) (node (node (lf 1279039888305635348) (lf 1008916275747618888) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 58829040083011) (lf 7010501420816051503126) (lf 58829040083011) (lf 58829040083011)) (lf 3211559) (lf 8265006121918684200988)) (node (node (lf 95668720124038) (lf 1053965466160939104) (lf 95668720124038) (lf 95668720124038)) (node (lf 6107619411) (lf 6494019616045590200356) (lf 6107619411) (lf 6107619411)) (lf 3457383) (lf 954873077803057192))) (node (node (node (lf 79174032212100) (lf 102260353220662) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 7305577262904345001996) (lf 3959873587) (lf 3959873587)) (lf 123710025212113) (lf 123154362794038)) (node (node (lf 5704491029) (lf 8412724206189379584058) (lf 5704491029) (lf 5704491029)) (node (lf 55530505183301) (lf 6125012668180596998164) (lf 55530505183301) (lf 55530505183301)) (lf 1712305) (lf 1026940570868416602)) (node (node (lf 990879889489035404) (lf 1026932873280389196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535388921869) (lf 7674737329858134196246) (lf 44535388921869) (lf 44535388921869)) (lf 3506487) (lf 1026906483659030556)) (node (node (lf 1400875) (lf 6789068426640514777096) (lf 1400875) (lf 1400875)) (node (lf 12617996333166656897094) (lf 8781587017975575740452) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3408249) (lf 119852807929896)))) (node (node (node (node (lf 1597573) (lf 981879282806997036) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 7305631303900850290696) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8120967257) (lf 891803991590617126) (lf 8120967257) (lf 8120967257)) (lf 1008892087766876188)) (node (node (lf 81000834017446539126980612) (lf 112158239719478) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362543145) (lf 6493947545257412608012) (lf 4362543145) (lf 4362543145)) (lf 15906676901) (lf 900825487650652224)) (node (node (lf 5972959255) (lf 8412670166292385923136) (lf 5972959255) (lf 5972959255)) (node (lf 98530627489893313900199942) (lf 7305793440084505690132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3318163) (lf 9329115238)) (node (node (lf 1335331) (lf 116556286443604) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 747682206444732442) (lf 7449731143) (lf 7449731143)) (lf 3244369) (lf 1008900880973791272))) (node (node (node (lf 2483134469) (lf 8043699245025388494892) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 7305739390291907379208) (lf 3154468903) (lf 3154468903)) (node (lf 15101305051) (lf 891809489148756016) (lf 15101305051) (lf 15101305051)) (lf 119856096297000)) (node (node (lf 1695919) (lf 1053965465221333046) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 6789149493632830849036) (lf 1564735) (lf 1564735)) (lf 130857723322570) (lf 109960223457352)) (node (node (lf 102814874558611) (lf 1026926275002662976) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166948361) (lf 6493947550754970746902) (lf 48933166948361) (lf 48933166948361)) (lf 3408153) (lf 774704905868115996)) (node (node (lf 11611185315) (lf 8412724223781565628506) (lf 11611185315) (lf 11611185315)) (node (lf 15101206735) (lf 6789149504627947126816) (lf 15101206735) (lf 15101206735)) (lf 3539291) (lf 954865381221548072))) (node (node (node (lf 319495) (lf 981879284820557868) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 999873890375893000) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160269373646) (lf 7674737355146901635140) (lf 123160269373646) (lf 123160269373646)) (lf 1008900883591462956)) (node (node (lf 14026940553) (lf 918836586618650682) (lf 14026940553) (lf 14026940553)) (node (lf 106115624206496) (lf 891789697939456012) (lf 106115624206496) (lf 106115624206496)) (lf 1958123) (lf 116557293076564)) (node (node (lf 88521223397525) (lf 8634031101774372962380) (lf 88521223397525) (lf 88521223397525)) (node (lf 113813212455107) (lf 6789149499130388987926) (lf 113813212455107) (lf 113813212455107)) (lf 3457321) (lf 864776898415689756)) (node (node (lf 31338833174565) (lf 5460866824533992112136) (lf 31338833174565) (lf 31338833174565)) (node (lf 1531272257522515988) (lf 765702102512386084) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3457387) (lf 954875276826345512))) (node (node (node (lf 1138699) (lf 102262634922038) (lf 1138699) (lf 1138699)) (node (lf 1343636) (lf 8191020978444014092300) (lf 1343636) (lf 1343636)) (lf 123709958095056) (lf 128651921014838)) (node (node (lf 14295474325) (lf 1026922976467779642) (lf 14295474325) (lf 14295474325)) (node (lf 117111478853827) (lf 693635712381304852) (lf 117111478853827) (lf 117111478853827)) (lf 203416228479026) (lf 119855828107354)) (node (node (lf 2080595991) (lf 981901273039814740) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301387) (lf 936831191771381782) (lf 121510062301387) (lf 121510062301387)) (lf 3440955) (lf 981870488727535644)) (node (node (lf 102816082665643) (lf 666607517547266056) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882133) (lf 7010528451209908797478) (lf 66526426882133) (lf 66526426882133)) (lf 3506553) (lf 8053768232)))) (node (node (node (node (lf 1597575) (lf 7527109346167288709164) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 6493992579054663139336) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 792726998811541546) (lf 50033349713947) (lf 50033349713947)) (lf 85770967646236)) (node (node (lf 7527046280383705464964) (lf 1026937269984591926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1573049) (lf 693631314334793740) (lf 1573049) (lf 1573049)) (lf 1612349146651181094) (lf 1026926277217255488)) (node (node (lf 2214764553) (lf 1008911876090413120) (lf 2214764553) (lf 2214764553)) (node (lf 109964519030918) (lf 8781532965983954173972) (lf 109964519030918) (lf 109964519030918)) (lf 3178761) (lf 837755296490520604)) (node (node (lf 6644129827) (lf 119853613269078) (lf 6644129827) (lf 6644129827)) (node (lf 14966972619) (lf 7453250302382673575962) (lf 14966972619) (lf 14966972619)) (lf 3473749) (lf 102258474139688))) (node (node (node (lf 10000343173) (lf 954857684774584364) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 7305793433487435923464) (lf 7449600047) (lf 7449600047)) (node (lf 15101305045) (lf 1071953475720118320) (lf 15101305045) (lf 15101305045)) (lf 9060532264)) (node (node (lf 3288473613) (lf 125352379449398) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935505438) (lf 6789167508031340363788) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1941739) (lf 981896878281670732)) (node (node (lf 981870491076804746) (lf 105561170165824) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13490512069) (lf 6272613643467817746454) (lf 13490512069) (lf 13490512069)) (lf 3391773) (lf 1026906483658768412)) (node (node (lf 15369281669) (lf 1026940569861783642) (lf 15369281669) (lf 15369281669)) (node (lf 123709085556881) (lf 891800693055733792) (lf 123709085556881) (lf 123709085556881)) (lf 3375461) (lf 1053944574500093992))) (node (node (node (lf 1368199) (lf 8634103141776224976940) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 5903624713299868942348) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338129) (lf 999906875724726340) (lf 6510338129) (lf 6510338129)) (lf 94567060668460)) (node (node (lf 1543675923) (lf 954865383637680186) (lf 1543675923) (lf 1543675923)) (node (lf 6644342851) (lf 5682272796012252938260) (lf 6644342851) (lf 6644342851)) (lf 1958063) (lf 119855827861590)) (node (node (lf 88521223348365) (lf 1026932871938097228) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768067) (lf 7453250300183650320406) (lf 129207314768067) (lf 129207314768067)) (lf 3391789) (lf 8412634117704157593628)) (node (node (lf 31338833174537) (lf 6493884492663606050824) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765695172) (lf 792723700276658212) (lf 14765695172) (lf 14765695172)) (lf 3359091) (lf 112158239719464))) (node (node (node (lf 614411) (lf 105558888153142) (lf 614411) (lf 614411)) (node (lf 31339772698647) (lf 6051207673089068548108) (lf 31339772698647) (lf 31339772698647)) (lf 123709823778976) (lf 900822189384204346)) (node (node (lf 3691241495) (lf 1053944575440011322) (lf 3691241495) (lf 3691241495)) (node (lf 125908377215173) (lf 7010483405318030360596) (lf 125908377215173) (lf 125908377215173)) (lf 1958111) (lf 123154362843232)) (node (node (lf 1318945) (lf 1053958868151484500) (lf 1318945) (lf 1318945)) (node (lf 121510062301325) (lf 6272613645666841002010) (lf 121510062301325) (lf 121510062301325)) (lf 3162431) (lf 1008892086491807772)) (node (node (lf 129205167022243) (lf 6272568599774962565128) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510288983) (lf 8781415882289246978086) (lf 6510288983) (lf 6510288983)) (lf 3383707) (lf 1026943867054456872))))) (node (node (node (node (node (lf 548869) (lf 1053967664244621352) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 6051225685288554807304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526963769429) (lf 7453313359374526644262) (lf 66526963769429) (lf 66526963769429)) (lf 774704907143184412)) (node (node (lf 1155085) (lf 105561169854518) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 7453160222693544607756) (lf 1515577) (lf 1515577)) (lf 6913024035) (lf 1008908580172857402)) (node (node (lf 1237126) (lf 8265060184905422045248) (lf 1237126) (lf 1237126)) (node (lf 8412634141899923931268) (lf 6494019607249497178132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 991329) (lf 125353654534244)) (node (node (lf 106113677893777) (lf 8412724220483030745172) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854109071898083468) (lf 6272631660065350516762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211591) (lf 1053928082765594652))) (node (node (node (lf 1597587) (lf 864785692227010604) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 6789149491433807593480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610379350171) (lf 8781505956480817807402) (lf 122610379350171) (lf 122610379350171)) (lf 102263909990440)) (node (node (lf 1187975) (lf 128649974693942) (lf 1187975) (lf 1187975)) (node (lf 1414164371814629402) (lf 720652912099065868) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61030076801099) (lf 918844284475113544)) (node (node (lf 3825475593) (lf 8265123235300205346880) (lf 3825475593) (lf 3825475593)) (node (lf 48933166964805) (lf 909808494495481876) (lf 48933166964805) (lf 48933166964805)) (lf 3244301) (lf 1008892084880736284)) (node (node (lf 1351717) (lf 123153356161110) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 7231952423892539605018) (lf 1712209) (lf 1712209)) (lf 3424599) (lf 119852807667752))) (node (node (node (lf 13221601413) (lf 981879282807259180) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 7674737322161552801800) (lf 11745452199) (lf 11745452199)) (node (lf 14832738461) (lf 891813887195267128) (lf 14832738461) (lf 14832738461)) (lf 837764098019508268)) (node (node (lf 5436219409) (lf 8412580091001303466042) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 7010555458514021908492) (lf 1581121) (lf 1581121)) (lf 1941709) (lf 1053954472319729740)) (node (node (lf 18143888236557) (lf 954873080219074632) (lf 18143888236557) (lf 18143888236557)) (node (lf 936859236700815496) (lf 6272631657866327261206) (lf 936859236700815496) (lf 936859236700815496)) (lf 3178789) (lf 837755300651417628)) (node (node (lf 88858040197222780681601030) (lf 1026943868396666976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8265082710607389065360) (lf 7010510435711887654948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3539301) (lf 1026926274868150312))) (node (node (node (lf 4899086345) (lf 864793387331960886) (lf 4899086345) (lf 4899086345)) (node (lf 11879686289) (lf 6789068428839538032652) (lf 11879686289) (lf 11879686289)) (lf 6510288929) (lf 112159514787894)) (node (node (lf 10403111059) (lf 8265123232001670463546) (lf 10403111059) (lf 10403111059)) (node (lf 111063963566275) (lf 7231799298206673846292) (lf 111063963566275) (lf 111063963566275)) (lf 1941713) (lf 9060679766)) (node (node (lf 990879889489084564) (lf 1008918473562914892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478159274122) (lf 7453367393773962166294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3359031) (lf 954848890963263516)) (node (node (lf 10920724719606218145828) (lf 630578720528236552) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 52232775720983) (lf 891802892078989348) (lf 52232775720983) (lf 52232775720983)) (lf 3539315) (lf 116555078336552)))) (node (node (node (node (lf 1138821) (lf 128650914381864) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 693629115311538184) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 7674728331454972461094) (lf 8120901717) (lf 8120901717)) (lf 918820095219302428)) (node (node (lf 42334217805837) (lf 1008918473160097846) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655849) (lf 6051225687487578062860) (lf 3825655849) (lf 3825655849)) (lf 1603336999258325028) (lf 1053944576715079738)) (node (node (lf 5972877333) (lf 954868679890862144) (lf 5972877333) (lf 5972877333)) (node (lf 1630279) (lf 792714904183635988) (lf 1630279) (lf 1630279)) (lf 3187075) (lf 125353654681700)) (node (node (lf 123156108116112) (lf 1026937270118940756) (lf 123156108116112) (lf 123156108116112)) (node (lf 5302214727) (lf 738675007189975066) (lf 5302214727) (lf 5302214727)) (lf 3457353) (lf 954857684640038952))) (node (node (node (lf 872488965) (lf 864785694508711980) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 7010528434717234380808) (lf 3288719403) (lf 3288719403)) (node (lf 122060556427418) (lf 828759094365454384) (lf 122060556427418) (lf 122060556427418)) (lf 112159514787880)) (node (node (lf 1695883) (lf 1053962166686400566) (lf 1695883) (lf 1695883)) (node (lf 12752216218) (lf 7674584201973245181964) (lf 12752216218) (lf 12752216218)) (lf 1630363545428901930) (lf 1008916276754251848)) (node (node (lf 10330573028833030750228) (lf 1008911876493148224) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 48933166964745) (lf 6051225692985136201750) (lf 48933166964745) (lf 48933166964745)) (lf 3244303) (lf 7822194192156302082076)) (node (node (lf 55528357404677) (lf 128649974825046) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027448525) (lf 6272631663363885400096) (lf 14027448525) (lf 14027448525)) (lf 3440987) (lf 864793387331960872))) (node (node (node (lf 1105927) (lf 94566053756972) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 909801897425715208) (lf 16040452263) (lf 16040452263)) (node (lf 15101321435) (lf 1071957873766629432) (lf 15101321435) (lf 15101321435)) (lf 94567060389932)) (node (node (lf 14026940557) (lf 918836584336949306) (lf 14026940557) (lf 14026940557)) (node (lf 106115288670369) (lf 7453313345080875483148) (lf 106115288670369) (lf 106115288670369)) (lf 15906480301) (lf 981901276328181844)) (node (node (lf 1279039888305635340) (lf 1026930674257133640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 58829979623499) (lf 7231862349700968775702) (lf 58829979623499) (lf 58829979623499)) (lf 3309863) (lf 8412580074508629049372)) (node (node (lf 11208507526) (lf 125352379465828) (lf 11208507526) (lf 11208507526)) (node (lf 1744981) (lf 7010528450110397169700) (lf 1744981) (lf 1744981)) (lf 3359083) (lf 981894675969933352))) (node (node (node (lf 900799099506311300) (lf 1008908577555300406) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416491669) (lf 7453151215494289850380) (lf 12416491669) (lf 12416491669)) (lf 123710025212065) (lf 123154631229494)) (node (node (lf 10537312403) (lf 1008908577958264890) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 6272586620770541846548) (lf 55531042054213) (lf 55531042054213)) (lf 130857723101360) (lf 1026940568519524363)) (node (node (lf 2214846491) (lf 1053954470105104460) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 891795195497594902) (lf 42336231399437) (lf 42336231399437)) (lf 3522871) (lf 1053928081825906716)) (node (node (lf 58827831877675) (lf 7231790284410349322248) (lf 58827831877675) (lf 58827831877675)) (node (lf 12617996333166656897046) (lf 999889283538681892) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3424633) (lf 123151745466408)))) (node (node (node (node (lf 1138823) (lf 1008900880973873196) (lf 1138823) (lf 1138823)) (node (lf 1351104630041640972) (lf 720650713075810312) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8120901705) (lf 909818390100131878) (lf 8120901705) (lf 8120901705)) (lf 1026906486276390940)) (node (node (lf 112710479126669) (lf 116554004594742) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524816023593) (lf 6789095450437302304780) (lf 66524816023593) (lf 66524816023593)) (lf 15369543845) (lf 918839886160166976)) (node (node (lf 3825393673) (lf 8634031095177303195712) (lf 3825393673) (lf 3825393673)) (node (lf 98531217785703672605851654) (lf 7453367392674450538516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3514795) (lf 128652189565034)) (node (node (lf 2617548835) (lf 1053958869091172436) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 6494019610548032061466) (lf 14027448523) (lf 14027448523)) (lf 3375445) (lf 94564845453352))) (node (node (node (lf 4630618117) (lf 8412634126500250615852) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 7674674271766769500168) (lf 4228243499) (lf 4228243499)) (node (lf 14832853205) (lf 909823887658270768) (lf 14832853205) (lf 14832853205)) (lf 123154362794024)) (node (node (lf 927837190414745734) (lf 123153356161078) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 35738356244535) (lf 7453232280287582666764) (lf 35738356244535) (lf 35738356244535)) (lf 130857723322538) (lf 109960491892808)) (node (node (lf 120409073885339) (lf 8634103152771341254720) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933703852041) (lf 6789095455934860443670) (lf 48933703852041) (lf 48933703852041)) (lf 3490073) (lf 864776894657511452)) (node (node (lf 15369281699) (lf 1008926170144309338) (lf 15369281699) (lf 15369281699)) (node (lf 123709085556937) (lf 747685504979615776) (lf 123709085556937) (lf 123709085556937)) (lf 3318163) (lf 102260353220648))) (node (node (node (lf 581639) (lf 1008900881376870444) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 1071931485487562760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843297) (lf 891820484265033796) (lf 1843297) (lf 1843297)) (lf 1008900883859898412)) (node (node (lf 11879587985) (lf 954865381355978810) (lf 11879587985) (lf 11879587985)) (node (lf 106115221553312) (lf 909804096448970764) (lf 106115221553312) (lf 106115221553312)) (lf 16040943823) (lf 1053958870366240852)) (node (node (lf 121506840682651) (lf 954875279242330188) (lf 121506840682651) (lf 121506840682651)) (node (lf 120410282221763) (lf 7453232285785140805654) (lf 120410282221763) (lf 120410282221763)) (lf 3522857) (lf 900805695434719260)) (node (node (lf 22542605918217) (lf 5682227753418909384712) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 8781415881189735350308) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3285391) (lf 112155958018088))) (node (node (node (lf 106507) (lf 900825483422728246) (lf 106507) (lf 106507)) (node (lf 12349374612) (lf 8781316788803793485836) (lf 12349374612) (lf 12349374612)) (lf 123709958095008) (lf 128652189450294)) (node (node (lf 14295408773) (lf 8634103149472806371386) (lf 14295408773) (lf 14295408773)) (node (lf 125907571876035) (lf 6125039689778361270292) (lf 125907571876035) (lf 125907571876035)) (lf 206716306915384) (lf 119856096542810)) (node (node (lf 4228112411) (lf 1008922871206690900) (lf 4228112411) (lf 4228112411)) (node (lf 121509793849541) (lf 999881586957287446) (lf 121509793849541) (lf 121509793849541)) (lf 3473723) (lf 8412724189696705167388)) (node (node (lf 102815948431523) (lf 8191020976244990836744) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973401685) (lf 7453250308979743342630) (lf 5973401685) (lf 5973401685)) (lf 3187075) (lf 1008926169741606952)))) (node (node (node (node (lf 1204363) (lf 7822257251347178405932) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 7010501413119470108680) (lf 130303739125925) (lf 130303739125925)) (node (lf 1558297154224275530) (lf 7231952432688632627242) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 85771236081692)) (node (node (lf 7527046286980976582794) (lf 1053958868151468086) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1531963) (lf 6125039685380314759180) (lf 1531963) (lf 1531963)) (lf 1612345298024710182) (lf 105562176798784)) (node (node (lf 3825475605) (lf 1026926274868330560) (lf 3825475605) (lf 3825475605)) (node (lf 113263121064070) (lf 7674737328758622568468) (lf 113263121064070) (lf 113263121064070)) (lf 3227913) (lf 864776894657396764)) (node (node (lf 87650737709102135901454371) (lf 119854821228630) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16040714443) (lf 7674611231267590848538) (lf 16040714443) (lf 16040714443)) (lf 3490133) (lf 105557411676200))) (node (node (node (lf 11074084997) (lf 8043735273822407524396) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 7453367386077380771848) (lf 11879702699) (lf 11879702699)) (node (lf 15101305037) (lf 7453367412465659838520) (lf 15101305037) (lf 15101305037)) (lf 128652189450280)) (node (node (lf 5435957261) (lf 128649974825014) (lf 5435957261) (lf 5435957261)) (node (lf 12953575611) (lf 7231889365801174908940) (lf 12953575611) (lf 12953575611)) (lf 15906726117) (lf 1008918475777507404)) (node (node (lf 8043618171440365453450) (lf 1053947873974894656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512009) (lf 6789122477532624715798) (lf 13490512009) (lf 13490512009)) (lf 3440925) (lf 1053928081825644572)) (node (node (lf 1026915284114751620) (lf 119854821326938) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206729) (lf 936836689329520672) (lf 15101206729) (lf 15101206729)) (lf 3391845) (lf 102262634922024))) (node (node (node (lf 1630343) (lf 1026915281094344748) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 6051198665889813790732) (lf 11879702701) (lf 11879702701)) (node (lf 53332689952801) (lf 8781560015069509140550) (lf 53332689952801) (lf 53332689952801)) (lf 94567329103916)) (node (node (lf 1812127763) (lf 981886979388653626) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 5903633724897170210836) (lf 5033746499) (lf 5033746499)) (lf 1958125) (lf 123154362794070)) (node (node (lf 121506840682645) (lf 112158239801420) (lf 121506840682645) (lf 121506840682645)) (node (lf 8043708269824413548682) (lf 765694405930991638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3522861) (lf 8633995046589074866204)) (node (node (lf 31339370061861) (lf 6789032397843495747592) (lf 31339370061861) (lf 31339370061861)) (node (lf 14765695124) (lf 7010591500505180471332) (lf 14765695124) (lf 14765695124)) (lf 3391859) (lf 116554004594728))) (node (node (node (lf 1155211) (lf 1008911876090232886) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 6124994649384040972300) (lf 34638307581975) (lf 34638307581975)) (lf 6913040483) (lf 918836587893719098)) (node (node (lf 5838921751) (lf 900825484362317888) (lf 5838921751) (lf 5838921751)) (node (lf 125908377247941) (lf 720657310145576980) (lf 125908377247941) (lf 125908377247941)) (lf 1958079) (lf 1053965467167572064)) (node (node (lf 4362346525) (lf 116556286312532) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 6493974574551758274586) (lf 121509793800333) (lf 121509793800333)) (lf 3547567) (lf 1026906483793362972)) (node (node (lf 6862972516324592599178) (lf 6789077433839769534472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426882121) (lf 6789194543922755797030) (lf 66526426882121) (lf 66526426882121)) (lf 85771235328007) (lf 123152148201512))))) (node (node (node (node (node (lf 548899) (lf 125352379449384) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 6125012661583527231496) (lf 1417261) (lf 1417261)) (node (lf 6510288981) (lf 7674674288259443916838) (lf 6510288981) (lf 6510288981)) (lf 85771235541020)) (node (node (lf 24740957921293) (lf 1053952271081603126) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558569) (lf 7674521151578461880332) (lf 35737953558569) (lf 35737953558569)) (lf 1876069) (lf 1008908580441292858)) (node (node (lf 2214780949) (lf 8412634137495366893632) (lf 2214780949) (lf 2214780949)) (node (lf 8412670170696942895236) (lf 7231889370199221420052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 991297) (lf 1053967666190827620)) (node (node (lf 123708011454621) (lf 1008922871609426004) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 6493992588950267789338) (lf 5436465227) (lf 5436465227)) (lf 3227975) (lf 94561624227880))) (node (node (node (lf 1597603) (lf 8265006130714777223212) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 7305658325498614562824) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510733373595) (lf 882798991359115306) (lf 121510733373595) (lf 121510733373595)) (lf 105562176487464)) (node (node (lf 1433745) (lf 8053768246) (lf 1433745) (lf 1433745)) (node (lf 1414162721943142426) (lf 6272631652368769122316) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61030076604459) (lf 954873081225707592)) (node (node (lf 5972959241) (lf 8412697187890150195264) (lf 5972959241) (lf 5972959241)) (node (lf 40136939708425) (lf 936830092259754004) (lf 40136939708425) (lf 40136939708425)) (lf 3293453) (lf 1026906483658653724)) (node (node (lf 55528357404707) (lf 125351171489878) (lf 55528357404707) (lf 55528357404707)) (node (lf 53331750395977) (lf 7453313352777456877594) (lf 53331750395977) (lf 53331750395977)) (lf 3473751) (lf 123151745204264))) (node (node (node (lf 11074183301) (lf 1008900880974135340) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 891787498916200456) (lf 12819226795) (lf 12819226795)) (node (lf 8265136760400524181660) (lf 7674755362948341383224) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 900814492802809900)) (node (node (lf 9731940489) (lf 864793389882146874) (lf 9731940489) (lf 9731940489)) (node (lf 106115691389105) (lf 7674638245168773726220) (lf 106115691389105) (lf 106115691389105)) (lf 1941677) (lf 112159246712908)) (node (node (lf 15944730714125) (lf 1008916274136924232) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 6493992586751244533782) (lf 1663051) (lf 1663051)) (lf 3195173) (lf 7379562406379015110684)) (node (node (lf 88859811084653856798556166) (lf 1053965465221382240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 7231871364596804927524) (lf 5839167571) (lf 5839167571)) (lf 3359079) (lf 1053947873035026472))) (node (node (node (lf 4899282953) (lf 918836583665713206) (lf 4899282953) (lf 4899282953)) (node (lf 12953460881) (lf 7010429357724455305228) (lf 12953460881) (lf 12953460881)) (lf 6510223393) (lf 116557292929078)) (node (node (lf 1220629) (lf 8412697184591615311930) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 7453160227091591118868) (lf 1613893) (lf 1613893)) (lf 1941681) (lf 9329115222)) (node (node (lf 990879889489084556) (lf 1008918474770874444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1679437) (lf 7674728322658879438870) (lf 1679437) (lf 1679437)) (lf 3408183) (lf 981870486714236956)) (node (node (lf 10920724715757726105608) (lf 5534689829625983565832) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48934106488855) (lf 8781541981979301953572) (lf 48934106488855) (lf 48934106488855)) (lf 3252619) (lf 1053958868151468072)))) (node (node (node (node (lf 1204357) (lf 864785690750533676) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 6272613635771236352008) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 882796792335859750) (lf 66526963769417) (lf 66526963769417)) (lf 85771235803164)) (node (node (lf 80999653353768227677749252) (lf 1026932871938015286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279136297) (lf 6125012663782550487052) (lf 66524279136297) (lf 66524279136297)) (lf 195719848296484) (lf 102263642062906)) (node (node (lf 2214780937) (lf 8043735284817523802176) (lf 2214780937) (lf 2214780937)) (node (lf 43435608825923) (lf 828743701202665492) (lf 43435608825923) (lf 43435608825923)) (lf 3195139) (lf 128652189450342)) (node (node (lf 123158188531868) (lf 1026937271326900308) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449731147) (lf 6272640667264605274138) (lf 7449731147) (lf 7449731147)) (lf 3490121) (lf 94563771711528))) (node (node (node (lf 1409359877) (lf 8265042159511796252716) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 765686709349597192) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253801626) (lf 882802289893998640) (lf 999920078253801626) (lf 999920078253801626)) (lf 116557292929064)) (node (node (lf 1433735) (lf 119854821228598) (lf 1433735) (lf 1433735)) (node (lf 104466155389082) (lf 738667310608580620) (lf 104466155389082) (lf 104466155389082)) (lf 1630361895557480490) (lf 109960223309896)) (node (node (lf 1269787) (lf 8634085138372831739968) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 6125012669280108625942) (lf 48933703852101) (lf 48933703852101)) (lf 3293455) (lf 774704903586414620)) (node (node (lf 10773096719422698307588) (lf 8053899350) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 123709085573321) (lf 738678305724858400) (lf 123709085573321) (lf 123709085573321)) (lf 3473755) (lf 900822184887795752))) (node (node (node (lf 73735) (lf 8265123224305089069100) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 936823495189987336) (lf 1450033) (lf 1450033)) (node (lf 15101321423) (lf 891817185730150462) (lf 15101321423) (lf 15101321423)) (lf 94567328825388)) (node (node (lf 10805715081) (lf 8265060181606887161914) (lf 10805715081) (lf 10805715081)) (node (lf 106115624272048) (lf 7674674273965792755724) (lf 106115624272048) (lf 106115624272048)) (lf 1957999) (lf 1008922873824018516)) (node (node (lf 1279038238836817932) (lf 8043735291414593568844) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979607107) (lf 738672808166719510) (lf 58829979607107) (lf 58829979607107)) (lf 3408169) (lf 864776897207730204)) (node (node (lf 11678310534) (lf 1053967665184194660) (lf 11678310534) (lf 11678310534)) (node (lf 48933972369477) (lf 7453250307880231714852) (lf 48933972369477) (lf 48933972369477)) (lf 3391851) (lf 1008916274136809512))) (node (node (node (lf 109960357789828) (lf 1026922976333217846) (lf 109960357789828) (lf 109960357789828)) (node (lf 1507492) (lf 7674512144379207122956) (lf 1507492) (lf 1507492)) (lf 123710025113761) (lf 125353654517814)) (node (node (lf 14295408787) (lf 8634085135074296856634) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 7010456383720266088468) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 1026940571136852058)) (node (node (lf 2214846487) (lf 112158239932492) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 7674755344256643710998) (lf 44535388872717) (lf 44535388872717)) (lf 3359035) (lf 85769960734748)) (node (node (lf 90067113590792198824411146) (lf 7305577260705321746440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348821) (lf 6494019617145101828134) (lf 53332287348821) (lf 53332287348821)) (lf 3449251) (lf 125351037157416)))) (node (node (node (node (lf 1204359) (lf 1053936877918666796) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 6125057697579801018376) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 936839987864404006) (lf 1794139) (lf 1794139)) (lf 85771235934236)) (node (node (lf 6346382602072256233604) (lf 981901273039798326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120705081) (lf 7010456379322219577356) (lf 8120705081) (lf 8120705081)) (lf 129757741613220) (lf 954868683179196480)) (node (node (lf 5972877321) (lf 954868682172563520) (lf 5972877321) (lf 5972877321)) (node (lf 98531217821735768159698950) (lf 7674728321559367811092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3547567) (lf 774704900767809564)) (node (node (lf 2885984291) (lf 1008926169741606998) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 6789167515727921758234) (lf 14966989007) (lf 14966989007)) (lf 3391829) (lf 1053936877918584872))) (node (node (node (lf 4630683653) (lf 8633995055385167888428) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 828737104132898824) (lf 4228243495) (lf 4228243495)) (node (lf 14832853197) (lf 936845485422542896) (lf 14832853197) (lf 14832853197)) (lf 123154631229480)) (node (node (lf 1187857) (lf 125351171489846) (lf 1187857) (lf 1187857)) (node (lf 34638576148527) (lf 747674509863337996) (lf 34638576148527) (lf 34638576148527)) (lf 1071986469458493610) (lf 954875280517398604)) (node (node (lf 120409073868947) (lf 1026926276210622528) (lf 120409073868947) (lf 120409073868947)) (node (lf 12101460469257547055112) (lf 7010456384819777716246) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3522841) (lf 954848888547098652)) (node (node (lf 11611185285) (lf 1008926171352268890) (lf 11611185285) (lf 11611185285)) (node (lf 14027432137) (lf 6789194540624220913696) (lf 14027432137) (lf 14027432137)) (lf 3408225) (lf 1008908577555300392))) (node (node (node (lf 1122439) (lf 8634085127377715462188) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 5534689831825006821388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690018385) (lf 8191246189211708604484) (lf 53332690018385) (lf 53332690018385)) (lf 94567060521004)) (node (node (lf 14027071633) (lf 8265096210403906191418) (lf 14027071633) (lf 14027071633)) (node (lf 1597507) (lf 936825694213242892) (lf 1597507) (lf 1597507)) (lf 16040943791) (lf 116557293224020)) (node (node (lf 121506572230805) (lf 981896874993303628) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509461699) (lf 747680007421476886) (lf 129206509461699) (lf 129206509461699)) (lf 3195179) (lf 918820091662532636)) (node (node (lf 31339370061863) (lf 6051162634893771505672) (lf 31339370061863) (lf 31339370061863)) (node (lf 1531272257522401300) (lf 7010555471708161441828) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309935) (lf 1008918473160097832))) (node (node (node (lf 221195) (lf 918839882200645686) (lf 221195) (lf 221195)) (node (lf 34638441930791) (lf 5682272791614206427148) (lf 34638441930791) (lf 34638441930791)) (lf 1013431976714698912) (lf 9060679734)) (node (node (lf 954848892909928580) (lf 1026922977675739194) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 6272613642368306118676) (lf 125908377182403) (lf 125908377182403)) (lf 1941725) (lf 1026943869403299936)) (node (node (lf 4228112407) (lf 1026937269984608340) (lf 4228112407) (lf 4228112407)) (node (lf 121510062301381) (lf 1071939182068957206) (lf 121510062301381) (lf 121510062301381)) (lf 3506491) (lf 1008892085283848220)) (node (node (lf 129205167038635) (lf 5682272789415183171592) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332287348809) (lf 7674611237864660615206) (lf 53332287348809) (lf 53332287348809)) (lf 3219847) (lf 1026940568519524392)))) (node (node (node (node (lf 1335435) (lf 837764094462738476) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 738665111585325064) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275482) (lf 7453313361573549899818) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 94567328481320)) (node (node (lf 7527046286980775231620) (lf 116556286296118) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 6272613637970259607564) (lf 34638576050203) (lf 34638576050203)) (lf 1876169) (lf 1053947874981527616)) (node (node (lf 3825377289) (lf 105559962075200) (lf 3825377289) (lf 3825377289)) (node (lf 113263053914246) (lf 891794095985967124) (lf 113263053914246) (lf 113263053914246)) (lf 3293449) (lf 900805692213231644)) (node (node (lf 11208532131) (lf 1026943867054456918) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 8781415875692177211418) (lf 14966972615) (lf 14966972615)) (lf 3539285) (lf 112155286749224))) (node (node (node (lf 13221568645) (lf 8265096202707324796972) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 7674728314962298044424) (lf 11879702695) (lf 11879702695)) (node (lf 15101304989) (lf 7674728341350577111096) (lf 15101304989) (lf 15101304989)) (lf 9060679720)) (node (node (lf 3288473609) (lf 8053899318) (lf 3288473609) (lf 3288473609)) (node (lf 12953575599) (lf 7453250294686092181516) (lf 12953575599) (lf 12953575599)) (lf 15906726093) (lf 1008918476045942860)) (node (node (lf 981886983751221386) (lf 918844283200045128) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027399365) (lf 7010483406417541988374) (lf 14027399365) (lf 14027399365)) (lf 3490077) (lf 85769960472604)) (node (node (lf 30239321546787) (lf 1053962167626055770) (lf 30239321546787) (lf 30239321546787)) (node (lf 123709085524113) (lf 6272640672762163413028) (lf 123709085524113) (lf 123709085524113)) (lf 3424613) (lf 954868679756480552))) (node (node (node (lf 2751537157) (lf 1053936877919060012) (lf 2751537157) (lf 2751537157)) (node (lf 12953460911) (lf 6124985642184786214924) (lf 12953460911) (lf 12953460911)) (node (lf 6510338081) (lf 936857580050448454) (lf 6510338081) (lf 6510338081)) (lf 102263909990454)) (node (node (lf 5570224147) (lf 1008908577555529786) (lf 5570224147) (lf 5570224147)) (node (lf 13356277955) (lf 6124994653782087483412) (lf 13356277955) (lf 13356277955)) (lf 16040960177) (lf 125353386082390)) (node (node (lf 121506840682637) (lf 8265123241897275113548) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634004080183119200394) (lf 792716003695263766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178801) (lf 918820093944234012)) (node (node (lf 26940786647049) (lf 7231754255613330292744) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295793812) (lf 7231952429390097743908) (lf 14295793812) (lf 14295793812)) (lf 3424627) (lf 981901273039798312))) (node (node (node (lf 1269899) (lf 1026926274868150326) (lf 1269899) (lf 1269899)) (node (lf 11437260579666835947558) (lf 6272568601973985820684) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7181475939) (lf 954865384912748602)) (node (node (lf 84023517546408279781031942) (lf 8265042170506912530496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 7231871355800711905300) (lf 125908377182341) (lf 125908377182341)) (lf 1827007) (lf 1053965467436007520)) (node (node (lf 6509830173) (lf 8412697198885266473044) (lf 6509830173) (lf 6509830173)) (node (lf 8117504253868195217548) (lf 7010483408616565243930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178821) (lf 8634103132980131954716)) (node (node (lf 8633859947400709554314) (lf 7231799291609604079624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973401673) (lf 7453277330577507614758) (lf 5973401673) (lf 5973401673)) (lf 9328459783) (lf 1053965465221333032))))))
set_option maxRecDepth 524288 in
private def p18458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0a682c47d0915340e1e383ef07a534062e385ba99ff10ec27c4cfd88760f6a67dc0e3027133e6244830b8afa1742180c30100260c2a67bc0cd013533d621a83dc89df165c2de848909de0f42679c1b904e533c61de847a85fb0bf424b4cef887204d42164ced8b5a14d41e94cbd84ba32f226dc4db016933ae079827299d3155c29c4ce783ee12d2672c26309d9338e1248ce1834207fa0c0c4ff055905360c0814c99bf11fc2574cdd898e13e266dc3c90841336603d838f0a51335e03e80c9016902562228095016a01f40b34cd5886e10c265fccbf0935334e0228098958f0d841b282e118fd148e29185848a37030405c80bf158d0c5618a851b00d1160e06b858281cb03940804c7980fe113c22680b5002e04ea068c0d1007f00fc63c409381c6054c09c4035817a00d41b78092814301dc029823702ea028226fc4df09f1334622184f8999f16e42d6841c999b138c25b439f873e0c7a665c01d0201332627384f8998f12ec27c4b25801a3202573c4d3096d13a627484f88bf7131463845f985b20c4a2fbc4d5016917d626284f881c3038408045ef897612e2069c0d31901179e27284f886f703340b0837b0131179601383048bc715e427945e1888213e22efc5df021204845b845df95ce045c59245dd887e13e228fc51709e50de606683790135095e12b851e8bb3035c0c64221844213e22ebc03b1901158e11781d100eb02ec019820f00e9158601e8c8084af158c12b42558ac20c5203ac07504a9143603a850c800b015400241ef80f207ba15dc445057516fe03a85dc80d3013c03441c580a60712049c075012507c603c81f0862b015418a408f80ea023a1a8c07b06a10c4e02a8312862f015418b41c980a607220e3c053038d03fe02880fe8b7317bc2ef45a58bde16922b4c5ef0ad115462f785508afb17bc2df455b8bf2156a29dc5f90a7500262f380088a5317d4294450b8bea142a2bcc57d0af115762be855c8aab15f42aa45418afa150229bc57d0a6d16762dc859c8b1f16e42c7453f8b7214fa2e9c5d90ba5172e2ec85ca8b1b17642c645c18bb21702288c5fb0a2106762fd819c8b9b17ec2e645c78bf6171a2dac5b50bad151e2fb854689e7179427945db8bc613ca2a1c5e109e514462ed84f2833b150c0ce40098a220022285c50b0011331612384d3057a0812647c081191d32460408c9086bb020c1ae409f80fa027a04dc07d01350d7e041835e86c7020c1b141cd80b607320e7c05b039d0816040820483fb02040fe41ff810207fa100c0810401080e0408202820b0164082407180ae01c204cc07d0131025e03e8096813b01f404e406d80ae01b209dc07f027504e603f8138827b01fc09e431b80ba0c6a18ec05d063931ee01e8c7a998712fc27c4c8588de321218fc05d063d031e2698502807300e402b80c6998300f4641457b807a15ea048c36b017a02422c1c397016915b61f4895680d70064008806a8a1b1434049410380b2040c007856c8a37160c28d4cbf8ab217221b0c08306c132f613280b4996b03540c6436581060d922eec02d0125028665a80a08a5314a405045598bf21774279452b84c60b4a287c009014214ac28745258b6a1562286c50d0141147628e852483df0a7c0f74cbb8796112c20f4cad80b632b22b8c5f90ae132e602b803b0ad9149e02b8cb88a4315642da8526843f01f4065821f0a41154e2ec8552995b08fc65645ab8bf216aa2f6c5ef0bd914be29780a08b2f17e42cb4cb981a232e265bc18705a532c616a856f819232c2080c0590201157e02b80d3068601c228ec5e70a39155e2fd856e8a4717dc291454d8abe095a2a4c4f3196e16ea290c043012d144e2fb8556812305b40a280a10122143629485f50a4100162a4854d0a1a144c28d858b000914b629680a0800b001403445878bce161a2b0c54d0b6a162a12ac08f04aa148c2fb8560997300ec03545638a26158a002c005062932c603e815b1961072e02d81ca8b0717d42c1452b8bee14aa65accb50a5d031e063806a996f17ec2ed4c898106322265ac1c51967144c2a645cf8bf2173a2afc0a10abe17d42944cb18082025a657c05b049632b60cf81ca80df015c037456d819e01aa09fc07f027d145e28b856c812b111404a4cab81fa070c5ab4ca98262052a2b2c5fb0ac9329e1e483d2994b10dc27c4ca381fa0a022efc5df09e5166629e85358bde166228ac5150a6916a603383ff1405146628c85a90839328620f82a50b6316c42dc8576993f165464ec5fb0b51326e06a82689933107c27985ad0bde177a2d0c5fb0b41325e1698c9584ce097c05a4095830a02540b34c9387f603f41f64c91848e07f2647c24503fd32361e383d09917003c012830298ef0ab415880810342091c0ff45d5857a0ab22bdc05701a201aa15dc43d031909661718c76846308c412c82bb0abe17d42bd458981520632298c5890baa14c2644c39b06c9321e21e8382990b0e5c2294c83819e320602b806a98ff10f41c24c7d80ae0d0c0364c7b80ae03440364c7980ae0d040364c7781060e641ae447188e213e2236c18d08da13e263ac08305c20dc41ca835c98e706ec0da802898e3111427c44ad869a12b22dec5f90b7931be2668c6d887a13e2635c34d08410ebe1d783bf016931a613582b50545319e22583cb083931960e1828703c9) (ReplayFast.packedGroup 6 0x2b120dfc4f9001a007c045c4c3037902266658223002a175c361808904da282c695408995da13a466386c30156007c0e5808300fa01cc04084f9098a130c57d85770e122f2c4ea8bcf154e2efc5d68b45045e181c2fe86030c1a0d241a58089011605bc06e81bf0a1d2bb627486c30156007c0e58081058e13e426184c50aee1c24554cd3313aa181a384c07d010206ac30186370c5a05fc0468a9e8aef02ac00f81cb0cde18542bb8a0a8d87331c0f68afa8d77183409886ba89d313a40f6820700fa003400f807f09f2131425d84c30d8a186431e81bd0d861c22274c0ab003e072c041807d010201fc5488b31171e2e6c5548b85041e2e5416384e909f22e642628b9d04fa0dac3324aa9810201fc5bd826d020e2bb2549c07d00fe08341048a92943b2aa41058bd68de3020c03e83b90705175e6658223002a081c006801f09f2175c3788417143a282c0f684bb098613140de8709165e1b1250ec0ab003e072c3038a1d0976186250ec26b0c0607b450e82b3054615cc2be84c30c2a2a360d58d34943b020c04086e7098a1832378cccb0446005427c85d7198e10bc30886f103da282a217c08300fe11342174a0b810234dc5058145028e2bda505cd3700fa02045308143153d275603e8081154e05145d645d7803a2d7405185d7003e09b405581cb00fa01fc50586070c4619a409884c50cca02344ea8a8c941700745ae80a30bae09b4262857709ce12ec041808100fe287430186330c5a18f40988a0a965f01f403f86190c7a058c361c08d03562a322bbc26d0146175c00e8b5d098a039c04180810aee0b1c26184bb0d861bbc37387088aef131416982b3097601f403f857703da186431e86c502c6023450389d5951e07544ea457784d60a8c2bb853f09861854377808100fe04c40a78b7d140d287604081ab140e058c0f68bcb143207645df41639a52186200ac07d00fe005404ac43f030e059a00ac0a3001a3204055801f039602b400a807f02c635042228095165e0b3416484f90992141433686370df206ac50e41638156007c0e5807d00fe351427b84430872350c6a4816305922b9c2828083010219b437486e70dfd352614280e70a0a1ba420683c907a6351e2ce85f309e93516051800d190202ac00f81cb00fa01fc0b38b2f059a0b2427c85050cda18dc50e81ab09861be26a1c5050da1350628286be943b02045038d33053e2f1450e81d917ad34ce5e68b4504fa2efa611c34d08392d76041807f086a10c2502c3c707ea0f4a111cccb01461a4450282230c3a04c437a8b5d086610d438186d9003a0634075840702fe2bf25aec69119962814111861d02621bd4041807f0861007600e800d01ed088e33c80ab003e088c0e58b2f16ba34cc32e4b5d88721bd422286c9010601f4040807f04da058c2f782c90e2a1b9e0f6834d16ba308a111c6790156007c111865d03961b9c27b8443088a10e421f86d90d921bd43818d411a86039c1394d438792101c1e94d4184d6020c04085950aae2b9c38a81ed069a0a8c5aecb5b04fa2fd2373c6790446197403e807f02ce05a40c380f30e061b64203807d01021b9c07e8a89169e08345ae4b898986131425d870d0d921c545c3c47f03da0d342574b7d841e2e52503c07d010201fc5468b8504162e1a502ca070c3a19e4055801f0396281432e82231a662cbe03e807f04da05a2111c07d010201fc1118229059a2cb627b8166940b1904051800d140a32046a04a05965a01fc5978a04965b020c03e808100fe09b40b485ef088a10e438a86c90dea282e0f6834d17352816041807d010201fc502826d02c617bc164871503da2e62503c083010201fc5038a0b165a09b42f7871503da2e641648d36965b282c50380ab003e072c502c641014601f4006808100fe32046a08a8d17122cb45c28a0504160b1c164810f16f93506041808100fe17bc38a81ed166728240ea8b8e9417281c33c80ab0146020c0068081003e01fc59981cb0c8217bc640871513ee07b45c74a078cf209ac32e8a0714152e0e1e58c6a965f2e0c13e8b2c940f197433c80ab014601f40068081003e01fc5998223059a32040e5864113ee2de4503810f165d27de13e89f703aa2cb2599c0ab003e072c33c807d00fe09b459982cd15b734fc13e8adb1656052453b4b338c82028c0068c8100fe1b9c07e8b2f13ee07645994a0b814601f4006808100fe0a942b9857d1416089c11184cb098206943868d350e29282e16382cd166e32045bf810f141534fe03e807f16f22bac0a48a8e9a7b131c1134d3b8b82122269cc1ab1a0934de03e808100fe2a445bd814915d934d623f848a9a6713dc03e808104c6089a694c1310de12b9e041808115cd2bee28286fe9547141432a4a9780fa01fc54b8d2915f6051c5514d318ae2159a54bca9716fd34be14786369a5b0a3c3014d2b8a0a184a351c6a30a121c0a577c4d309d91a1e2828686952f2bbc0a48a969a53050c0a28a669a4f051c5524d25808a026a691c053032a142a231c0d5059a09a222cc45908c62942690c3a10639347e11e81ff1a3b12ec2594d1b847a085c68cc1a103f9345e23f848c9a17342c05a8d1580fe0ac2689c36b06d229a2688c47d090222e2687ca71022e295a54cc34d1531343612082c29a17020412380b4845b08b40cb820903e134261548d07848e)) (q (ReplayFast.packedGroup 6 0x58c27c84410691058e5ae84bb098a058a048cccb00120074282808b0122129427481a7071e1bfc0f684f900fa008400680810986131437c83090d7e0bbc0468abc834f0024665842f034e0d261c78163869e0d240b181ed06950d3e040807f0d760d3c36281ed172d0d26055807d003e01fc046834889d302ac03e801f00fe1b440d3842f0d6e1b3404684ad82620d260e58348894b002404a861288c7133c2814095834e10bc3068611012a18641c7c4bb15cd0256041808103da118a048c009003a1414045808301020244219843d012a07b41c786110c1a118e1a68d2d183d0e3e0f6808100fe0d2c35d8b97069f0a3c316434b810601f4040808d157e2aec1a6828f0c65025600e85050012022c048843d086613dc04a4349952a29dc13d8a8e812b02545738162812b002457386c5012a0a3c31e409189ee00243098091086e1ba4098834915ce1bfa1a4c08100fe07b46978b968123002469786130d7e0234041807d010201fc55d8a9503da17bc274408b812201cc336808301020a4404584f7088a10e435f86e915ce1bfc0f6834d183d0a7e177823b8bb6088e2ce83d0811701cc368840d0cda0a44045808103da30820d6c59d0bb506a626184f8812301f403f844301e605a2045c4f909761bfa00ec64300120074045828f0c3d022e04886050a0a022c28286550c92025409880870ca10256041807d0042003403f8a95174e0db41b58ba517520ef4181408b8caa022621e81a6803b190c0048ccb16ba194403f8291012218140988b3501fa193a004cccb0446002404480150156007c0e5801d0122181404a861f0106003400f807f0a0a1954045864b16ba13e43288131034e12ec26186490cb206f41a68b91171607445d0408b8caa020c04081a70c9206a40d681310116165464e8c6b0bde19620d6c655085e19420d4c08300fe0f242188650834f13143784095834e025432541a78c0a10341428d47011703ac502864e803b00540558463058e007c0e5864301221814045801d09ce13e404ac50508761952048c0731545022e5058a97053e17f2044c0090c8a005603e808104c634f2004c22300120054343807380fa01fc04a40158d0e1824039801d0cfe00543418087886610ba00ac01509f210f433e808d010601f4573868d01d60d34536407396ba10ec34184f9002b1894103808300fa003400f84bb098613143468689037a19f40d5808d069a2aaa004c223199601f4040807f002a0224045800900e6180c0438a0b003a2d7422086330c5a04c40468a90810f180c00682cd0592320c1a481310c6e18ca039c083010217bc055801f0396028c03e807304da06b404382cd059206341a48433087a13a435d8091011a0d2c4ec81d91561024604180810c0e1b9c30840878102282c303860f01fa2b844fd811b167501ce03980ab003e072c10380a3001a02045df8091179607640438a18812301fc0408b850156007c0e582c708c62aa2039c0ab003e072c103808300fa01cc04081a9034e06b41a78b5114422fd4558805103be2fbc27182c708c613ac5fd8bf317622fdc1c7823b01210d3e055807d010207542eb89fb13b20b1c2318a2d141e09f40a28606835b028c59241a781460034040807f171e07545048087893e01b2004c08b0112332c11180150156007c0e5820701460034040807f037a12b400486390c2a19bc2b48c810c6e1bbc0988b328013020404184f7096e081c00f800d037a02ac0e5807d00e601fc25286030c4617fc31e8569035a069c31b863302622a445988b8f1736021c07d80f9069e00245cf8239071e14b22b4c08100fe2e144ea82c91a651296040808309ee12dc055801f0396028c006807f03562e145e78bbf17aa13a4252848b0b8a1574108824f03b2286463e84ec895b022c0448ccb0446005426784ad0aee081c00f800d037a02ac0e58285010201fc2b481ab170a2f345df82c913aa181c0e186168ad319bc13582a30ae615a413f81c30e0915de103801f001a06f405581cb0146020403f82b30aee06ac30a866f190218dc377813113ee2e3a31bc0a3086a10cc00e818d141515de055801f03960034040807f170a34cc30384e313aa320c2bb44ad840e007c00681bd0156072c05180810c06188c31c826b095a0a8c15382b3026234cc3198433086e063438444ad89ee15d42e985050c6e10cc21e8ae70c6618b4256863c8117022427b8ccb04460054055801f0396081c041808103da022c1638463199a19d430c84e90bfa007421d8afa8bfb01f403f8adb152d022e0f680891996088c00a80ab003e072c0418081011617f45498a0704da17bc33a863d0c3234fc0e1870e8bfb00540f684f715ce13a60b1843315f5022e0f684f70146022c5738163037f10cc0c6408b89ee028c03e807f1526281c1368ae70c32063421d843d0daa1b14075808d14b102266658223040e003404482cd0592320c0458349152606fc50343498156007c0e5808100fe2cc45c78b951732282413e84e88117003464182c9059a0054055801f039602041a4808b0aee17f42eb8a2103be2fba2fec08300fe180c09884310c65175e0ea81d1145515de055801f039602045df8bcb1a662864274c1d90c45022e27c800d003e081c045434b80fa020455c814716090d2616482cd040e01f414f8349037e28721a4c20d0412) (q (ReplayFast.packedGroup 6 0x158c31c8a47148a0cbc31b8a3a8c73015c1908639149e0c8c31b8a408c73015c1908329064a28fc31bc4910c67006c00583d90c5b10f4181462b80ba015c5198a37065228d22b1c351009a1154190805d00ae294c5248329064a294452185630c2b006c005837707b20c0a2b1c05700ba292452983290bce29422a6ca4b06da278a220c4c918e10d4622083510df60c4436e444186a21c0402e805b00ae158c22086cf0812291c6098c550662317c275854d1865184628387008883017402b84410c5a291a220c563064202c4052805d0c5a31541988c5f078a11041ed456386a2013402e80570c2a0e94304862d0c210506052805d031a06440a0815b058a158c569461586a2013438086150c5618ca316c3510c5a1c02319c05d00b6015c6218c11094e291230ac6150c5b0ff436e4615864202c405283c50c12017402b8611948e3114253c26d094e103a304c05d00b6304c3088c10881f2f9419a8be2809b013402e805713de103c2bacb1d066a2c7a207c05d009a2c84207845588d6179a207c351009a015c02e89ef00b62c04275854d1615013620783270642115402684e88a9b076431a44e9865a0cac59344a783aa18d222ac40f065a0cac5948b2700b211bc574810f15f9103e02b89f50642103c2ff89f2881f015c02c89e7081e27a408989f2882313d428885e8881f11bc1d3c9f3065227c21a8c05708aa0d4420889f308aa0e9a1fbc44107ed0e9e05880a506420d441d384e5078a13a41fbc017001631c407b43a7874e015c2088a4e86a314141a8407580b6305c11781d500b22dcc052810f177a06340c8814102b60b1403a8ad686a30fdc19683510c2a0e9c02d826d0c7e103c0ea81df182e13ac600440f97922fa40ec84eb17b50fde253840f07ee1b92253c3a700ba016c62f8c1309d6129c6194351874e0d4402d805d16022c742758b0b094f07643044351874e0c84193832d164e013605880a5078a13ac270805b0c562bfc58d8b09017e0764026862d1629013602d8aff093208e41c9805915ca02c405283c506ce1394057804d002e006403d82dd06a2128c2538b0703fe081c2a684f90aea05cc222813b15e118b61b985e68c570ddc2f346158c2a0e9c19084110576312a30ac05908222d840878bb88c13141431f43a78c5a182419883350c2a0e9c19080a500ba18cc0c6815d18aa13e4262805d00b6304c00d800b060a12545f281d50c5518ce30483350c2a01742338bba8c5b182419a861500ba0164316810916d918b630a8609066a017458f4625821e2ba2304c4110c11185e16481908c2b0cac19486098c2a016c02b8a2900b2280c27d84ff0c12185c51c4623886a13e230fc5050a121a82248c4f9062b006c00584c509220c12003c4c509760d7a001c00700060c5230ec47d0911186613182d48bfb17f4317461784fa19c230ac05d00ae294c1958c628c27043c5dd461180ba016c02b8329066a289a307c60f07de100c354460f8d5a0fc436e460d83a20754518460980ba015c52a8499148d181e5a78a1f021e2eba302cb57021e2ed2301c05b00b2015c50b8117168517fe2ff86dd08221aa22ffc3fb07fe1ab22fec6d30386199a2edc66b0df6070c31a45d793f2046450845b58222279a2c8c10713f915de2bb8125021e046c57145778aee2be408a8adc8aef042408f8b3c8aeb02c405283c5086e179a15dc0a501620f1415d85e68ad30ddc27c452f89f2110c22283028a5b0af416944e989ca17820f0c05b00ae28945fe81df178507760dc826e838f016c0e381e303c22f020e3c05b00ae288c0ee8a16800b00140e344d185b20c9418944b7832a12b611c81c6894b0b841ae435186a213442da8590885f01440bc852e87070b24155434f8ba616ba1a5cad515ae13d41b485eb0b7a122213cc26b02623262056c47f090225a2055c03b00dd024623f8488811710fc23b408988fe33e4254401f81de09ca00ac015003b002400e86910cbe02ac00f81cb0c4a0a3c04481c30d150226322808300fa0034040801f17e22acc602820b041a2ff45e184e709d606f424a8381180e300c1b4867c810f09e45e2402181d6281200ec02100e6022c00e80090cba18740448ccb015601f400f807f0d92023404384ad0de90086045826b003a0024665808300fa020432e802116ba1bd403686c9071e1c540f6834d16b62afc60f8279011a0a8c30e8575088613e42e98b8880db11042fa4021803a1b6401080910e06197404580091996020c03e84c500da0e0c21b84450dea187409880ad071e1c52056c26b010201fc0f68b9d172e2cc422d8279194101b626283b700d90246041807f0792335437a406d8cba02ac0418081003e13ac27084b70e2a07b40e580a3001a0204320806d0e26070c5f88bef03c62882010cccb0012007404580ad0122127c32086c90db21974010800d003e1c3418481bd05de06ac1a540ad8d921b6438180ad0156028c010800d003e1ad418183c503960e9c1748c0d16ce09ec61f434b97be2d3413d8bc6869306ac24741a781ce0f4a0b1c163150e0da4541416386d60db45b3409585ba143a048c0ab003e072a045c679003b002400e850501160244303866d012a021c3344095826201f4040807f071e19d40f68a91011a022433240919996002400e85050122022c0b18613087602520b1cb5d0116) (ReplayFast.packedGroup 6 0x184e1a682ef08aa184c2cd812f0ba61a0c15849e7891211f442f49e3913603f44bb45a58796112c2d28cba93ab32742dd492b85de115430a848e888309240ff43fd87fa175415e813512550ff622086f903520ff40ab8969853609c24a3c64f0a0e2412495c72d05560684139815703511cc61e389968e5b0af415580b303fd0ff6261849f07f902ce05982490e57114c2814715993a100a389c409008a05a2387c3cb0896324a386c43903511bfe1cd835e87fb0ac4156824707f915fe0d086fe8a17142c2bf82f08c030f2420f440982ca05a4064809a88070f2463543fd8c0207fc181c011004e0c0a1f8c3f10806104c18a897c87e30ff420483f087fb25d44c583fd128510261f98409128d0fc64a583f11349028613e80a08e130fec42642af80fe0204157470587f62672381c85319762132168c2bd05a11bfe11e81fe8df3110c0d446f5830a0b4a2d2c5ad0b4a324a378c5a50b591bbe1298bb68dd303f453c46e78f921b6628488008dab26dc28489288da70ac4156824703fd1b46284877a8d9b130c31146c9886a012c02383e08d8b261441f8d390fc1180630081fe8d870f2c41d46bf898e339235dc5091315088e11185c28d4f10fc35346b787921ad61e3899c8d4f04ec1584699938a142449b46918a0a141c495468b85de184a344c3c90d0d13be17784ee8d0f0bbc334c6690b360f42134c0a9016609a2336c43d0cd91a0e0f58cde8cff0f1c28846518ca2170a33ec2ef012119e617784888ce30134353466f825e052a336c3b908e514de07e859f0a6e04b2334c5c101211996021809e8cbf0fcc202899e8cbb023410a4659892e127c18146558a0a141c3a546518b3a0f5a2dfc62d0a0a16fa327c90b0a12259a325c43309f1183e1ca860e8c9304dc2164645872a0d7a321c9c507de26aa320c2ef191918f61e483c7133118e61f989a28c6f04ec054802506c918ce2d882a68c6315a42f6462d927a14244e5462b8ba6337a30bc3d50c2b16742e145a981fa16a2309c3c919b6327c1e84611875a183e1ce84ec8c1312042f145d18b72174425746018342125a2ffc4f1054d17b64c58507122116fe283892e8aeb12bc185848a8ad3142428289168807100c20283ef12910e9e2f6853c846b033c03841e189820e9a0e3c1c703c107be11a81ee8ac702e42df454f897a12ca1bdc04106f5000e24c80028a9713dc239452f830e022a287c23f039d067e0d581e71a0a16f42a740cd833e0732002c0cd0139000e001800489d30bbc68b440f881e349c5c044ad88760f72091c12313cd129e158821718ed12464c982ef12dd11ae395873105de1cb20dfc1a1037906460d18c8e82ab05540df813a81ab03540c5819104d2116621f8cdc87ef0fdc48883f312610fde1f783f9122d0e9e0fb822486a306540e281b10a8e152a06ec9f3022a2ba203bc07701ba05cc287431587ea0fec200898a85770aec36783f90d950aee20283f30db9050624c84ac809b02c4052805906420d4415d83a7065a0c9c1958b6916e60c541fb805905760d4402683a7065a0cac5b9814116ea11bc08dc11b168105061908059074e0cb41938b690282112423a8321074e0cb402c832b16e60c9c5b4831508e10e9e02c80570642280c19289ff062a0e9c235445587920f42217c1a5091d103e0a4814315350aee0268109009a043402b8351009a0c840838a15081e29041918a4f05761394238440f80ae01340838a150642029400d800b081e063429783210629103e190814109210fde2b483c4874f050427c4351809a0d44084805d00b204845b643918c221a621a8c04d00ae0174523805700ba01640868a008283006c005843b0c5901d60f68c68809b01d4190801b002e002c026843d087e10ec181814101ee0d420a0c017001603dc02e8057028227bc1998b1282830cb419289ec809b013403a8321016202941e28377028217fc1a8c05d00ae27cc58f83271631050603a84f70642013405880a507ee0f12026c075009a017422c83a702820e4420783510c1210bc62f8bbb08ba129a217c32100ba01643078333066a314c5b583d907ca1b2a207c14107220c8402b840f0c1e0cb419483e3064a1b2c1ec8a3e881f016c02c84550656305c5b9826d07d22fa40ea8630872302940ae818c8283005c005843f087603da03ac04d0892016c02c80571992179c22c83a700ea05041c8840f1462293c5018a29018a08bc1f4860104da10bc50f8cb3032a07440e2827d147211cc052861708a9103e224832108e617fa0a0c05d00ae112402c8a45148e280422b83e508e61b7203ac45900ba016403a860902820cd45b58c3107ca13a20a0c05d0c12112402c8c3316da09b420784730282184a03ac45908920cb41958c3704da2fa4239807489d30764318446b864217fa1d3c05d074e13a42ba43a780ba015c1d389ee88b301743158459065a0cac6254459988a0cd4621445580b2015c50a8a4f140611741f486dc86a3112402e805900ae284c523845914020f9436e404d864201341a8856308aa0cac193832d0c2a18cc62d846b18b118562b184550bce0cb4193832b0642124462c4455809a0d442b1805d00b2115430a8335022e2daa30ac05d0642317c198863718a911562b18351009a1154190805d18c60ccc19a8c5718c218542f3456386a20134190805d00ae)))) (q (q (ReplayFast.packedGroup 6 0x6f469c81ab0b8217c427a85db0c050e46269854e87030a3c335437f884612ca17ec4c119cd0aee1d2805b0576323431786670bfa0a3c607833f0ce10aee2ce85970be616dc27a84690cd60a3c31a426185761b5c1f7870084b7187c1c8425589920bf2110c43507b505ae1c084f706fd050624c82550281059e2ee8190823f098412d80b48117047c1d98167115a2304045816b087610fc44e873d081a0f2407583d30b3a17cc2838883075e0b420b5c11f076611dc460844f011619d4339850711060af464b408b823e0ecc045889d087611ea045c11f0766059c456808b1149059e2198abc8117230455c88710116105c1e388c1081a047c0b383d301ce03ac39e843f02d6059409f8023001e09cc11081a90379059e227844910e2047c33a86730b2a167464e841f025e04c439e8c97023e10fc0b385f3089e230433a8673158a032c1d782d481170f1c460840d0766047c33a867308ee022c21e83c30e7a224444180eb02620f4c2cf859d0a8217cc0a7808d102e1afc26c846e87d7012464580f6878710ec21f889d0e7a0fd40be859887670ef42708887023e0ecc45283ff11820e9408283c30a06112422688bd063a22b418883cb17762db41f5810f0b4e163419c43c387860ecc33a8673158a2ae2237c67f075f0a1427a434b83122b1208fc8c11572047c45288c10802061c39e8189117a19d433983af089a113c23784fb016a097c35f84ed102e131426182cf11220d8404e88b91a220a14046834a875f062433a86730a060cde26c84da823f061c39e818902f619d433982bd057e2b14438844f117a22944608401023e22740758599140a22b42cf8433085a1504337411f8cea19cc21d84f9023e221c1d7854a823f100418884c50352131c44888b91a22205c1758489011a170c2e0853f0b1e17c40a88337023e13d22ccc3c901d60f4c2cc8ca8958b0afc05a4ac183120b4a55ec44d08ed2ae62838882955f03745878a3702122d82555c39507892846114822b04ba0812121c4d7048613b2108c1ed04211c2638488588b2315dc508859113d52aa61b0826915052a5626185dc8c4b130c31246598986125c02484c3152a196211ec23d18362b241068bda847b08f4104820f158108f6557820b17a5080611e8200848708f412184b4954f08f40fe4aa38342080a06ec0dd023e042c5014a0f933a283c4d84a9b982a29340ec8c34952f0b84307835c952b0b8424b46258022009c32c4107820e2bf431289f295271f840e189868237098c1154107820e046c5014107820e042450a424784c60894169824704092a1e51b8c2d03b2302235ac72d0d6a260a541c60f06c129e653c8b1081db31cc07682708973130c101854f06f312e426b81fc808b01141bc4629809a18a2525c0f304e9290e5218a4a94f32d8c0848a38852729e414482930f5529e6442828d0f9123761e388dc94ab134c25a4a4b9496245a521c40d148525ce206897294a3002c00d805700ba0c241a24a49881a2922521c401121925ce20089728817290c20583f512910d4e1a98c8694970fd44914353958e0d4c644483b881a100441d4a49880225ea521c97d07fe251251ac84307ea2132519c88301fa24824a1c94318d528b646080fd13610b7e16f831a944f0ecc1e18d0a94430af41554a1781e612b2507c34d12b91ace02686b294130f1c3f549fb81fa2d8249fc5eb09e91bc61e483c712311856177893e8b47185422a43ed878e19a20d3c3c701fa1bc41f6812f0b4605942cb81a693e30f2c3784947878e1a1a49fc2ed127d1cc622785028d870f24361472d87920f2c4be4693809a1a4a38ac401133d0d3e1a78c6a8e070fe44bb467f992a0b522f6c2910f4d0c16025830509d3009c0de4191832203cc1398c77026a09c414d872d057a068415544038cfe16ea1fec2ef0ca213a20c8c3fd032217b4381898507fa270c39885d5057a04bc09a82ab13661cb420683c9034209cc07383d30b2a327420187148e630ff434847158bf6258a381c5050bdb06441fe898f07fa27142f685d5025e04d44dd8407079222ec4f889aa8bdb0ff434c45698e2a16ea1fbc509105906461fb8569032217b42ea8135057a0aac39681a1081a09bc139828501ce13d42f585970e6106462f683f70ad2175407282bd05560644381473187a60f243984703934a22d440089c9144232aa2f6c56907ee22644ba883f0baa039409a82bd05561cb40d0831501fa1f840d58b4e8ad30fdc2ea8135025e14142b48505145a227a2b4c3f70baa04d409782bd05561cb40c881a104e6039c2b4884d114e1fcc4d78407035627ea2b4cd030b3616542e08c9d0e0632ec3fc8d3913790fde51385690b7e17ec4a385ed07ee141c4db8a1713490fde497891b07ee283a309c5bd0b2e34d450483d28ad3289c2b485050a1217ec4948923127a242c1fb861293e303f44f84a2d92fa260c18a89f4944f04d463b8a23853609ba510c40d07ea26924a1c9d51a2d1bc607e86f1083d16a64ba89430fc216a444c46158c2a345a28cc5190b75088e17783c7044613a250ec5971409285e1fa8612942716ec69a4a0f924a184c4824a0b825e0592504c0e7034a09ca503c10916bd27fe23f84aa93f7070c5e449f78386126a4fac0fd079627c62258cbb0de31bc41f649ef8736114a4f6c3d50c2a0242341c1ab1255) (ReplayFast.packedGroup 6 0x131c123433389760de203bc4c714210146028807681670afc059432f88261c12196c4330d4d090e25d824286530eac2054327898a1842192c0c919a50346071815701a1048e0918327065a0ca41928a3e8247048c19a8333065e291219acc53066a28ea091c12318a911ce21d8472876b11f41f983b4895305fc0c187508947131c668428985120ad4251448588fa121428543b5876a32320f4c1c303d1128e1358ca288af0f24653841f01ce282a217c0fd07ea2ba2214c43f0c690f9e23e89f6878710044fd43b59a76166a091c12318bd0eae20a8401081a2502042c0850d1a29fa1d4c1c3074303f4141410f97662d4c0878a24873b145c1894395826205f415a8ca919d20a921c9c34d069e12a21c2c505105d0d9625e8496866309ac2ac432387de190218acbc317ba09f45a4431388fa13ca186ca3f06d628f216ec16316c90216042868d168a083c5ac40238022008c07b42d9814e062a12cc0c9013909361c2843706ca05aa120c259068a08fe1ca835c812b01ec04a4235898e188a08cc1b9023108b6071813a8453032402080988413070c558400f8046003c0de41d3898207dc11441cb8b6a13e20e4c4c518d904ae078812a838b135c2fb41af8a0e2492095c1b704e5043618a810d081a104c4ba410d862a04344d24121876a31fa086c315080e25f206ecaaf01ba0434571812113f9043608b810d13d5049613182ce82470c9c1988a46822304442eb41198996125a089c2e7085d040e07a86c904e5037606e81190256048a07fc4190ad90346212813a807b00f4037403f873610a2015c10514ae00ac68789d2805700ac01f8a5a818b03fc29882dc80e30c8c2fc406b87420c7a015c07114d6034453a806b00560f9a038c33d046901ae2718a62807f044c538402b80d6297c11780cf00aa00fc5388a6905b204645328cc1190601c452e802b068606540e88a6f071203141e180770b0a162c52c85471966071413e8a67035e0b246848a6080d7034453a80cf049a01ac0e540d18206295c068820914c503460688a6907260e7453884d10b1632cc067857b190229740088125047e072a092c30d14be049411c8499032a074c0e48a6504fa0b34533824101a908260678c81019e00fc534839d0726015c009803d14ba082452f807114e20c841a184d114de16142c380c50a26164c1d483ab06ce164422b8a7307361bfc18984a3045a2982104c1d1041212642c58cb3096d0e761ce83e78206295a1cec3e714e10926124839d09620d7c1b08027084e33740ff4317818a08e40ec832b0005082624c82d907260c5a0d7c197041206ba193c32714820cac62c432786460c9c52746bd808e03da356c6910d310fde1fb88588baf175c50a8bb9022a2d022ebc5d7022e04ac59e468d8d1a08341048a808d1b29ec1058b46893711bc24d46859a262c5a2c8c59116460db4537459186de0da453645779396101c4ca449189222732252c2ef078e27b2211c5050ff510760258308881f0f24676841c823b04740c1817f0e3904763e1817d0e49042e2bb8591023a27a408589f8871b0dd421184a481070f1c1f983d281030f2407583d280fb07b4041807d010201fc0468abf15220d34098868c8253103c0944095871a02520a3c147153919ce339868513ae08244ed46858416083450d467581023452339c9d91432083c5154671804a04e466a41f58ce207d41554671805204dc15641e183ee078411480cb013119be1378271008e07ea335c50510f9199e28488b4885310a422946538d7e064231ac18708e912262a484888c5f14244e4461f916a183e284888483f707dc0fd81bc8c070af416745e5802217922fec041013d17ce0e1826b04fd176e415893903da231a027c04f00a2015450045b78b6e2f9c1c58be28b6f0e241c98bea8b6b10cc21f813a8a330f2423f82ef09120d3428c45b18796308a2d3c0e30859052622183e0828705240a18a8e8b1f26bc1fa899280070e4c00140b9817201a215dc249040905060e182ba824f049c52f412994e22bcc0a28afc824f2bac0a28af4824b29a452f8a6b0726065416c83250281044609281270226044451b4127824a27f40948a02824b049c092810f16c112961cd84a482e305c459b42a584d60a9208ec11d02f615dc2da85908733257407e889284ef2d2413b8b42848b1ddc0c1874e8347068c12281ca85c70e64171831e8a9712f425a405380a2014c1414225898e089229cc433089a10b212bc24d039d02fe05f825700d1136e21d83bd08e513561cd835c8937210c203885888df104c206883e88d320ec51a443d8c1e105e26a84b286730c4419c435b86b610aa130c47f0b82174c130848a829b09ac0a682b50a72155c15243ff8b62107a1e1c38907ce1342189c081048a02d216ec38d05ba0c4a1d9c4350859060609a818119dd0ebe0988cba87031414058425b9a021272058c6350e020e04058825a857709ac15a827e816302c426783af04c6131c37d804d0d5a127c37b847d09a61bf415185c90bb6126a151c5bd0b9e3414130c3b313fd02c61d78263098e0134356849f0dee1afc1db833f0d7a176c33586fb01620a8c281872b05a61b74224822102f61b3c13082ef05750a8e15982bd0d0a09ac13f85670b7a15c468282a3076706940f58224875f1bec02686ad093e1bdc00580190ca6)) (q (ReplayFast.packedGroup 6 0x15560118272814b099c0524397827608b400782728197060415e82af0dea0cdc3958503072e10f432940a5886e0cdc398409d889a029203fc0cb0139002e005807e8697002c1a5453d8016325a0e2c00b038907d600581f4823f002c08f453380162b1219bc00b066d03b600580ec8a43002c51344c9801619fa23ac00b197911ce0058cd688c3002c2c1443780163252217c00b18e502d600580b48053002c0144427884e17ba216c5c913ed0e161e3835b87de1a1a18ac43919b90c3621c8cc685f3031c2168d0907550ade1c288308543113406383ab1a1214e214ac4ef127d09fe21b85f484fb178c25b42778262144a115c1a1075507be13184c509a613b427c8373096506b624081ac83cb0794480850912950796283850511fd072e68680c68383070469a41c79a7206ac12981c1852a1712061c47f069a0f2417780c30c8208ec2cd82a10c5502261a68088829f02340a741978cf209ac2a4413788fa178a06ec9450c2a2532058c00b06b600a2057c437198500fe01f84b2814b0af428182ab0baa04dc219842b039613141244099889a11d2047c033041a065c047852103dd00d61f48034810f0c344ef405d862a021c13b8b4a80b706e41154059899231b202bc3c70661013613581c1056e09fa00dc40d01d6161200cca0304fa28e200bc0eb15bd002e00580190522006400b800a803319dc00582990c41005e146863e80170794005804d0cc61aa4314840101fa016c02c8b5703861aba005c1e50a0a02c4005837d0b26005a005c1e50a0a02c41de80dd015e029402e8057030e127c005834505ce164c21d847305f2113463c80190dc21b7c36d86b909f2187426384bb0b7619342ea86e30b9a2e1c340401988020792005c1e50a0a006405883bd00ba015c1a2849f0162002c00d8309038e31b200cc0dd03ca14140588187077a02bc052805d00ae002c00c843b08e6127c1a28449089a0b9c17c8099085e13e426384bb09ce19340de81ff047910be00580dd03ca14140588187014a026427a85eb0b7a16ac21786c10dd613e42d884bb0e0d10be06e861d091e18ec0d281ab0236195a00bc37d00b2015c00b800b020e33c421f80f684f715f429e41e58d66127c385871108fa1acc21780b104f6071c36b80dd00ba015c31f8461068a0b9c30e85bb0b8a171c2aa8677038627dc26784ed0d7e093c32d81ab03c9118631f805b076e0cfc36382ef0cee070c2038c0e838f131427281c684f71acc13d849f09ca10bc388870b08fa13e437280b101ba005c22184350c3604ec37985d508960f2c34782790ced09ee359842f01621b9402e8057068a127c17c827b08c213e4052801708860f640b684350c3604ec1fd812888c3029427c8443031909ee31f870b015e02940058019098e12ec273865b013606f40ff81ab047a118413d442f8dca1acc06e842f0892113437985b50a6610fc0c386d7034e19da2dac7110b6a10ec06e818719e116d633b80af014a31e430d844d0de60f2c22483bd01ba017402b834505f61c2c23e82790baa1a3a217c6b30cee0ef421745338c3619dc36b83f500b2005c00580fd01d603dc574442f81ba10a430d8059002e002c23986d701ee03ac21745238866331a1f0c43507c112165038b0c81bb0a6c06e43cd8a3e0a0a0e3c49f14a103760e38507079a03721c5c59b08fa34ea06ec48507161b94291838b0dae0374073853301fa19da299c3f502f604b450e85328b27103420086ca81bb016402b80dc8a47029402c8057090a062c07980dc890b016402b8110829303cc0a443cd838e19dc143863e8717141c0e3438183f60aaa0e3c69d14460e2c24f81c70d42002c00c81bd098e0e0428280b1077a13b21c0c00b00320e2c24f81bd098e1a8427584f9079a1a540e48380879b1a841e6869708760e021e6c38b093e0d9c1e68a5089070bbc1da41c78cc2134c34f8481099e0e2c14d800b0032189c0e189f7093e138c26e81c70b921a6c15181bc87171a843498661051e189a1c4c4830909077e0ef8a2886fb10ec678432d81d6020a16ec5050f9d01fe03f80b4852b157410840ff96be30cc6178c39186a30dc5d1836901fd0a2e2e3849c818b0fa406240c3869a1a2a05ec0bd01862a920bac1750516248c14787c085170a2c14387f282eb1e8c453829510f505ce1e5890e82e305c445d87a9052a21fa0b8c171100e0a1c49b4171851e0a2c3e2416382c60b74542836f16dd01ee1f984050fd901e603c807b185105be1c4838b070e31720b6c37d19a502e605c817302de05dc5bf40b9817205b40ba8b3e817305c4595406980d202e4017802a80e30cb423b403580e2148c01a427b97a22ab41058bd8810f09ec043458b8f2614143cc45878b0e0fd420688a68b0f2254200889e86970b3c1a582d48b0b0bbc32886788af70f2c1c9c131072515b6054818a88bf04c4654845f0c01151e0bf84070b3114c609884b68a2712dc69881408a1b1424478450b8a0e230a1ffc48113ed0a9615a813107920ffc15244d7832e06545fc44d186d60e1c28644b7856a0a92254c4a9125e05f43bc4343868613b2258c13908610d561aa867082830a1c0a0443d897610f2038c38900e1102e2668ca4844b098c11240b9805a02e21d5c4bb14a9046e263811a86f310d4215422982b608a219ac1530459069e1fa81a6848f) (q (ReplayFast.packedGroup 6 0xcac60b4237846608e411b8c24860f13a41834553995a32bc167453b804a004c07b402f814e0632016c02f005a00aa004c675001114de055803d04e913c6055803d04e5132e2fc8270895703f43f944a981fa22ea24ec97d01fa227a245c7db069a1fe2231c3f112921d544a2894b111205fc01080eb0a6d105607e88b487bb07b442141ad9a060f1c13581ac87770acc23189f6874b22f407e89ac86db22743f381c313210d4e23e8584867310044ad42fb87720d4c33642d9920a0bbc48842558ade025c1dd847a845f1414436409988660262109cd05138d084627a86130bd507a662584eb185905ce147829482e3020c4cf411999c6140a08bc6f102e5044e23f8488819f08b41584005800a10042c78507019e290c00240cf8a0e033c00284150802127c47e40cf8a0e001420081190942044c1be84db06da0b642b6818b08e6033c3a488250cee11340e4891906c2240c1a6808d150a045c4f0408985de022208cc119045e001208cc5d70a0e044e00284130802246a04ac2fb0231015e07983dc800b001455c8507000a015c464826b0f8e0a4427a85e90aca28cc14181c31271015e0028291012a044c27a85eb0a760a6c137827118ee039c097817100ae1d44254814a82e30014148811309ea17ac14d827104de011c0d285e90aca16f449a81bf09160aac27882b314660a02089c507000a0a4427a85eb012a1d442cb8113122a0cb44904113800a0a4404a829b098e33fc254818f177102562838291000a0a6c04a8a950b7d025649a84f50bd616f404a891509de17ec48440958226292a002c507000a02540b887350f3a0a64407850510fa0a6c0f4887f00ae130c43281ed1102120427a85eb0be2156c2cb85cf0b1a12ac267887b065a21e4108824f09da127c1d2887500ce0ce2108c1ed0422084c0d2808d04aa21da0f4c1ab1a6a17042f884f482e3141c002829b0f3a0a6433085fb087e06a443b86a710fe0a5443c40958a0e001404a87350536131c0ee887f08fe05c467f8879003631b443b4171800a19aa04ac00508b21982002c5070009015e2618cff03cd0016148829b00ae176c0ee817103d2001404a867f123e07340e18c08800b0a6c02b85db02e20774338800483d30a4427a85f10b9600140f484c30bd6165c67f87bf065a1f020f4c7470e3a1d3c24081c3093a0c443a441e78cfe09bc138869f0da50016148829b031e1abc0028bb90d4205fc47f891100ce03ac51b80ab161d0016148829b0caa13d435784c30be2172c2a984cb0a0a23fc03381e7120a0234496848113ee07a4267824f09da00142af89dc83cf09540d281e7038624b2357c5050f851a86282874a8d3f06ec2fb4671898633fa2edc05709860a4414d869d02ce288c5518c21019a302428385db038619c43d6469d8372288a03bc16100ed194e13583a882e3127c02bc29b0d3a05c427a85eb0ae2015c350869f0d5e141c3a688c50ca609ac153812f026214e449346af89ea17ac29d826f04e2072463b80e7025e141c3a68829029e241a350c0570d3a141c35046a9995e068c15546a1898e05c427a85eb0b2e1d343488cff1226020449381358866337202bc5070d3a05c427a85eb0b2e0a6c35086a7122604d4462891d00ae24ca09ac6a71226288c1388c7701ce04d465389268d4f03cc13846a1898e177434fc6910d3b0a4427a85eb0b7a34d40d28a228d37204465388128c6723d414a88d08b1f141c4904095820a0f0a02ac0550129078626081e0855f18cc2c740038472000a0fac2af03e903b6076826e8d1b03841384629881a100446a43b38c520d7c67d83b28613012418441498d1a33f2089c11302911a5e1e3826b08211a561e583308d2711ec086468f81fa25ea0b9c17312191a3617985f909591a2e65389988d03104c38a467f836a15521e1c291078519de07084ac8ce700941af43f987f219cc44c43f9880a0fe444a422f8a0e290a05fc22f017d015e24080568ce70fcc45042d189021df20a3c2d1196a180a0a1c08d02622a62093c1270286051c5bc465f89020d342a64615866e140a2c1c65f0c2914062808582822b0f2408a467183da1e2a331c26f04e2003c35e46618a0e19aa2a6c26b0a99196e28289c68caf14143bb45e184c6032a17fc2ff05ee00a2266c4cd0bc1194e414893503da2312326c505116118462b6847889971414413411f823e2b0202dc4cb00b501ee03d86108c8312042bd463f87ae03ac3b3463b91aa0fe446b4635880210344bb4633881a10044bc41bd804e004c0de462b934e2704681898c87670ecc1cd8629886a10c625880e30861189e0548c808c4306140b2461b8a0a1eda05ac3b1078202d230ac703130918463ee83f90fc117e607a85f88c03038c09e45f981de00a22fbc0e301ed0dbe13581ed06dd17be22582788bc7162422945d78876337201fc4d30976031c01f82ac8b8f112c1e582788b6b14ac26980c7190a1afa2c9c34d01fa070c5aa454d83da17421a7c13107960d3a1b7c34d079604c43198420869f0d3c5c3436d81e6164a1b4c085022e19ca0bcc13113e905a62dd85cd13fd04560988c6a810f058c043811502d205e41b58369159505e661e836f1599021e043854d06d20dbc4f04169959e311c1b68c3e81b704fc0b440c582f2036c062459388860f722c1c0a515820cda228c4510a05) (ReplayFast.packedGroup 6 0x20c345423989aa0b0c2814093812614e211bc8ab044b0ebc451421f8c760fcc20288de841b10d4079843082bf11f410640b1889a10cc0af80b0830712fc636417d830605f43bd420d881a0f242084195877a10ec0ca420b845a1b4a0abc1570ea5081617786170cf1078e47488db034e238a0efca3918a2302c0018c4e83630efc23d4195831611ea0c6c13113e1061647b81ed10b905be469890b112620e403a897082cf26541ee88da829b04c40a6416182c2263c17482ed12d5058617582ed12a9057e219864882af05fc0be8930828f1d7c469889312c20e54485410789760ccc25940f98eca236c421895513061274046813114ed034618f834481971d944c188db12aa15ec4be40bd8802104c4ac40b990be21041a98836811f1e9438c87a70f42151c3cd40678a0a2232032c5050fad01862e1853f0295015e09f8b2c809f122c406404b941a28e452789e5145e287c50a80bd028a023a022c60703aa1812019c5910d0a2c52000c4f1000100665188c37065630ca000c04b05be00d400080570352012c2fa83008003012c01a84f7088610e4222843f06060c0400081b904c6089454b80cb01660e441024001806a110c0258445060212540258035088611140008c8b0202034413a4001806a110c02584450602125401a8443009611141808303039a0a146458101090e0ca421f843909ee011408382cd058e099c27185031a4a0e3413984b31a3e055c0b380b90002181c0f18257056d00060278067047201840ca8237000200cc1a881b1003203e4032854516ee33645b8410789ee110c21c843f065211141818301050a01140e68c8b02022a5c27680cb01b20ccc25c8155047a05840af8106808b073402284e109d631d406580d9096612e411e81548097051c0258271006a041402580d182ba0442025c0350942012c0dc816f04da0414068416d858e140a068c43f08860fc4068816d059a041a0b6c43f08860fc427b84ed020e061419b40d1887e110c1f8843909c2041c1648c850a05012e27b8496806b012c01a80d104da128424a83de828f06a425040d181a200d40a3806d0bca09cc1ec81a8828f034401a801f0096002417f84a0824f12ac3d540d18942130c24b404b8a6e09bc01a804b097633fc0b680d1048612840da83ab028e07f2068c16d09a61afa025c04b04dd01f60b1875f11a620e44b081ed02622cc2025c0d102de00d403e81df024e012c21d830504e209540c641df80fa33f401a418d898a188c17d4087810e25c20b7c6750039048e10f8cb080fb01f413740ef90a620644118859109a05e4399407d806a01b4068816d0942130c24a862307be03bc0b7831b085e048c03e416f806a128424a806d0986188c346818d02de0c720c6c2e506c205be2c4811082db1394275855f05a901f633a807c824f06d417b84ca81a309bc01a85d70366098c2638619024a00bc2c4818d08e6035c1138cc509d903265da8b571826305460c8b9308ba0fa420c899681572d0c5a8820d14f900d627880350156034425d80c8815700d42698035024e155406882d3020a0ca466384bb09da02ac083837b02360af464840d1806a049c2aa826f198e098c27182c701562a9c13982ad01a2031a093c03509d20b3c16684d3198e12ec27680d708e2082c2a784a08193157c57740ab8a96128203cc1bf0969016e192805a807b070c0934035806a00f40558272807b00d42aa803d00f2032413782730da60e0c19a81ff013a00ba064c079007a00d42aa82030652032414282cd039a03640aa823d0ade09ca03cc03d006a155406480790a5a038e12f82c703fe0aaa03cc2470942130c03c858f05a5036606c860d143e07645ed40d99802077c5e44079806a09cc0648329094206a41338035007a091c2aa82030986138c163849702da0b7c17381cd090e0a1407380e100920fac07b805906ea036407180b900c2118c27a85eb0b2e0f5c28285a880c301e40278239046e019c26b803302aa09640308065036215146918529061e05bc62f415582aa1e5c24087948067095c0194067943e2fa41958be48067019c3038a4f13ca293405e803309a1095e12b81d504b327941068a2e84af2f2455b820d17f1091e2508035020a0ca42f384e5092e0ddc1f5810682ab1e643c787890f0e1a5c3c640c9806a09ba01ec0350aaa0894263811b007a032413782c919ba157c35f82bb04e60ab40718154807b00d42aa8247057a14aa01ac03d006a130c250401b88fe006a01ac58d059e161416584e909da128433f803508820e0a01ac58d059613b416785850942125412b826d00120a142748aa309da348408285990bb2348409182590652118c27d8035090a0b722ecc189066d1666091832902f601646528589005e114c2398035090a1ebc3e6871f0b321f2a01aca4f1462290450189e5145e291c01a8a52890b16fc0ec84848b7f2c0c0848b568b1b13a416782c909ca138406b855a859f161416784c30cc50b3e27482cb059e16342c7c4fd09d91636272855e8b0b06e4250455f88e21762165c4e904ce0b2c27384e30ab711b428144e989d20ca4082810689d309b43468110860f11fc2bd420b86e62aaa0f1c7cf0a0a1f4203ec6b10d4a19ec323860b00fa1aaa0edc495060d00d6105803483af2a1c0f181d703b628c20f1ca2903c6300211cca291826))))) (q (q (q (ReplayFast.packedGroup 6 0x1414193c7fb0fae0a543f0424d89a63472115c4d30a96153c115835904990a9645a89c90a2623c212ac0050dcd09360538243093e0f12115cd190c4a07f2109c3ef12b9081623e85ee8273001409c41cb9392071c4e2418b898a134c25083b709da09a422981ca829b05b400282cb029a14241a7416d8976134c1d584b31a0e27bc063413982721b442868509136e22d413b89c882731fe440087f3089604e20b5c7f9101a1ca43f987ab0f7a0dbc3ed4129825223ea09cc7f90fd21ca43d582a50f7904a64df827713a101fe47c887311d2234c47d81c3069a02345ff807f156900e64c1889f13261fa413b88da802f1dcc3c285b10edd00361388017053600041398cf5071a06f401c827f083a0034171864506be0ca41a2400d8cca33d4006829b000201f40868039071a003c0d2828502da04a40b5875f0f021e143b789470ec904a625884f702de04e4094416f859a0b2401784ed08c2140a0b6c1bd083a0004270806b09c60d1466084fd05a505ae27a85eb0b7a028c69a810b8a0a1dd2051c3b50ec501f62268433077a11dc0c482c90c2900e629183ab0067346468d82bf003300bc169400d801a028c66580150316320414d810a802f09c41398285053606940668001065600cc1c8800f037a040403e8255021a032c1db83ab027a005c0b5816d05ce006401c416b821a05aa01cc4c5007105b622a85a30b2a23dc64e816e82d7262c46d889f12fa05e43b2413d86ae272a065c1bd034a08ac1bd407d801e04f408081bd019a06940e483bd0cca08ac20e8aa306c6005c39680f905f6032c03e83990d0e081415740cb81f2005c17d89d112e20814495409781962652019c29b000206941428391001e06f4080803304aa043410984c5076e0eac27a85eb0b7a165c1ca82e7003200e6126816b064e13641cd816c803300e40218019012d0e561ca8455091e0ee62828984872b0e54646863e842706941158212806706940e483bd0cca08ac1b1841d006611a42c38635055e25cc3148a4904d611fc68281ed0b76155c2e68511054e106c66f403389ea17ac2de859700660eb404083c909ea17ac2cb84550b7a11ac1da8d350e861d6c3be865f0e750ed63bf82950eb90eb61978d3502c7278c0b18950865f022c4a9868f02c500ce27a85eb0b2e16f41ca832f01d60f5c1738032865f1dc414a8758806700cc1974395930234d44bf439185360e3624f8000865f253c0418956840b005c07c872d07ea26ac3b7895d08fa03ac102401793061fe445789bd133a1dcc0e180fd002d0cae138829b000209cc06681a5050a12b4195806d093e003c0de813d06c60dec05e82fb069e0cbc1fd87f3135e229c3b788e3141e070c0988b90869f0d3c42c40bd8d0214141c18d350b76173405e8401108e237c5c38996870710044d1437b842603bc17d834f06a20d5c50983778aca0ddc45789bd11d2194c4ce43778b9a16841bb8b8711261c3c4ae437790e61c3c471435791f626c4460878502f226fa1a7c9a511e226dc4e5877b069e259a109c4f50bd614142de85ab066634d4109433392c6267c4e189b311d60ccc3ba43518ff21fcc3d5872902f21ef2199c13117050cae1398271053612b412a83aa865302a42b04257900222d44e4803d0ef509560598d1883a7134c0da854b04ae074c12a422b8456041a12bc10704ae0eac1218d18864b262c1778966864723ec0458785072a26fa090c8b5134a23c409089308607242c49188cb125224f452180c3122d0a2620a89a482430a241e3826b0a3d012635d891680830124020812080eb24dc47b89cd131e22ec03a89cf0d6e09ac3044301860624da17fc783135e26f41d789c882df1e044dd89ab075e27120b0c7650ede340c3bd41378d6e0f5208bc117026e1adc1e9859b0b2a17042ab807505fe05ba06ec301065203746138167030a194416e40dd82c2037218ec08d11a50c5e47c8783135e26f445f896f06de2182187c9af132625bc19189c8860b23e43c189bd0a6222fa181c8f7056a22ea0c2c185139d0bfe17782dc80eb01d445d42fb92d6273c47b8781117626ec42e836f135501d64e788f700ea2172065c9930902032a17bc9af13260fbc4e4414d92d623dc3c088bb138a26ec42e808d02990b6616582d903c10bb6011820a85d724dc442893b1216245c465892912620bbc23e826b0792101c11d42e990e622ec40c88af170e230209bc89f1306264c4c788db05d21cb4135813680af10fc3498cf700ad045e41688851276242c46581171252197c49e42e9913e2654421807511b50b7e32782ef0c610b762468d1708fa274214fc47d078e0a7a038c2ab0a4201c20abc18f105a1d4c442890b1246055c04686e885b3051c0c786d102fa023454586d50a1204c447842d585de250a167c2a101321134219856d0a7210ac3398138859720b43a988851216248c465892906de24f2161c4a913550aee317893a856f1dbc1fd877a84eb27144dd89ab0b4a22ea0f0c82d10462064399839510a5074e1ab841681a3078402081d2803302a40684003987628c461980191802146c001410995b22b244f28ad715a60c5c55b402b93ca2a24084802a84cf13ec26a84b284bf141428386310d5a246c16c83b51259041e25d84d3020e09662768aa70755095e1dc83ad075609566488453018d041e11f8106848f) (ReplayFast.packedGroup 6 0x245a011c6d9050e008a03cc005015e097a02ec01d002e0024001800d01ce0174002825500fe01e41aa849f06360a1c1f8807f000a311428481e513920c444d2407f800a24c4442893b1246232c48b81ad127901e60028255050e00142fe82550da201e4129864f0a12023445a89c91586070c2878ab280f300141fb405d815e08aa00ec0090006003400e829300da008a020c293031e04740938b3c80470fdc0c780e10bfa193c0ab86d102fa0234550401d801a000c00480170d9a038421a80f5000a134c1ab84bb05f201e427f85070a0a1a443e1882710fa06ac02e40178012010400e8017029900760208009001a039c00e8023000a127c1f886d50c62329c2ca859f193a150409c89310ea6117c4654045800a230449e81290f09008e261824d03a60d941d583710486008c0fe401d80120074006404180120034036801d8c02039c2fe816d000a0b62004c0090006010400e80010cc6136c227843706950106004800d008a113403f8433089a169c16780f709421314020407f89b6128202cc093013101160048003001a039c02c81bd0cc633fc0e484bb0bfa00141b184a10526051c0f082cb02d606541be832304a6029c06a804480b3000c1374009871a002201cc0390ec9002602c8003001a039c2fe80090986192c0028293028e0b2c0b581e115520c8c12980450a1e080401d81ed00fe1d1201dcabb0076307a022cc2b158600ee1a681de8013003425e82a1049a0eac68380c709aa33fc29d4003801a0e44001829b0012000403e803b04fe01140648085021a088417983b2810b17f413680e101ce02ac0118203010a034c07f884310722134252886281ff06ac09b8bd303da03fa055c5fd04da038414280e7041a0ecc1a380270406021406980ab0292206443088230e66213413581c302fe03f4141812d0a2a15aa0a4c1ab01fe11fc09b81ed0ae904de47c8873072a238a07fc785136223044b8808d01fa29ea055c859116a272414480aa81a727344d588bb030a070c07e8b50810b049c40687db10021e643de8729010a02340f6817f059a2a7a064c29b007609fc0048001008a09b4070828501ce03fc08684f50bd617a42de85970aca0ca408380c901a5041e315850502e21b1207fc29b0012000401d827f008a10d410683b305c20f6a069c5050173215442388150ca62082041c4f50bd616f40d58d391a6a196a022c4bb09a6188c0b78023008a0ec41e0853309d60b4a01dc29b000209b4070828501ce00ec03684c5076e008c0868045010603bc05c80c303562d3c5f4828908b6119c5f685e3175d030e13a89bb11ee04c43c04083821a13d42f585bd0b2e020c06180c90a0a213c653883e819306ac69c8b4f1a6a0e92061c62b048e1414362408389ea17ac2cb85050fc2020c3f6404589a6096201dc29b00fa00041368285019214ec011810d088e041c27c80d3008a030c01d84e701b1032614d8001050a032409b82fb02d6034c1a7870907f626bc4d88d3906ee16ea069c0ef05f605ac0d5837a819303d414d826d00fa000414281370186011405e86810356012e2098401108d011614280c30bfa1804070837b01920b34163852709d60804022804a8193036465c80d319020cf41a080a906c2114c07f81d10192305a061c0c30287104c20087ec826f12ec2698cc7096612d41ec80b303fa009c1ae82410a4e10f207cc5050665030e27a85eb0b9e162c21185050ffe1f5c3db8b870fe902e61a8880080fb143c0e7824b0031005e0c5836e80070e44006826d01c20a14073829b001200040e4807d077a17f430080030a76008c18481cd020e0d8c101801702d60bec07c80b90b3617040508823109a11a443188390186214a05cca05026e0bbc4ae40a183560e6c16e4017802e11a42c38635055e18a452481ed028606ac0e18bbe802f13d42f585bd0b2e173c00b80a1029202e434d847f02aa1b0c6538331103905564198295107905260d583491a7234d41d682ef12d902861238162802f05540508a050fc61f4c19787b3170e1f7a001c29b0012000403e8601039217f41de832104da038414280e701ea10ec0a484db06fa06c4663802703261124227850109aa0e7c21b817b05920d14173800302d60bec00b827b1032208c39988631072214c07e8131069a2ce200bc18d06d207ac0d583490b76170c2e28c9d0a7e157410a81df041e005c3af420f99520c720efc773011a2582001c00303be083c2f584f5047a100413dc72f1096211440f8ca904f6024211ec4011091083e2de85ab041e02444f3420f90b620d442885b11091077e0c681df03560d242dd85c30b8a173429f855d06d210040f58215041e08f43b68757170e1d0211ec08d19522332107c957011a1d9a0efc33906d210040d188a31352269c4cc876b03860d340468ab4831b03640d1823c8007000c3c787170f0e1e443c484010319000e00181438802028205dc30b170d02863f587230fe21f540a187b4800708f40d18003021202ec10781df17922d3c5c685b701410e6e69c8490836332e40d88c80872b03f4055c1c301550d66002835907ed0dbe002863104aa1ab409c835f86be20b2143c2870ccd05ae0b5879886bf221449d8923119609ac23e84031a71072e28481cb10b10d6628488f10397072c4e5435783460eaa195c07b10021fcc1f787e88653)) (q (ReplayFast.packedGroup 6 0x23ca04ac63311b1006e3dc87b30f761c6c00d87b0812712041dd85f280ff0db4347828280bb0f245044039806a016c001803900ba001430f405d8006016c01a8039000a0174205809900fe030c049826b014d01fe001805b006a00e4002805d0816026467980e70a1201fa02ec0050d3a011409482b50602245c485893112460e1449e404591c623ec47b88f111b60e144694039800a31bc09a80390d6a0174022869d012a02ac439873f112622bc09885690cf902ae23f80ab01d209ac05e85b9127615cc18240e985de11fc47c88e311d2070c30e86870a3216ec1f1828a817b09ac24083310b72159c2d68141125204543a940ab91a61d7c4b7890b04ee258202ec005101a202c3d587bd0e521f243fc848104d604c413e403580b6000c01a805d19ba131c0368cff086a02f400a8263018e030c26780ab019a034c45388bf0e7e230444988af1a2215ea069c0cd01a603a408e82610b5e0bfa074c9b107f604f2069c9cb023a2722066c8f910e6047447d40ab900202ac3de40bd8006337421a84c719fe017401a80bd012b034c47b407d819a09ba02ec003006a016c0028015099a175c03e84c7046a098c5418105018e133c04a805d01d203e428288a91166228439c8307111903e61358505051e03e42f884f5070611fc2a1811d136a0f2c4d0411d88fe0a8c21640f98b9609841f389c681d303a445c88ab111e1cec45b8641114503a6340828f09ea17ac2d580f880bb050c02e85050fea1ffc39287d7060e1fb204ac61b045e141404a40c7898e000435f811d0782156c295409591ca23bc47688df0b26233a041c4130129016e00184c10106016c3258cdd071e134c05780e9018e0acc08e81230126187c094c26b0d5a049c024812d026e0bbc17b847d0c3a16ec2b285f30252122209bc21312cd04b613581270092193c16f84ef0ace0aec135847d0be608ec094c3c702e9049e40587f30fd20cac14f87da8247000c1c784d30982016c66e80c7023a020c05780e90c96097a08ec0790001044e28287d70fda120c3fe410b8a0a1f82063c4d306fe031a083c7b702e6233a07fc50511ad03a626981b90a9e196467940538c86263a026c6b51326262c3b2889f12fa08144c140378b0613d421185eb0bd2165c2d5856501ee091c08585970c7a0f4401b85ab01d2013411b88b0809b09ac026805304d6165c2b883d106620b6c17885810a4a03fc09882a7033607c207fc9b90dda0e2207bc98512fe1d841d7897680b7016c041800309823374269844703de03dc25083b709da0eac10b8a2281ef06e42a7837506c903d61e488dc81df141447540eb93261fa424e831303860a3428b828281ab263c4038781139a26ac45d81c304d6008414682c30b2a159414140398072245a02dc0030102016a064c77d07521daa02dc05b0006020c25084d3030613041de84ed04ba0eac2598217047214ec139405b8006060c26081b906ca1a7400081dd05ea0cfc1338479059a016a053c0ab0daa029c06440ab8f5602ac3fc40d39376201c3c089cd117609dc49b4099813223c2041c0030982188c04140cb84de06cc2654083800600d42608cff0106030c04080bd81260264307809904d61b5405580bd01931d4c3b7878307960e740a040bd81321b54053c5091276029c49140ab90161fcc39480a788fa171a04cc931136e20043bd81310549024e28688ca8107000c04180810125025620087688127130467f86610126141414780950a1609ac0d78507125a1d2c48d847d03860f2c27982790a2e0f941414095851e13d42f585e90ae215942858095013224b448d847d0d29026625b814102621dda04ac925028226d2049c5050a0e1f0a041c003006a130467f86ad0103000400a85b509a601e615f80b50d7d019e473870f11c101763fb87270f721fbc3d481790ff500d604a81b9006a288a01dc8431072213443182ef00670f1c0894017848e005c1e4851101020b443bf401781d61dc2004c7e30fee020439340038006005c000800900da127c331400d9002202c3d587bd0fe61fa4394880d0ff212041e385ee8013005c001800d04de048c02381a50aa600240738033071a06f40df8309075600ec02e832b00f215dc69a85c30b8a14fc2ce855d02c2020c03384651a060544426808d12b9019e4d284a512cd017602e807900ce34d42e185c50b3a15740b0808307fa0f4c1e3895c8107210c0b3865d12a901e60c2896b0f02273445d885d011a0822033c99513a20d4c4b8405d8fb6201c3f483fd101900ee02e832b0b060fe4237821f051e09ac282803b08fe34d40f685bb17e2307428883cf15250176282805d00f20a3c03388b311320ff445840798a0a13d42f585bd0b2e041c0418d3510ad01763eb87ff0fc20ff43fd403b8c722622019c01700060034137812300020024019849f037a0eac1d9836300ba030c0b5834f00f21c241fd88a712ba238c4d8828d03da00ea03cc003002e09bc000800d093e06f4004803307560ecc02e816b0186032c077813d051a0c5c44982e9061634e202ec003002e09bc000800d093e06f4004803307560ecc0d280bd002e0024001826f00660034000849f075606f41d980cb0047141400ec2990bd9005e0048017003a017403c8085004602bc1ac82548047007402e800d0006002400b80790046021649b87c906be) (q (ReplayFast.packedGroup 6 0xc186800c802b000c006801100260c3400d810d003a007c14c80230bd215942f585bd0a0a005200fc0230bd616f4010809501de2a34048881b05de207200dc003001a005e0798cf4802b02e400a8d3900e9005602b88b080270e340088003001a10e414d86a70026005466386e7006e021200ac0030e1a0032009c003001a10e4663800480230034001844d0852003414d805904e1003600185fb0006004c024804d001a007c1c68001094600540088045098e098c00b801b12de224c4b58971023a133c03c86bf0a060ec4229401b804e0f2400d82ef021a19a41e8838b13a1006e45d89cd139e09ac1468481069a156466785670b92006a00bc89f131e09ac00b401f802602040064017913e1ad407540118f561ef43ed87e90ff2201c018880a801b012402680130006007c0088039001a20e4421885310c6126c344885c801b00e400880030026013400f8049001a011400b804312de224c4b0895512d602b469c826b07921522021c01703da009c1a68043117627344c7826b09020f242e8404381760282013c0091375005e4b88995139e26fc2bb86828023000c009804d003e000466384f7071a134c25984b5016607f40088027002e0d743138240803f03cc22186f9003e036c021813f0c41010e021809a809b013422c8002809b004c0018a17000210fc0c38049009e112402688731126227c4578819114e161c02888c103da0d342d8840f0b5e16cc07385d30af20594257812f0bfd01460248819115e000c50b889f0f56177425e86831175013600180130002013c2278449009201cc50b86b50bba10fc0c3805103c609ac0d483bd0a7a132425d805b0d260acc142803b01d602842dd85c3193a15942ce84570099016e4dd898f034e26aa028c7e90ff2069c3f9404f877a14ba024c0030bf600e403d804f0092043414c80510a0a01744584051804617a42d085650a0a0144033826b00b50146028805784d6015a03dc0390092013c00e40778a0a1f842068326803b01ec282801d064d01d64c3829512c9019e08388d680bb226414a888c80b7016c14a896502be257a02dc97515260e8202bc99f07522702028c06711d5013e01c800301e6110c66884c7003e036c09f84090087010c675401f801e007a024c0030092004a026c26b0be60a0407e899a809300040398187077a14bc22784ff0a7900e61c68012806311f41e48196802700e400180050bf6004c018829b0d4e0bac024862d0d3211fc2848120806f072c02240318062000c0098459037a288a018c0390006001414d86a70bf6004c026845900ea003403e85dd087e0a4c1378363083a06940078aa30d1a00dc13880e701e2045c06e8469055e015c1de81b1038e056c043401380060a6c35385fb0072001426181a90bba1a8c076807d004e009400982d7093e0fc429b803119e606e403b403185260a6c51b8c09155200341018c4903aa07646108be103d20664119813f0202076c060838717562d84620803100a1013618189368073000c663843f02d900de46988f90f7a21cc47488fb03860d3460240358386096c69c402185220a643cd401b8892024a00bc309083a09ca006c80b0f561ef440687e90ff2013c3cc848107921532004c6b5137e26744db898306b62582001c00300b600d401c8015098e098c1c680c7099e002400b810d001a006c06a803704fe04f4026826101a6166c0104037806e227c45388c1128e224a01bc26b006e098408e859b061d00de4ca89b113a20f1c01b400d900e00343d587bd081609ac09340178012016c01a800300720e3400a8263018e133c2638c6f026a1ad400b801b01aa025c02e826108fe166c2a1826b0043229c010873e80bb022c4e8826b006f070c23e8cbe8037033447b40178fb61fe4403880d01121fa2004c039002a000c13180c7099e0e342638001064200d402d801b0012043402e80230bd617c42d5808f04fe005c04c8261115622c4112873a802f023c1b380230bd215942f885cb0bd616ac2cb820704d600dc130801701ed00de147826b00fe00dc1f38657004226b2047c0230be2023c04c82610c99008e01184f481331414459408f84d60a3c27a85eb0be217a42cb85cb0aca023c13080c907720ffc19689a6811f0a3c27a85e90aca17c42e585eb0b2e028c03f80ab004226a202ec01504c6031c267838d098e017407f808f04fe03bc07a82990421023e04c822e80bb141447740098036016c0018039071a098c2638001006a0cac05380bd0c36042c061827f076e017435f84cf001209ac04740c38226108a053c5050ffd006e02d80030072098c2638015000200d46378135018e127c26785010036029c06180e90b0e03e408a82610be213d414284fd0249045631e888f0e7622dc4558481072503e644d889711162254183873681d309ac14780f909ea17ac2f885e901d2165c130801681f318d408e82ae81d317c42f485cb04c21594049898c8187022c524826b051e13d42f585f10bd2165c2e5856500fe005c055c3e7052a25b2053c0a70156017405e80c304d61e7c38c87a30af61e92061c5430012098431a40bd88fe120440140098a22150c2ca8261001102ae3f287dd0e421f4c32087de814f1f9c40287d91012120c3f8401b8c52006c04c808b10d621a4437894710cd026614784f50be2172c04a826107fe) (ReplayFast.packedGroup 5 0xfc160801b1936097c3738011084e0ac2008c2a90022095a00dc4d309da02d42504017800607ec15584fd0969003626180030012288c0dc800d0c460a6c0f3400d801202bc00186750012288c00681bb036a12f431180b103721aa404f84d3007e153c15482e312d20384136810d002e05d4149829705320f0c3ce4017831e30245dc8ad1189a31145d5814509320912006c2ab09fa152a004c00d1446069400b801d0042009c00285fb098e128c004821715060a6c082810d052631241388b610066039c1cc8a2d07fa1272004c00d0042128c2638cdd000617ec5118017004e06cc095801d034a19d415882ab025e04cc0ac82c10052089c127826508ea0cdc00286b50036128405a8319006a00c400f857700a604dc16a8008806b1ad41a383a3089200cc004841f0b5a15f429a8d05061d00ce4b589bb069a273a00fc005003e1ad40188035001224ac2108893121600cc4b74035926e26ac4dd88bb139a319c019cc650aa216b2018c995131e260c69a89d50841009e001812b05fa13f41c04021803a005c001800d144606f40c886750bf612ec269803f0582128405a84ed04d20d74259401d802e000c0068a23087e11646638c7712d203c40a981bf055613fc160852108ed006e40687db100e1fa416a87f8802f003451181a9093e25a4070826d02ba14dc088400d92d2000c00681c900da006c0678017003a1314511804704da085c00286e7019e068c2fb810d055a075c27e834300dd0076006800300da25a4067801b002e0bb200dc69d00060034036896905da000c00684c509f225a406784d303f2153c24f837306ea03842768365193631ec1368110802f000c14d866e80231424008401582d234d2009c86103862062008c753127600f4442400d80060a6c138800d01c209bc0dc84a104e2033c0fb821d042e2a0c66e80470cea00440c7844701960f64172833d0221004667f83bd0bee13b427e82ac801b000c14d826f04e2033c0d0820b008e06fc269854f0986038424f8537001a063c088400d99fe14ec133835d047e1842001c0030bf6000c00683150006003400880150026007400d8017021a01140108893113e22ec4608947114d0086135802113a2273424889af0066264a010c28d04d6070c0108481004e00ec24081c3051a09ac0f680a1033e06ac01a85bb00c6017c0e0819d0aca173428882510be60a0c66f80df05720152013c98f13560b0c1e383cc804325c44e789b1053e265200fc98b138a272c4d2832507d9007600980150006003421c80110f561ef43cc880704d6006c406812703da03cc1f082e70e2604bc67582a7034a15cc2be82dc8037)))) (q (q (ReplayFast.packedGroup 4 0x1400182bd144200342bf803f0006001400682bd0cea0292006c0030012001451081a1057a0b4c006802f007e07fa006c5d5013a06241cb800d092611b2006c2bd0cea004c0e285028013000c00282bd144209bc1398009007e00342aa80e3003207fa006c003000a0e3415e800104e600242fe80e70baa04bc51081a30cea003c21a862300220b4c0bd8589005e32e400580d704420b9c19d84dd001a005c384801b003a0d242e1853f02960ada00ec9c507f626aa00dc7f307f6200200bc0d902121ca43ed808d0f31003600686810286012c04180610691003606c8023074e0032008c43709be1142007c22d0ba9003628287930e4a053c3eb40098baa02741164005800600240c08005098e000c14d8271001e288c0db8011001a002429d85f703ea129c27e80170941003e0028235001100160068005001d004e08c82aa800b01b40068005001f0a6c3314007901a1f6c40387e904461fca002c00300120034511800f020219940de86a900220014081829b037e0aac14982c109fe188c1bc8007015209a42b68c8100e20104087815702fa1bbc00940178cea13e427680b505820ab4212850280230034004800300221304057801b036e005a00dc0d104e5004600480af0976000c004800d1446199435486750c96188c00b8047198e) (ReplayFast.packedGroup 3 0x19d414e8009040e07dc00681a50372085c30182d3050a09b466080c709b20cdc08f80b7001e043453c8011021a121403b8006802328c450181770461003e0018675000a002400681b91442087410b8603057a0b4c66080c7066e02dc26c811f0abe17540008249099e09b410d81a503ee081c072812f034607ac19082c5053a08d409d8453004a01ac007801104ea00544e583fb136100463408413002a0e0a007ca790026003c00887da80272a6c24289f3148e28c45018a53018a03ec118401180ca003e015800f149e0dac526400f805a177c2df836b017e30da006c0090006001415e82730a5608a408d40098012)) (q (ReplayFast.packedGroup 2 0xaf40038009081631bc266810d00020cd4295400198de28840f9840b03ee081c1b3800106420af42ea82c5053a09cc10d821705a633042c48453001604ec05b8637004a29e418f80110056004c2b1851d00d1002615e8a2100da072413f803f01660bb46708272800f000c00285d501ca28840d182bd058a) (q (ReplayFast.packedGroup 1 0x1451082bd0002001c2f085dd043232da003c003000a000415e8007007e0642003c003000a000415e8675014a32da000c003000a17540728a210346) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18458 : (runProg 6 (evenMask 217) (s18458,get4 s18458 0) p18458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h94 h108 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18458 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5176 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,Z6757,Z1073,Z1073⟩,⟨(R u12 Z2252 12),(R Z7584 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5438 u91 91) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u59 59),Z6906,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u57 Z2518 57),(R Z4386 u107 107)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5596 u124 124),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1759,Z7100,Z1759,Z1759⟩,(R u127 Z3257 127),(R Z4666 u124 124)⟩,⟨⟨Z774,Z5764,Z774,Z774⟩,⟨Z1973,(R Z7303 u108 108),Z1973,Z1973⟩,Z3639,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,Z6806,Z1121,Z1121⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7648 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u7 Z317 7),(R (R Z5474 u91 91) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1464,Z6936,Z1464,Z1464⟩,(R (R u116 (R (R Z2716 u84 84) u115 115) 116) u124 124),(R Z4462 u124 124)⟩,⟨⟨(R u12 Z561 12),(R Z5621 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1818,Z7155,Z1818,Z1818⟩,Z3372,(R Z4911 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5797 u107 107) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),Z7347,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3716,(R (R Z5092 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5273,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z6859 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2391 126),(R Z7744 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u7 Z341 7),(R (R Z5504 u91 91) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u127 Z1594 127),(R Z6978 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2807 126),Z4530⟩,⟨⟨Z652,(R Z5663 u107 107),Z652,Z652⟩,⟨(R u116 Z1860 116),(R Z7198 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3458,(R Z4970 u107 107)⟩,⟨⟨Z922,(R Z5838 u115 115),Z922,Z922⟩,⟨(R u120 Z2075 120),Z7490,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3780,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5305 u115 115) u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1222,Z6889,Z1222,Z1222⟩,⟨(R u64 Z2471 64),Z7824,(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R Z4318 u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5553 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),Z7041,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨Z696,(R Z5730 u124 124),Z696,Z696⟩,⟨Z1921,(R Z7253 u108 108),Z1921,Z1921⟩,Z3546,Z5015⟩,⟨⟨Z984,Z6725,Z984,Z984⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7527 u108 108),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3839,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5183 u84 84) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6767,Z1077,Z1077⟩,⟨Z2256,(R Z7593 u108 108),Z2256,Z2256⟩,Z4068⟩,⟨⟨Z263,(R (R Z5452 u91 91) u124 124),Z263,Z263⟩,⟨(R u12 Z1400 12),(R Z6913 u108 108),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4400⟩,⟨⟨(R u12 Z548 12),Z5604,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1763,Z7120,Z1763,Z1763⟩,(R u64 (R u62 Z3280 62) 64),Z4680⟩,⟨⟨Z804,Z5770,Z804,Z804⟩,⟨(R u7 Z1984 7),Z7311,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3647,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5241,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u94 94),(R Z6814 u108 108),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2336,(R Z7674 u108 108),Z2336,Z2336⟩,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z322 71),(R Z5481 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,Z6950,Z1487,Z1487⟩,(R (R Z2740 u54 54) u61 61),(R Z4478 u107 107)⟩,⟨⟨(R u12 Z565 12),(R Z5630 u124 124),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1823,(R Z7167 u108 108),Z1823,Z1823⟩,Z3382,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z876,(R Z5803 u107 107),Z876,Z876⟩,⟨(R Z2053 u56 56),Z7357,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3733,(R (R Z5096 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5279 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z6866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R Z7755 u108 108),Z2401,Z2401⟩,Z4212⟩,⟨⟨(R u71 Z362 71),Z5517,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1638,(R Z6988 u108 108),Z1638,Z1638⟩,(R u126 Z2815 126),(R Z4548 u124 124)⟩,⟨⟨Z663,(R (R Z5678 u107 107) u124 124),Z663,Z663⟩,⟨Z1874,Z7205,Z1874,Z1874⟩,Z3498,(R Z4982 u107 107)⟩,⟨⟨Z943,(R (R Z5845 u115 115) u124 124),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z7497 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3786,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5421 u91 91),Z164,Z164⟩,⟨(R Z1229 u84 84),Z6893,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2476 u46 46),(R Z4340 u91 91)⟩,⟨⟨Z447,(R Z5564 u124 124),Z447,Z447⟩,⟨Z1723,(R Z7049 u108 108),Z1723,Z1723⟩,(R u120 Z2920 120),Z4624⟩,⟨⟨(R Z703 u94 94),(R Z5738 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1925,(R Z7268 u108 108),Z1925,Z1925⟩,Z3575,(R Z5022 u107 107)⟩,⟨⟨(R Z995 u52 52),Z6733,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2207,(R Z7557 u108 108),Z2207,Z2207⟩,Z3858,(R (R Z5155 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5212 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6783,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u12 Z2260 12),Z7613,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z4092⟩,⟨⟨Z269,(R Z5460 u91 91),Z269,Z269⟩,⟨(R u12 Z1404 12),Z6920,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u116 Z2598 116),(R Z4416 u124 124)⟩,⟨⟨(R u12 Z552 12),Z5610,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1773,(R Z7141 u108 108),Z1773,Z1773⟩,Z3321,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5779 u115 115),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u7 Z1995 7),Z7326,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3668,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5256 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z6835 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7713,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z329 71),(R Z5488 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6959,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2761,Z4500⟩,⟨⟨Z609,(R Z5636 u124 124),Z609,Z609⟩,⟨Z1831,Z7176,Z1831,Z1831⟩,Z3427,Z4931⟩,⟨⟨(R Z888 u26 26),(R (R Z5812 u107 107) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u120 Z2062 120),Z7411,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3739,(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5286,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1183,Z6875,Z1183,Z1183⟩,⟨(R u127 Z2441 127),(R Z7793 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4224⟩,⟨⟨(R u71 Z366 71),Z5538,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6997 u108 108),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2848 u56 56),Z4564⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5711,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1894,Z7215,Z1894,Z1894⟩,Z3510,Z4987⟩,⟨⟨Z971,(R (R Z5864 u115 115) u124 124),Z971,Z971⟩,⟨(R (R Z2157 u46 46) u58 58),Z7507,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3805,(R (R Z5136 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5427 u91 91),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z6897 u108 108),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2495,(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R u90 Z483 90),(R Z5570 u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1735,Z7060,Z1735,Z1735⟩,(R u57 Z2946 57),Z4636⟩,⟨⟨(R u7 Z713 7),(R Z5748 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1951,(R Z7279 u108 108),Z1951,Z1951⟩,Z3591,Z5030⟩,⟨⟨Z1046,Z6743,Z1046,Z1046⟩,⟨Z2244,Z7568,Z2244,Z2244⟩,Z3862,(R (R Z5161 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5220 u91 91) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,Z6794,Z1106,Z1106⟩,⟨Z2310,(R Z7627 u108 108),Z2310,Z2310⟩,Z4108⟩,⟨⟨Z295,(R Z5466 u91 91),Z295,Z295⟩,⟨(R u12 Z1414 12),Z6926,(R u12 Z1414 12),(R u12 Z1414 12)⟩,Z2632,Z4442⟩,⟨⟨(R u12 Z556 12),(R Z5617 u107 107),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1792,(R Z7148 u108 108),Z1792,Z1792⟩,Z3341,(R (R Z4906 u84 84) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5790 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),Z7334,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3710,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5266 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R Z6852 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),(R Z7727 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5495 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1565,Z6971,Z1565,Z1565⟩,(R (R Z2770 u113 113) u125 125),(R Z4518 u107 107)⟩,⟨⟨(R Z646 u79 79),(R Z5643 u115 115),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1843 u52 52),Z7182,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3451,(R Z4959 u91 91)⟩,⟨⟨(R u90 Z908 90),(R Z5823 u115 115),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u120 Z2070 120),(R Z7449 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3763,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5296 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1206 u56 56),Z6885,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2461,(R Z7808 u108 108),Z2461,Z2461⟩,Z4240⟩,⟨⟨Z387,Z5547,Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z7033 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4584 u124 124)⟩,⟨⟨Z687,(R Z5718 u107 107),Z687,Z687⟩,⟨Z1911,Z7227,Z1911,Z1911⟩,Z3524,Z5004⟩,⟨⟨Z976,Z6719,Z976,Z976⟩,⟨Z2180,Z7517,Z2180,Z2180⟩,Z3830,(R Z5144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5433 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1347,Z6902,Z1347,Z1347⟩,(R (R Z2505 u108 108) u128 128),(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u12 Z496 12),(R (R Z5579 u115 115) u124 124),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1749,Z7072,Z1749,Z1749⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4652⟩,⟨⟨(R u7 Z723 7),(R (R Z5756 u107 107) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1963,Z7294,Z1963,Z1963⟩,Z3596,Z5038⟩,⟨⟨Z1064,Z6749,Z1064,Z1064⟩,⟨Z2248,(R Z7574 u108 108),Z2248,Z2248⟩,Z3875,(R (R Z5170 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5178 u84 84) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1074,(R Z6760 u108 108),Z1074,Z1074⟩,⟨Z2253,Z7589,Z2253,Z2253⟩,(R Z4052 u84 84)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5439 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u59 59),Z6909,(R Z1365 u59 59),(R Z1365 u59 59)⟩,(R u57 Z2521 57),Z4392⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5599 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1760,(R Z7103 u108 108),Z1760,Z1760⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4668 u124 124)⟩,⟨⟨(R u12 Z777 12),(R Z5766 u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1974,Z7307,Z1974,Z1974⟩,Z3642,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5233 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),Z6807,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2323,Z7654,Z2323,Z2323⟩,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u71 Z318 71),(R (R Z5475 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6937,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2719,(R Z4464 u124 124)⟩,⟨⟨(R u12 Z562 12),(R (R Z5623 u107 107) u124 124),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1819,Z7158,Z1819,Z1819⟩,Z3373,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5798 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2024,(R Z7349 u108 108),Z2024,Z2024⟩,Z3718,(R (R (R Z5093 u84 84) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5275 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z6860,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2393 126),Z7749,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u7 Z343 7),Z5514,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6982,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,(R u126 (R u120 Z2809 120) 126),Z4532⟩,⟨⟨Z653,Z5665,Z653,Z653⟩,⟨(R u116 Z1863 116),Z7202,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3477,Z4973⟩,⟨⟨Z926,Z5839,Z926,Z926⟩,⟨(R u120 Z2076 120),Z7491,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3782,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5308 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u120 Z1223 120),Z6890,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2472,(R Z7827 u108 108),Z2472,Z2472⟩,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z418 65),(R (R Z5557 u107 107) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),Z7043,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4606 u107 107)⟩,⟨⟨(R Z699 u94 94),Z5732,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1922,(R Z7261 u108 108),Z1922,Z1922⟩,Z3550,Z5017⟩,⟨⟨Z987,Z6726,Z987,Z987⟩,⟨Z2194,Z7547,Z2194,Z2194⟩,Z3840,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z6770,Z1079,Z1079⟩,⟨(R u12 Z2257 12),(R Z7601 u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z4076⟩,⟨⟨Z266,(R Z5454 u91 91),Z266,Z266⟩,⟨Z1401,Z6917,Z1401,Z1401⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4404 u115 115)⟩,⟨⟨(R u12 Z549 12),(R Z5606 u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1764,Z7121,Z1764,Z1764⟩,Z3317,(R Z4686 u124 124)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5772 u124 124),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u7 Z1987 7),Z7314,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3649,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5242 u115 115),Z35,Z35⟩,⟨(R Z1128 u94 94),Z6818,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7691,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z5482 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6953,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z4484⟩,⟨⟨(R u12 Z566 12),Z5632,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1825,Z7173,Z1825,Z1825⟩,Z3384,Z4926⟩,⟨⟨Z877,(R (R Z5805 u107 107) u124 124),Z877,Z877⟩,⟨(R Z2055 u56 56),(R Z7358 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3735,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5281 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z6869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,(R Z7759 u108 108),Z2402,Z2402⟩,Z4216⟩,⟨⟨(R u71 Z363 71),(R Z5519 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1640,Z6993,Z1640,Z1640⟩,(R u126 Z2816 126),(R Z4554 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5691 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1877,Z7206,Z1877,Z1877⟩,Z3500,Z4984⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5848 u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z7501,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3789,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5422 u91 91) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z6894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2482,(R Z4342 u91 91)⟩,⟨⟨(R u12 Z453 12),Z5566,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1724,Z7055,Z1724,Z1724⟩,(R u120 (R u116 Z2923 116) 120),Z4626⟩,⟨⟨(R Z704 u94 94),(R Z5741 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1928,Z7273,Z1928,Z1928⟩,Z3578,(R Z5023 u107 107)⟩,⟨⟨Z1023,Z6738,Z1023,Z1023⟩,⟨(R Z2210 u59 59),Z7560,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3859,(R (R Z5157 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5214 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6786,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u12 Z2261 12),(R Z7614 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z4096⟩,⟨⟨Z270,(R (R Z5462 u91 91) u124 124),Z270,Z270⟩,⟨(R u12 Z1411 12),Z6921,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u116 Z2599 116),Z4422⟩,⟨⟨(R u12 Z553 12),Z5611,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1787,Z7145,Z1787,Z1787⟩,Z3326,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z811,(R (R Z5781 u115 115) u124 124),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z7328 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3691,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5260,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z6841,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2377 126),(R Z7714 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u71 Z332 71),(R Z5490 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z6961,Z1553,Z1553⟩,(R (R Z2766 u113 113) u125 125),(R Z4506 u124 124)⟩,⟨⟨Z631,(R Z5638 u115 115),Z631,Z631⟩,⟨Z1833,Z7177,Z1833,Z1833⟩,Z3433,(R Z4935 u124 124)⟩,⟨⟨(R u90 Z895 90),Z5817,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u120 Z2064 120),Z7413,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3741,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5290 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R Z6878 u108 108),Z1193,Z1193⟩,⟨(R (R Z2449 u79 79) u107 107),Z7798,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z4226⟩,⟨⟨(R u71 Z367 71),(R Z5540 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7018 u108 108),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u127 (R u120 Z2853 120) 127),(R Z4570 u115 115)⟩,⟨⟨Z679,Z5713,Z679,Z679⟩,⟨Z1898,Z7217,Z1898,Z1898⟩,Z3512,(R Z4989 u124 124)⟩,⟨⟨Z972,Z6713,Z972,Z972⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7508 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3806,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5429 u91 91) u124 124),Z194,Z194⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z6898,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R (R Z2501 u108 108) u128 128),(R Z4354 u91 91)⟩,⟨⟨(R u90 Z485 90),(R Z5572 u115 115),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1740,(R Z7064 u108 108),Z1740,Z1740⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z4642 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5753 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1952,(R Z7283 u108 108),Z1952,Z1952⟩,Z3593,(R Z5034 u124 124)⟩,⟨⟨Z1051,(R Z6744 u108 108),Z1051,Z1051⟩,⟨Z2245,Z7569,Z2245,Z2245⟩,Z3863,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z6795,Z1108,Z1108⟩,⟨Z2313,(R Z7639 u108 108),Z2313,Z2313⟩,(R Z4114 u124 124)⟩,⟨⟨Z296,(R Z5467 u91 91),Z296,Z296⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R Z6928 u108 108),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124)⟩,(R (R Z2635 u52 52) u59 59),Z4446⟩,⟨⟨(R u12 Z557 12),(R Z5618 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1815 u107 107) u115 115),Z7151,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z3351,(R Z4907 u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z5791 u107 107) u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2018 71),Z7337,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3712,(R (R Z5088 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5268 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z6856,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2386 126),(R Z7729 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u7 Z337 7),(R (R Z5497 u91 91) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1577 u63 63),Z6972,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 (R u120 Z2800 120) 126),Z4524⟩,⟨⟨(R Z647 u79 79),(R (R Z5645 u115 115) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u116 Z1847 116),Z7190,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3452,(R Z4960 u91 91)⟩,⟨⟨(R u90 Z910 90),(R Z5826 u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2071,(R Z7470 u108 108),Z2071,Z2071⟩,Z3775,(R Z5111 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5299,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,Z6886,Z1210,Z1210⟩,⟨(R u64 Z2462 64),(R Z7812 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,(R Z4246 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z5549 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1669 1),Z7037,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4590 u107 107)⟩,⟨⟨Z689,(R Z5719 u107 107),Z689,Z689⟩,⟨Z1914,Z7232,Z1914,Z1914⟩,Z3528,Z5006⟩,⟨⟨Z978,Z6720,Z978,Z978⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R Z7518 u108 108),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,Z3833,(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5434 u91 91) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1349,Z6903,Z1349,Z1349⟩,(R (R Z2506 u108 108) u128 128),Z4376⟩,⟨⟨(R u12 Z499 12),(R Z5582 u124 124),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1752,Z7073,Z1752,Z1752⟩,(R u127 (R u123 Z3254 123) 127),(R Z4654 u115 115)⟩,⟨⟨Z758,(R Z5757 u107 107),Z758,Z758⟩,⟨Z1965,Z7295,Z1965,Z1965⟩,Z3606,(R Z5040 u124 124)⟩,⟨⟨Z1067,Z6752,Z1067,Z1067⟩,⟨(R u12 Z2249 12),Z7577,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3881,(R Z5172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5179 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,Z6765,Z1075,Z1075⟩,⟨Z2254,Z7591,Z2254,Z2254⟩,Z4056⟩,⟨⟨Z247,(R (R Z5441 u91 91) u124 124),Z247,Z247⟩,⟨Z1394,Z6911,Z1394,Z1394⟩,(R u57 Z2522 57),Z4394⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z5601,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1761,Z7107,Z1761,Z1761⟩,(R u64 (R u62 Z3276 62) 64),(R Z4676 u115 115)⟩,⟨⟨Z798,Z5768,Z798,Z798⟩,⟨Z1976,Z7308,Z1976,Z1976⟩,Z3644,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5238 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),Z6808,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2325,Z7659,Z2325,Z2325⟩,(R Z4136 u84 84)⟩,⟨⟨(R u71 Z319 71),(R (R Z5477 u91 91) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6942 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2731,Z4472⟩,⟨⟨(R u12 Z563 12),Z5625,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1820,(R Z7159 u108 108),Z1820,Z1820⟩,Z3375,(R Z4914 u84 84)⟩,⟨⟨Z864,(R (R Z5800 u107 107) u124 124),Z864,Z864⟩,⟨Z2030,Z7354,Z2030,Z2030⟩,Z3719,(R (R Z5094 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5277 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2394 126),(R Z7750 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4200⟩,⟨⟨(R u7 Z344 7),Z5515,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,Z6983,Z1606,Z1606⟩,(R u126 (R u120 Z2812 120) 126),Z4540⟩,⟨⟨Z654,(R Z5670 u124 124),Z654,Z654⟩,⟨(R Z1866 u108 108),Z7203,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3488,(R Z4977 u124 124)⟩,⟨⟨Z938,(R Z5841 u124 124),Z938,Z938⟩,⟨Z2078,Z7492,Z2078,Z2078⟩,Z3783,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5418 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u120 Z1224 120),Z6891,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u64 Z2473 64),(R Z4328 u91 91)⟩,⟨⟨(R u65 Z424 65),Z5559,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7045,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R Z701 u94 94),(R Z5733 u115 115),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1923,Z7266,Z1923,Z1923⟩,Z3572,(R Z5019 u124 124)⟩,⟨⟨(R Z992 u52 52),(R Z6727 u108 108),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2196,(R Z7548 u108 108),Z2196,Z2196⟩,Z3841,(R (R Z5152 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5188 u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R Z6775 u108 108),Z1082,Z1082⟩,⟨(R u12 Z2258 12),Z7607,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z4080⟩,⟨⟨Z267,(R Z5457 u91 91),Z267,Z267⟩,⟨(R u12 Z1402 12),Z6918,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R (R Z2585 u54 54) u58 58),Z4408⟩,⟨⟨(R u12 Z550 12),(R Z5608 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1765,(R Z7124 u108 108),Z1765,Z1765⟩,Z3318,(R Z4688 u124 124)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5774 u115 115),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u7 Z1990 7),(R Z7316 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3656,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5245 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z6820,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7693 u108 108),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u71 Z326 71),(R Z5484 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6954,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z4486⟩,⟨⟨(R u12 Z569 12),(R Z5633 u115 115),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1827,Z7174,Z1827,Z1827⟩,Z3385,Z4927⟩,⟨⟨Z883,(R (R Z5807 u107 107) u115 115),Z883,Z883⟩,⟨(R u120 Z2059 120),Z7399,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3737,(R Z5102 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5283 u107 107) u124 124),Z88,Z88⟩,⟨(R u71 Z1174 71),(R Z6870 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u127 Z2430 127),(R Z7765 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z364 71),(R Z5533 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1649,Z6995,Z1649,Z1649⟩,(R u126 Z2818 126),Z4560⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5696 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1879,Z7207,Z1879,Z1879⟩,Z3505,Z4985⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5855 u115 115) u124 124),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z2136,Z7503,Z2136,Z2136⟩,Z3801,(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5424 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z1328 90),Z6895,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2484,(R Z4344 u91 91)⟩,⟨⟨(R u90 Z472 90),(R Z5567 u115 115),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1726,Z7056,Z1726,Z1726⟩,(R (R u120 Z2928 120) u128 128),Z4627⟩,⟨⟨(R u7 Z707 7),(R Z5743 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R Z7274 u108 108),Z1931,Z1931⟩,Z3579,(R Z5025 u107 107)⟩,⟨⟨Z1032,Z6740,Z1032,Z1032⟩,⟨(R Z2212 u59 59),(R Z7561 u108 108),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3860,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5215 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6789 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u12 Z2262 12),(R Z7619 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z4100⟩,⟨⟨Z288,(R (R Z5464 u91 91) u107 107),Z288,Z288⟩,⟨Z1412,Z6922,Z1412,Z1412⟩,(R u116 Z2602 116),Z4426⟩,⟨⟨(R u12 Z554 12),Z5613,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1788,Z7146,Z1788,Z1788⟩,Z3337,(R Z4716 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5784 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z7332,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3707,(R (R Z5068 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z6843,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2380 126),(R Z7719 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5492 u91 91) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1554,Z6965,Z1554,Z1554⟩,(R (R Z2767 u113 113) u125 125),(R Z4508 u124 124)⟩,⟨⟨Z635,Z5639,Z635,Z635⟩,⟨Z1836,Z7178,Z1836,Z1836⟩,Z3437,(R Z4953 u91 91)⟩,⟨⟨(R u90 Z899 90),(R Z5818 u115 115),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2067,(R Z7419 u108 108),Z2067,Z2067⟩,Z3756,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5293 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R Z6880 u108 108),Z1203,Z1203⟩,⟨Z2454,(R Z7799 u108 108),Z2454,Z2454⟩,Z4228⟩,⟨⟨(R u71 Z368 71),(R Z5542 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7023 u108 108),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u120 Z2854 120),Z4576⟩,⟨⟨Z682,(R Z5715 u124 124),Z682,Z682⟩,⟨Z1902,Z7221,Z1902,Z1902⟩,Z3515,(R Z5000 u124 124)⟩,⟨⟨Z973,Z6715,Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),Z7511,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3823,(R (R Z5139 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5431 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6900,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R (R Z2503 u108 108) u128 128),(R Z4356 u91 91)⟩,⟨⟨(R u90 Z486 90),Z5573,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1741,Z7069,Z1741,Z1741⟩,(R (R (R Z3095 u52 52) u58 58) u59 59),(R Z4644 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5754 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1955,(R Z7287 u108 108),Z1955,Z1955⟩,Z3594,Z5036⟩,⟨⟨Z1054,Z6745,Z1054,Z1054⟩,⟨(R u12 Z2246 12),Z7572,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3866,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5225,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,Z6797,Z1109,Z1109⟩,⟨(R (R Z2316 u46 46) u61 61),Z7644,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R Z4116 u124 124)⟩,⟨⟨Z297,(R Z5469 u91 91),Z297,Z297⟩,⟨Z1447,Z6933,Z1447,Z1447⟩,(R (R Z2637 u52 52) u59 59),(R Z4450 u115 115)⟩,⟨⟨(R u12 Z558 12),(R Z5619 u107 107),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7153,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3353,(R Z4908 u84 84)⟩,⟨⟨Z833,(R (R Z5794 u107 107) u124 124),Z833,Z833⟩,⟨(R u71 Z2019 71),Z7338,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3713,(R (R Z5089 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5269,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),Z6857,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2388 126),Z7742,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u7 Z338 7),(R (R Z5499 u91 91) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 Z1583 127),Z6974,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 Z2803 126),Z4526⟩,⟨⟨Z650,(R Z5648 u124 124),Z650,Z650⟩,⟨(R u116 Z1854 116),Z7192,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3454,(R Z4962 u91 91)⟩,⟨⟨(R Z913 u84 84),(R (R Z5830 u115 115) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z2073 120),(R Z7479 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3776,(R (R Z5113 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5301 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1212 120),Z6887,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2463,Z7822,Z2463,Z2463⟩,(R Z4248 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5551 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z7038,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4594 u107 107)⟩,⟨⟨Z691,(R (R Z5723 u107 107) u124 124),Z691,Z691⟩,⟨Z1919,(R Z7234 u108 108),Z1919,Z1919⟩,Z3534,Z5008⟩,⟨⟨Z981,Z6721,Z981,Z981⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),Z7522,(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,Z3835,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5436 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z6904,Z1358,Z1358⟩,(R u57 Z2509 57),Z4380⟩,⟨⟨(R u12 Z503 12),(R Z5589 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1755,(R Z7078 u108 108),Z1755,Z1755⟩,(R u127 (R u123 Z3255 123) 127),Z4658⟩,⟨⟨(R u12 Z770 12),(R (R Z5759 u107 107) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1968,Z7296,Z1968,Z1968⟩,Z3620,(R Z5042 u115 115)⟩,⟨⟨Z1070,Z6754,Z1070,Z1070⟩,⟨Z2250,Z7578,Z2250,Z2250⟩,Z3898,(R (R Z5173 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5181 u84 84) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z6766,Z1076,Z1076⟩,⟨(R u12 Z2255 12),Z7592,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z4064 u91 91)⟩,⟨⟨Z261,(R Z5450 u91 91),Z261,Z261⟩,⟨Z1399,Z6912,Z1399,Z1399⟩,Z2560,Z4396⟩,⟨⟨(R u12 Z547 12),Z5602,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1762,Z7110,Z1762,Z1762⟩,(R u64 (R u62 Z3277 62) 64),Z4678⟩,⟨⟨Z800,(R Z5769 u115 115),Z800,Z800⟩,⟨(R u7 Z1981 7),Z7309,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3645,(R (R Z5058 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5240,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),Z6811,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2330,(R Z7663 u108 108),Z2330,Z2330⟩,(R Z4138 u84 84)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6947,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2735,Z4474⟩,⟨⟨(R u12 Z564 12),Z5626,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1822,(R Z7163 u108 108),Z1822,Z1822⟩,Z3378,(R Z4915 u84 84)⟩,⟨⟨Z871,(R (R Z5802 u107 107) u115 115),Z871,Z871⟩,⟨Z2041,Z7356,Z2041,Z2041⟩,Z3721,(R (R Z5095 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5278 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z6865 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2396,Z7754,Z2396,Z2396⟩,Z4208⟩,⟨⟨(R u71 Z361 71),(R Z5516 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1637,Z6987,Z1637,Z1637⟩,(R u126 (R u120 Z2813 120) 126),(R Z4546 u124 124)⟩,⟨⟨Z657,(R Z5673 u107 107),Z657,Z657⟩,⟨Z1871,Z7204,Z1871,Z1871⟩,Z3489,Z4979⟩,⟨⟨Z940,(R Z5843 u115 115),Z940,Z940⟩,⟨(R u57 Z2086 57),Z7493,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3784,(R Z5123 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5420 u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u120 Z1228 120),Z6892,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u64 Z2474 64),(R Z4330 u91 91)⟩,⟨⟨Z440,Z5560,Z440,Z440⟩,⟨Z1712,Z7047,Z1712,Z1712⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R Z702 u94 94),(R Z5736 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1924,Z7267,Z1924,Z1924⟩,Z3574,(R Z5021 u107 107)⟩,⟨⟨(R Z994 u52 52),Z6731,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2198,Z7551,Z2198,Z2198⟩,Z3854,(R Z5153 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5209 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z6781,Z1088,Z1088⟩,⟨Z2259,(R Z7608 u108 108),Z2259,Z2259⟩,(R Z4088 u107 107)⟩,⟨⟨Z268,(R Z5458 u91 91),Z268,Z268⟩,⟨Z1403,Z6919,Z1403,Z1403⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4414 u124 124)⟩,⟨⟨(R u12 Z551 12),Z5609,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1766,(R Z7133 u108 108),Z1766,Z1766⟩,Z3319,(R Z4696 u115 115)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5777 u124 124),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u7 Z1993 7),Z7320,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3658,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5251,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z6825 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2345 u125 125),(R Z7708 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z328 71),(R (R Z5486 u91 91) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6955 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),(R Z4494 u115 115)⟩,⟨⟨Z599,Z5634,Z599,Z599⟩,⟨Z1829,Z7175,Z1829,Z1829⟩,Z3388,(R Z4928 u107 107)⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5809 u107 107) u115 115) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2061,(R Z7407 u108 108),Z2061,Z2061⟩,Z3738,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5285,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z6874 u108 108),Z1182,Z1182⟩,⟨(R u127 Z2435 127),(R Z7778 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u71 Z365 71),Z5535,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6996,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2825,Z4562⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5709,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1888,(R Z7211 u108 108),Z1888,Z1888⟩,Z3509,(R Z4986 u115 115)⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5858 u124 124),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z2138,Z7506,Z2138,Z2138⟩,Z3803,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5425 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z6896,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2489,(R Z4348 u91 91)⟩,⟨⟨(R u90 Z476 90),Z5568,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,Z7059,Z1729,Z1729⟩,(R u57 Z2945 57),Z4628⟩,⟨⟨(R u7 Z710 7),(R (R Z5745 u115 115) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,Z7278,Z1937,Z1937⟩,Z3589,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z1044,Z6741,Z1044,Z1044⟩,⟨Z2243,Z7567,Z2243,Z2243⟩,Z3861,(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5218 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z6793,Z1103,Z1103⟩,⟨Z2295,(R Z7623 u108 108),Z2295,Z2295⟩,(R Z4104 u115 115)⟩,⟨⟨Z294,(R Z5465 u91 91),Z294,Z294⟩,⟨(R u12 Z1413 12),Z6923,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R (R Z2611 u113 113) u122 122),Z4430⟩,⟨⟨(R u12 Z555 12),(R Z5615 u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1791,Z7147,Z1791,Z1791⟩,Z3339,(R Z4904 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5789 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),Z7333,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3708,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5264,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z6844 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2382 126),(R Z7723 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4164 u84 84)⟩,⟨⟨Z334,(R (R Z5494 u91 91) u115 115),Z334,Z334⟩,⟨Z1564,(R Z6967 u108 108),Z1564,Z1564⟩,(R Z2769 u125 125),Z4516⟩,⟨⟨Z644,(R Z5641 u124 124),Z644,Z644⟩,⟨(R Z1842 u52 52),Z7179,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3439,(R Z4956 u91 91)⟩,⟨⟨(R u90 Z907 90),(R Z5821 u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u120 Z2068 120),Z7434,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3759,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5294,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),Z6884,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2459,Z7800,Z2459,Z2459⟩,(R Z4234 u115 115)⟩,⟨⟨(R u71 Z369 71),Z5544,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1659,(R Z7027 u108 108),Z1659,Z1659⟩,(R u120 Z2855 120),(R Z4582 u124 124)⟩,⟨⟨Z685,(R Z5717 u107 107),Z685,Z685⟩,⟨Z1909,(R Z7223 u108 108),Z1909,Z1909⟩,Z3519,(R Z5003 u107 107)⟩,⟨⟨Z975,Z6717,Z975,Z975⟩,⟨(R (R Z2162 u46 46) u58 58),Z7513,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3824,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5432 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1346,Z6901,Z1346,Z1346⟩,(R Z2504 u128 128),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R Z488 u76 76),(R Z5575 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1746,Z7070,Z1746,Z1746⟩,(R u126 Z3207 126),Z4650⟩,⟨⟨(R u7 Z722 7),(R Z5755 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1961,(R Z7289 u108 108),Z1961,Z1961⟩,Z3595,(R Z5037 u115 115)⟩,⟨⟨Z1058,Z6748,Z1058,Z1058⟩,⟨Z2247,Z7573,Z2247,Z2247⟩,Z3868,(R Z5166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5226 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z6802 u108 108),Z1114,Z1114⟩,⟨(R (R Z2318 u46 46) u61 61),Z7646,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z4124 u84 84)⟩,⟨⟨Z298,(R (R Z5471 u91 91) u124 124),Z298,Z298⟩,⟨Z1461,Z6934,Z1461,Z1461⟩,(R u120 (R u116 Z2704 116) 120),Z4454⟩,⟨⟨(R u12 Z560 12),(R (R Z5620 u107 107) u115 115),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7154 u108 108),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3357,(R Z4909 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5796 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),Z7342,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3715,(R (R Z5091 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5270,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z6858,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2390 126),Z7743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1588 127),Z6976,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2806 126),Z4528⟩,⟨⟨(R Z651 u79 79),(R Z5661 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u116 Z1856 116),Z7193,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3456,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z919,(R Z5833 u124 124),Z919,Z919⟩,⟨Z2074,Z7489,Z2074,Z2074⟩,Z3778,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5303 u115 115),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u120 Z1217 120),Z6888,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u64 Z2464 64),(R Z7823 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,(R Z4316 u91 91)⟩,⟨⟨(R u1 Z402 1),(R Z5552 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1689 65),Z7040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2908 120),(R Z4598 u107 107)⟩,⟨⟨Z693,Z5725,Z693,Z693⟩,⟨Z1920,(R Z7244 u108 108),Z1920,Z1920⟩,Z3545,(R Z5010 u124 124)⟩,⟨⟨Z982,Z6723,Z982,Z982⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z7523,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3837,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5437 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u59 59),Z6905,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u57 Z2512 57),Z4384⟩,⟨⟨Z519,Z5591,Z519,Z519⟩,⟨Z1758,Z7099,Z1758,Z1758⟩,(R u127 (R u123 Z3256 123) 127),Z4660⟩,⟨⟨(R u12 Z771 12),Z5762,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1972,Z7298,Z1972,Z1972⟩,Z3632,Z5043⟩,⟨⟨Z1072,Z6756,Z1072,Z1072⟩,⟨(R u12 Z2251 12),Z7582,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3902 u84 84),(R Z5174 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18458 ok18458)
