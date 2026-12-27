import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33467 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 7453340380972290916390) (lf 90117)) (node (lf 15100813471) (lf 6715425576528734748700) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 1026943867054456904) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3342703) (lf 8191327254005001420868) (lf 1269899)) (node (lf 3288637449) (lf 8264961094718503436332) (lf 3288637449) (lf 3288637449)) (node (lf 99740291179273090748661770) (lf 1103475376321282056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 8781559983183671934988) (lf 8121032805) (lf 8121032805))) (node (node (lf 14027071633) (lf 1026919680147488820) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1053941275965472820) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 1103496268921569316) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 7453232285785140805654) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970997764232) (lf 126450682888203) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 954865381624414266) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 6493929528659879837704) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521933528) (lf 8781695098869074690074) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1204359) (lf 3350935) (lf 8560262118987189125158) (lf 1204359)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1080976068271882316) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 7305586270103599759372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 8191327260602071187536) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 819754093060210740) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 1103475376589717516) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 7453178241490100633620) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 864791190053584950) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1103496269324222506) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 7674701301061115166742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 837756402579759242) (lf 116557561413716) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911276715) (lf 8265060184905422045248) (lf 105015911276715) (lf 105015911276715)) (node (lf 745549) (lf 7305649318299359805448) (lf 745549) (lf 745549)) (node (lf 3227907) (lf 7969849211738563002400) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 7305766433879904206896) (lf 2483134469)) (node (lf 125905692565667) (lf 1008892084880998428) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 8855446078252865290324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 7305631306099873546252) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 954848892238331932) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8412580087702768582708) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1103496267847827476) (lf 6376005711) (lf 6376005711)) (node (lf 16175177963) (lf 7010555462912068419604) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295670933) (lf 864793392365174842) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 8633995060882726027318) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 1103500669249847366) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 8781559988681230073878) (lf 2023603) (lf 2023603))) (node (node (lf 87971467526284) (lf 1117010364392734806) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691405471) (lf 1053947873035239488) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162959) (lf 6494019600652427411464) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162383) (lf 6272640672762163413028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3342687) (lf 8781587024572645507120) (lf 319495)) (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1117024657037197402) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 7231916387398939181068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 8265060178308352278580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 1103472078994309146) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143666798638) (lf 5903651740395191353366) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12282224791) (lf 1035933474257109003) (lf 12282224791) (lf 12282224791)) (node (lf 4228309031) (lf 1116992771199811638) (lf 4228309031) (lf 4228309031)) (node (lf 8191327264458147414166) (lf 1103512766159634536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040055) (lf 7453232287984164061210) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 1080989264223535204) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 1117004865827602504) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 8781532959386884407304) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195163) (lf 7674755351953225105444) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7674728331454972461094) (lf 155659)) (node (lf 15100813469) (lf 7822230220953321111580) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 1080989262411497544) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3482023) (lf 7969930297422576746566) (lf 42334217805837)) (node (lf 7046733833) (lf 9150449846254446313516) (lf 7046733833) (lf 7046733833)) (node (lf 129206375243971) (lf 1103490769484300296) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161865) (lf 8560262104693537964044) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 1080962875676033076) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 9150593965840568942644) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670284) (lf 1103512761596231716) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913489) (lf 7305676347593705472022) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118757994446984) (lf 131950724382792) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 9150620990736868098106) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 7453160220494521352200) (lf 15101272279) (lf 15101272279)) (node (lf 16577847519) (lf 7453250305681208459296) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1335435) (lf 3178821) (lf 7453277332776530870314) (lf 1335435)) (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 9150639015030982262860) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 8781325796003048243212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980775231620) (lf 126452897726475) (lf 8781695132953935151192) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 819754094268170292) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 1103496267310956556) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630361895557480490) (lf 7010483405318030360596) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182981046450943836164) (lf 1008906381418037302) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880044) (lf 9150449851752004452406) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544182333624451366932) (lf 1103512762401538096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367919587536) (lf 7305793441184017317910) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18143888236565) (lf 1026937272601968724) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 954868680159297600) (lf 104466155454618) (lf 104466155454618)) (node (lf 794653) (lf 8560027915313891016712) (lf 794653) (lf 794653)) (node (lf 3482023) (lf 7969876233336327274528) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 8781505959779352690736) (lf 9463472261)) (node (lf 125905692565637) (lf 1116978477548503068) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 9150639019429028773972) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 8191075021639542636556) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103469879702585366) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 7969786154746709934100) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 8265096208204882935862) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 1103500669518282826) (lf 122610110882003) (lf 122610110882003)) (node (lf 1108019663920054450) (lf 8781623039076013375510) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228128799) (lf 136348502523994) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 8634085138372831739968) (lf 12953575607) (lf 12953575607)) (node (lf 14967038159) (lf 7305703361494888349704) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 7674593222366639472676) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7674737351848366751806) (lf 1368199)) (node (lf 1035927981531652230) (lf 1026906483659063324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 8855473108646722584676) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 7969786150348663422988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 864790093561856052) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 954862083089530932) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 1103492970118201376) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 6493974572352735019030) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118209782145171) (lf 1116998270033264704) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 6124949611188743929864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 7305676349792728727578) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 1080990361923141643) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 1026937269984591944) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 8560181037701221892104) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326235) (lf 8560226089090658467876) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 8191246172719034187814) (lf 548883)) (node (lf 12953329809) (lf 8412526031313100505116) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 1117024657037197384) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7969660049559096819724) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136196747268) (lf 3473779) (lf 8560262136579375169606) (lf 81000834017453136196747268)) (node (lf 860169) (lf 8265096202707324796972) (lf 860169) (lf 860169)) (node (lf 1053954476615417994) (lf 1103503963624030216) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803303) (lf 7231799298206673846292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 1116991672963498036) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 9150639001836842729524) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898653840) (lf 1103492970520854566) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792662138928) (lf 7305703369191469744150) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85231410240267290920763402) (lf 954875280517398604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532533) (lf 963875879145504832) (lf 532533) (lf 532533)) (node (lf 16711950553) (lf 6051225685288554807304) (lf 16711950553) (lf 16711950553)) (node (lf 16510730462) (lf 7305703374689027883040) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7674737340853250474026) (lf 1597603)) (node (lf 12013887651) (lf 7896071240443822080028) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 9150548947436481200212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 819740903416971292) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 9150404814656219037748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936861435992506508) (lf 1103512759985618956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 7674566191972782178324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626131) (lf 1035927976698888203) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564863632) (lf 100061598515254) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1098997070630109380) (lf 1103490773510832196) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1085497268139327664) (lf 8781532967083465801750) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88521223397525) (lf 1080980468130512980) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7969885240535582031904) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 7674737344151785357360) (lf 10000375941)) (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575865442438) (lf 9150611998930776129622) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 8560027917512914272268) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 1116978478555529244) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 98962086887476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1103486372377247766) (lf 14027448523) (lf 14027448523)) (node (lf 15906676909) (lf 8781532965983954173972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632915856606773254) (lf 954868683179196480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 963870381855916086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 1103500669920936016) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 7010483408616565243930) (lf 2007221) (lf 2007221))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 9150611986836148224064) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 8560081958509419560968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 7453250307880231714852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3424615) (lf 8781623061066245931070) (lf 9740205138888510980100)) (node (lf 7046750245) (lf 9150611967044938924060) (lf 7046750245) (lf 7046750245)) (node (lf 48933166948361) (lf 9150666053121420951658) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161895) (lf 7305793435686459179020) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 918833289090400308) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 963869282344288308) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 1103509462792863776) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 7674566193072293806102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563860629) (lf 116557561364552) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 5682263782215928414216) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 7453340374375221149722) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342732817) (lf 1117019160754192486) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115624206496) (lf 1117009263874179144) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 8781559980984648679432) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 7231916401692590342182) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 8191264187117543702566) (lf 1204357)) (node (lf 8265006124671624773776) (lf 7527091322972686172188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042054213) (lf 8855392030659290234956) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 5682272791614206427148) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 3408249) (lf 8781587038866296668234) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103466580496564236) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957033582820) (lf 8781325800401094754324) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 100064886849590) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 864791188845625398) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1103512761730449446) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 8781442895090918227990) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 1035940071326973963) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1080969471201968192) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7453205256490795139080) (lf 52232909840411) (lf 52232909840411)) (node (lf 135255903944894) (lf 7231979448788838760480) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 8560199070791429079082) (lf 1409359877)) (node (lf 6778363941) (lf 9150449837458353291292) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 1080980466318393428) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 6272613637970259607564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 85770967253020) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 7822284277342989189172) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 1103473178103300116) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1071986469458690218) (lf 7453232284685629177876) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12147990677) (lf 1080963975187660854) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 7822338321638029361206) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1103509465208782916) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251))) (node (node (lf 720662262378037388) (lf 1008923973335646294) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 8486466149786613104704) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 7969741112153366380552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 7969930276531855818784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 7969903263730184568880) (lf 13221666949)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1117015860944044122) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 7453250294686092181516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574581133446) (lf 864785695515344940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1080962874132201524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 1103496267982045206) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 7674755343157132083220) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 1008911878707740736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 1008906378532306998) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1103503968992739416) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 954875276826345544) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 7453367386077380771848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 7453340379872779288612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3162479) (lf 8781541999571487998020) (lf 221195)) (node (lf 319497) (lf 810742496966901804) (lf 319497) (lf 319497)) (node (lf 57729796874249) (lf 1103466580228128776) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 7674737324360576057356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 98965106933812) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 8855401024664405458996) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1103486373316771876) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407411994831) (lf 7231862349700968775702) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805747849) (lf 123154631229512) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 954865381221662778) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 7453151213295266594824) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264484952) (lf 7969885237237047148570) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10625756967207516209168) (lf 6641602571436743295004) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 1117010363385823304) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 7969786164642314584102) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 7969849215037097885734) (lf 155653)) (node (lf 123708011454623) (lf 7084360458003596869660) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 1053965465221333064) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3408241) (lf 8560262135479863541828) (lf 1400971)) (node (lf 7046832165) (lf 9150404810258172526636) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 1103478674856214536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258185) (lf 7969930265536739541004) (lf 7047258185) (lf 7047258185))) (node (node (lf 14027202705) (lf 1026919680415924276) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1080962874132348980) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 1103500666968145956) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 7969741119849947774998) (lf 16040911023) (lf 16040911023))) (node (node (lf 972865490509791368) (lf 126453166161992) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 8265096210403906191418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 7010438362724686807048) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905574121688) (lf 7453223284083444187168) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1335431) (lf 3473729) (lf 7010555475006696325162) (lf 1335431)) (node (lf 11208532131) (lf 8412535038512355262492) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1117004865827717196) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 7453160222693544607756) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 8560262142076933308496) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 7527091336166825705524) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1103489670241091596) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 7969687075554907602964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 100064618561590) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 8265006136212335362102) (lf 132503030833297) (lf 132503030833297)) (node (lf 963886882651390098) (lf 1103509463463952426) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507057856689) (lf 7969849206241004863510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 837755303000948874) (lf 1008922873824018516) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911276699) (lf 8486421113790339317824) (lf 105015911276699) (lf 105015911276699)) (node (lf 745501) (lf 7453223270889304653832) (lf 745501) (lf 745501)) (node (lf 3252619) (lf 8781505950983259668512) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 125906229436579) (lf 1026906483658915868) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 7453205258689818394636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 963856091224653852) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 8486367063997741006900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1103500665894404116) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 7231916391796985692180) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339626117) (lf 102263910252602) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 9150503894947532996662) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1103509465343000646) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7969930271034297679894) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 123154631229530) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1116998268757950528) (lf 12953575611) (lf 12953575611)) (node (lf 15101321431) (lf 7231889363602151653384) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 6494001601647080685604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3490145) (lf 8560262124484747264048) (lf 581639)) (node (lf 819750800901554310) (lf 8265105201110486532124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 9150612004428334268512) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 7305703363693911605260) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 819754097288069172) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 8486421107193269551156) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103490770692259866) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 6272586621870053474326) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429708439) (lf 1080969472745799744) (lf 14429708439) (lf 14429708439)) (node (lf 4228309015) (lf 8412724203990356328502) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571222) (lf 5460866824533992112136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 8191102050933888303130) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 963886874261880904) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958062288) (lf 7453376393276635529224) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244315) (lf 8191264186018032074788) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 7453376409769309945894) (lf 286731)) (node (lf 106113677893777) (lf 7896017197248293535772) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 7305577262904345001996) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 8191291226307494019142) (lf 80999653353768227677749252)) (node (lf 401417) (lf 954857684640268332) (lf 401417) (lf 401417)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032777) (lf 8781623033578455236620) (lf 8121032777) (lf 8121032777))) (node (node (lf 1812111379) (lf 1080962874132037643) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8486529193584326639668) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1103486373450989606) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856716849) (lf 8781415873493153955862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118757994430600) (lf 136348502523976) (lf 118757994430600) (lf 118757994430600)) (node (lf 532535) (lf 9150666026733141884986) (lf 532535) (lf 532535)) (node (lf 16711885015) (lf 8191029983444245594120) (lf 16711885015) (lf 16711885015)) (node (lf 16577847487) (lf 8781415878990712094752) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7674638261661448142890) (lf 1597579)) (node (lf 11476983971) (lf 864776895194464284) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 9150666036628746534988) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 6125012663782550487052) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 139275) (lf 810733703893778460) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 8264961099116549947444) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323533) (lf 1103500665357533196) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245347) (lf 7231844334202947633172) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10537312403) (lf 1026920779659116598) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026328720) (lf 918834384642572342) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530389) (lf 1103490773108179006) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587504) (lf 7453367393773962166294) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 8265096213702441074752) (lf 104466155389082) (lf 104466155389082)) (node (lf 696397) (lf 8781388844198808289288) (lf 696397) (lf 696397)) (node (lf 3178761) (lf 8191237162221244547104) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 125906229436549) (lf 7822338307344378200092) (lf 125906229436549) (lf 125906229436549)) (node (lf 963883583311200390) (lf 9150666041026793046100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608413863) (lf 8781370831999322030092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 918833285130944564) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103472078725873686) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 8781442893991406600212) (lf 16175177933) (lf 16175177933))) (node (node (lf 7822230220957683957892) (lf 1116994971498381370) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 8412670160794827784246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 1103503968053215306) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 8781650060673777647638) (lf 2040053) (lf 2040053))) (node (node (lf 6375612447) (lf 136348770959450) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926440472734) (lf 7453277314084833198088) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326223) (lf 8191102056431446442020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3424613) (lf 7969885257028256448574) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1116978477548650524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9150621013826612281444) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 8560081960708442816524) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288604689) (lf 864790093830291508) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 8265096207105371308084) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 1103496268653133856) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 7231844335302459260950) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 112155286896647) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7231754255613330292744) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 8560054946807259938842) (lf 2023639) (lf 2023639))) (node (node (lf 14966841503) (lf 1080990363735162982) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 1035944469373550664) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709555343520) (lf 7674755336560062316552) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178785) (lf 8560262117887677497380) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 8560181054193896308774) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9150395794262824747036) (lf 15100813457) (lf 15100813457)) (node (lf 46734412128323) (lf 954875277229064268) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727093284) (lf 8191020978444014092300) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 95118293082253) (lf 3506547) (lf 8781623065464292442182) (lf 95118293082253)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1103509461182251016) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803301) (lf 7305586274501646270484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 9150666023434607001652) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1103496269055787046) (lf 1728595) (lf 1728595)) (node (lf 1657386792259289136) (lf 7453277321781414592534) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85232590831888008332066826) (lf 963882479772155980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705077) (lf 105559156654144) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570708) (lf 6125012661583527231496) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16510730430) (lf 7453277327278972731424) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7969885246033140170794) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 864776896402423836) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 1008922871206723668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 7674539165976971395084) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 837755301926486044) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 8633913994989921583156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707800064226900869260) (lf 1103464382010146836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 8781370836397368541204) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670547) (lf 1035927979182309430) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 1008906378532159542) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 1103492972534120516) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1666396739890462770) (lf 7453376400973216923670) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 9150539929242110165056) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 8191246169420499304480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 7969885249331675054128) (lf 11074117765)) (node (lf 1026919682161262724) (lf 8633995046589074866204) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 1026943867054456922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 7453232280287582666764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 1116978478823964700) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 1008905279020531764) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1103489670912180246) (lf 14027448519) (lf 14027448519)) (node (lf 15906480301) (lf 7674737328758622568468) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777031044682629126) (lf 963875882433953856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 8265105215404137693238) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1103503968455868496) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 7231844337501482516506) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 1035951066443415563) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 9150620994035402981440) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 8781442887394336833544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 8560054952304818077732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79174032212100) (lf 3391851) (lf 7674737355146901635140) (lf 79174032212100)) (node (lf 401447) (lf 9150638988642703196188) (lf 401447) (lf 401447)) (node (lf 57729259970569) (lf 1103458883646619656) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7674728317161321299980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 954862086109429812) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 1103473179177041956) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 7969714098252183502870) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805764233) (lf 117656804573256) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322663) (lf 9150639002936354357302) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 5903624711100845686792) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7969876230037792391194) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808796176) (lf 1117021359777448042) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953452704) (lf 1008923970718318664) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 7969930263337716285448) (lf 7181492323) (lf 7181492323)) (node (lf 3293473) (lf 7305703377987562766374) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 8560199068592405823526) (lf 1335429)) (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 5903633720499123699724) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479093893) (lf 3449251) (lf 8560262138778398425162) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 9150638997438796218412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1103469879031496716) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 6125012668180596998164) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161207443) (lf 918834388602028086) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 7527136373262611120182) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 1103489672254357546) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074449) (lf 7231979443291280621590) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102814874558611) (lf 1117004867103031372) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1116998268757803072) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 6125057697579801018376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3187075) (lf 7305766425083811184672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8781587021274110623786) (lf 2483101701)) (node (lf 6778429477) (lf 918820090991411228) (lf 6778429477) (lf 6778429477)) (node (lf 56630151012419) (lf 1117009263874228308) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777123) (lf 6493974566855176880140) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 85771235688476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 7896071253637961613364) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1103489670777962516) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 6494019607249497178132) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295474325) (lf 1080963975456096310) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 918834385582129206) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1103512763743715396) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 8781541974282720559126) (lf 2007219) (lf 2007219))) (node (node (lf 87971467575444) (lf 1008923970718318603) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 9150548936441364922432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 8191102041038283653128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 8191264192615101841456) (lf 13221798021)) (node (lf 6912663591) (lf 8412670146501176623132) (lf 6912663591) (lf 6912663591)) (node (lf 40136939708425) (lf 1117018059967332442) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 8560054939110678544396) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 954857688062918700) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 1116991671688036404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929839) (lf 8560226080294565445652) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 1026926277217255488) (lf 10671546515) (lf 10671546515)) (node (lf 134152566636692) (lf 1026920777310224438) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068487) (lf 1103509466550960216) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 7969714100451206758426) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 1117015862219309152) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 112156226453576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025179345) (lf 7674728314962298044424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 7305793448880598712356) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3244399) (lf 7969930296323065118788) (lf 352267)) (node (lf 860199) (lf 9150395803058917769260) (lf 860199) (lf 860199)) (node (lf 57730333745161) (lf 1103469878763061256) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 7969885229540465754124) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 98965375369268) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 9150548929844295155764) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 1103489671851704356) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994799) (lf 7453223278585886048278) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563942549) (lf 125353386082376) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 7822338323837052616762) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 6051207670890045292552) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 8781541976481743814682) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829789) (lf 7527046286976412385308) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 123151745499208) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 7305793449980110340134) (lf 286725)) (node (lf 10805813393) (lf 810733699665920028) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 1117015860944044104) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 6493920523659648335884) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3441009) (lf 8781623064364780814404) (lf 1663115)) (node (lf 303113) (lf 7822284272944942678060) (lf 303113) (lf 303113)) (node (lf 113813212455107) (lf 1103486371437723656) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642313) (lf 8191291194421656813580) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252833928) (lf 1035926879402246196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1116991671688183860) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 1103503965503078436) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 8781397859094644441110) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118757994446996) (lf 128652189450312) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 1008908577555562554) (lf 4362526773) (lf 4362526773)) (node (lf 14564384981) (lf 7231799291609604079624) (lf 14564384981) (lf 14564384981)) (node (lf 2007277) (lf 7453232291282698944544) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7231916403891613597738) (lf 1597575)) (node (lf 11476967587) (lf 8633895967397272535068) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 7674521151578461880332) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 8781623070961850581072) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 7822239241346715402292) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1103490769752735756) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098538) (lf 6125039689778361270292) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801187861) (lf 100064886997046) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 1103500667773452336) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 8191210135125922136086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 837756402512576650) (lf 1008922874092453972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 9150503900445091135552) (lf 105015911211163) (lf 105015911211163)) (node (lf 794709) (lf 7674584199774221926408) (lf 794709) (lf 794709)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 7674701315354766327856) (lf 2483200005)) (node (lf 99517413499013) (lf 1035913683047874588) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 9150611997831264501844) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 7674566187574735667212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 963856091493089308) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 8633941016587685855284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1103509461987557396) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 7305703368091958116372) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 1008908580441292858) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 7896161326730020814902) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103512763877933126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 8191291199919214952470) (lf 1859763) (lf 1859763))) (node (node (lf 2214846491) (lf 125353654517850) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 8412724209487914467392) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 7453250292487068925960) (lf 15101321423) (lf 15101321423)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3514795) (lf 8781623053369664536624) (lf 1122439)) (node (lf 1035923583015338118) (lf 9150548916650155622428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 9150639026026098540640) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7453277316283856453644) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 819754097556504628) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 9150503893848021368884) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1103472079396962336) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 7453178242589612261398) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429905047) (lf 1080969473014235200) (lf 14429905047) (lf 14429905047)) (node (lf 3691307031) (lf 8634085132875273601078) (lf 3691307031) (lf 3691307031)) (node (lf 9076770979996205891734) (lf 5682227753418909384712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 8560036932408750424090) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579355) (lf 1053968763756265483) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 116554273030216) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062240) (lf 7674737322161552801800) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277083) (lf 8560199067492894195748) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 7674737338654227218470) (lf 548875)) (node (lf 123705863938193) (lf 810733700873879580) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 1080990361923141704) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 7453151215494289850380) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 8560226107782356140102) (lf 81000833945388945089052676)) (node (lf 860209) (lf 918828888023990316) (lf 860209) (lf 860209)) (node (lf 8634004080183119200394) (lf 1103496267042521096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404901) (lf 5682272796012252938260) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 1103489671985922086) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129454063665) (lf 7010555464011580047382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 918839882200711232) (lf 8120705079) (lf 8120705079)) (node (lf 15101272277) (lf 8781325793804024987656) (lf 15101272277) (lf 15101272277)) (node (lf 16577716415) (lf 7010555469509138186272) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7969786166841337839658) (lf 1335443)) (node (lf 12013854883) (lf 7527136358968959959068) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 8265105231896812109908) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 810733704162213916) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 8412535051706494795828) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 1103503963892465676) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900137643) (lf 7305631310497920057364) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12147925139) (lf 1026920779927552054) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 954863182198407222) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 117112149942421) (lf 1103500668712976446) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 7674728322658879438870) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 8486457142587358347328) (lf 102816283967642) (lf 102816283967642)) (node (lf 696349) (lf 6272640657369000624136) (lf 696349) (lf 696349)) (node (lf 3211529) (lf 8781532972581023940640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 7674728336952530599984) (lf 11074084997)) (node (lf 810742502000967812) (lf 918820091930968092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 1117010363385856086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 6272631652368769122316) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 1302663) (lf 1302663)) (node (lf 130304007577771) (lf 954862082686779444) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1103473178237517846) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 7453340371076686266388) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 105562176553024) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8634031089679745056822) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1103509465611436106) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 6125039693076896153626) (lf 2007269) (lf 2007269))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 8560036937906308562980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3457381) (lf 7674755366246876266558) (lf 1122313)) (node (lf 319525) (lf 8634085118581622439964) (lf 319525) (lf 319525)) (node (lf 44535120437257) (lf 9150639028225121796196) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 8781442889593360089100) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436088337) (lf 98965106786356) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8412670159695316156468) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1103500666699710496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 7305631311597431685142) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805764245) (lf 112159514787912) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 8855464076158700388406) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 7453115184498247565320) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023607) (lf 7305703371390492999706) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140627843104918) (lf 1117019160485757030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953567408) (lf 1053958868151468104) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 6494019617145101828134) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 7674755353052736733222) (lf 1106053)) (node (lf 15101075617) (lf 7084369465202851627036) (lf 15101075617) (lf 15101075617)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132963) (lf 8559955859918876213260) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 112710479126669) (lf 3252619) (lf 8781650087062056714310) (lf 112710479126669)) (node (lf 32438747504683) (lf 1008900880974168108) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 7453160227091591118868) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 7583834161) (lf 8633913996089433210934) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 1103500667102363686) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 7674638250666331865110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85232590957989897477251082) (lf 112159514902604) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 991285) (lf 1008911876090298432) (lf 991285) (lf 991285)) (node (lf 6376087627) (lf 7453178234893030866952) (lf 6376087627) (lf 6376087627)) (node (lf 16510599358) (lf 7969786161343779700768) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8781541985277836836906) (lf 1089541)) (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1026937269984641108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 7969687071156861091852) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385031) (lf 864776899422322716) (lf 385031) (lf 385031)) (node (lf 8633913990596238000266) (lf 864790089333997620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 1103469879568367636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 129207851638955) (lf 7453223277486374420500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283283) (lf 1053942377423388726) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 1080963973643829302) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1103496271069052996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023669) (lf 7674737329858134196246) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 1117009265149542484) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 963875879414054976) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 7453232278088559411208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 8781541979780278698016) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1053965465221333082) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 6494019602851450667020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 810742500255236140) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 1026919677798449204) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1103490770423824406) (lf 14966989007) (lf 14966989007)) (node (lf 8855504637150434525356) (lf 7969885233938512265236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777044238822162438) (lf 105562176700480) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751396) (lf 8486466144289054965814) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441649815) (lf 1103509466014089296) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7305631313796454940698) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 1053965467167572064) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 9150639008433912496192) (lf 12819325087) (lf 12819325087)) (node (lf 6510223393) (lf 7453340364479616499720) (lf 6510223393) (lf 6510223393)) (node (lf 3211543) (lf 7453277329477995986980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3457387) (lf 7969885260326791331908) (lf 1138699)) (node (lf 3288653833) (lf 9150666010240467468316) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 1103463281693196296) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 7969876222341210996748) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 8412679166894570913844) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1103475378200330276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 8781370837496880168982) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942551) (lf 9328869448) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322647) (lf 9150666024534118629430) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 7231790284410349322248) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7453376403172240179226) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884652048) (lf 1117024657037197323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 1026938369496236104) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 8560226073697495678984) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 7453277330577507614758) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 8781559997477323096102) (lf 1597573)) (node (lf 2617548835) (lf 7896026204447548293148) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1008918473160212556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 6493929530858903093260) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835717) (lf 3473785) (lf 8781623067663315697738) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 9150666019036560490540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1103472078054785036) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549880550) (lf 6272586620770541846548) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 7822284278442500816950) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1103490771766001706) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 7305766419586253045782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6862900449933387776138) (lf 963886877550231636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 7822338327135587500096) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794715) (lf 6272631650169745866760) (lf 794715) (lf 794715)) (node (lf 3195139) (lf 7453340377673756033056) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8560262121186212380714) (lf 4630585349)) (node (lf 55528894341157) (lf 954848888547246108) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8412724220483030745172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 7010483400919983849484) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 918820095219302428) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 864790090541957172) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103490770289606676) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 7305676346494193844244) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12147925125) (lf 1116992772206690358) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 8265060179407863906358) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1103492972668338246) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 87971467575436) (lf 1035945568885194763) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405495) (lf 1008911876090445888) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 8560036922513145774088) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293453) (lf 8781587015776552484896) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3277151) (lf 8781560002974881234992) (lf 73735)) (node (lf 88859811120685952352403462) (lf 8634031075386093895708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1117019159478976602) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 8781415867995595816972) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140957193) (lf 963864887586111532) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 7822338320538517733428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1103509462121775126) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666995278) (lf 8781587009179482718228) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159251) (lf 1026926277485690944) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1053942375477100598) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1103512765085892696) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 7453223280784909303834) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 1008918473160097864) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 7969876220142187741192) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 7674737337554715590692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3285391) (lf 8560226106682844512324) (lf 614411)) (node (lf 7046750217) (lf 7527091331768779194412) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 8781541968785162420236) (lf 7584161893) (lf 7584161893))) (node (node (lf 14026940553) (lf 1008905281637974068) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1008905279020679220) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 1103490771363348516) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 7674584207470803320854) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563844233) (lf 125353654517832) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 8633995063081749282874) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 6124994647185017716744) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708437736) (lf 7674755346455666966554) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 123705863954589) (lf 774704903854850076) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 125351037190216) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 5903624713299868942348) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 8781442903887011250214) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 7453367402570055188518) (lf 548869)) (node (lf 12953329821) (lf 7527082315773431414812) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 1035953265466703944) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3457393) (lf 7674755370644922777670) (lf 1155085)) (node (lf 860197) (lf 8265006130714777223212) (lf 860197) (lf 860197)) (node (lf 129206509478091) (lf 1103489669972656136) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121098345) (lf 8781587004781436207116) (lf 8121098345) (lf 8121098345))) (node (node (lf 1204243) (lf 1035926877187244043) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8412724202890844700724) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 1103509463061299236) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 6494019608349008805910) (lf 1974385) (lf 1974385))) (node (node (lf 118757323341960) (lf 131948912115719) (lf 118757323341960) (lf 118757323341960)) (node (lf 450613) (lf 1053944574500356154) (lf 450613) (lf 450613)) (node (lf 136904298930391) (lf 7305586267904576503816) (lf 136904298930391) (lf 136904298930391)) (node (lf 1999084) (lf 6494019613846566944800) (lf 1999084) (lf 1999084)))) (node (node (node (lf 1204363) (lf 3547567) (lf 7305703380186586021930) (lf 1204363)) (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 9150621000632472748108) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 7969669056758351577100) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 8781650092559614853200) (lf 7527046286980976582794)) (node (lf 129204227498147) (lf 7896026217641687826484) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323589) (lf 1103492968776024076) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630363545428901930) (lf 6272613642368306118676) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182836931262867980292) (lf 1008906381149601846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864788446912544912) (lf 8633941017687197483062) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704818709) (lf 1103509463866605616) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 8781505945485701529622) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286173) (lf 1026937272333533268) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 7896161332227578953792) (lf 104466155454634) (lf 104466155454634)) (node (lf 794701) (lf 8191093033839028895752) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 7969849220534656024624) (lf 4630814725)) (node (lf 125906229502117) (lf 1053928081825792028) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 9150621005030519259220) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 7969714092754625363980) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302667) (lf 85771235835932) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 8855301945472603127860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1103466581167652886) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 7674638249566820237332) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 1035930175722176523) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 954863182601158710) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1103496271471706186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8781587010278994346006) (lf 1728691) (lf 1728691))) (node (node (lf 2214846487) (lf 126450683035659) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 8486511185782886891584) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 7231916385199915925512) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 7453232293481722200100) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3375461) (lf 7305793463174249873470) (lf 1237127)) (node (lf 1035927981061849222) (lf 1008892084881145884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9150666047623862812768) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 7674638245168773726220) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 837768496066019380) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 7896161325630509187124) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 1103489671583268896) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 8191048005539336503318) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488019) (lf 1116998269764829248) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 8855446061760190873654) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 5903588682303826657288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 6494019610548032061466) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095703) (lf 1080990363466727526) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047604256) (lf 1008922871206674504) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709957996704) (lf 7969885227341442498568) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293467) (lf 8781559996377811468324) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 7969885243834116915238) (lf 286739)) (node (lf 123708011454621) (lf 8264952078723155656732) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 1117019159478976584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 7674512144379207122956) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 8781587036667273412678) (lf 81000834017446539126980612)) (node (lf 7046832137) (lf 954857685043019820) (lf 7046832137) (lf 7046832137)) (node (lf 1053955576194228362) (lf 1103500665089097736) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136904835916005) (lf 6493929535256949604372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 9150611980239078457396) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898670224) (lf 1103490771497566246) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792662138960) (lf 7231916392896497319958) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 50031738724379) (lf 954875280248963148) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 954868679756546112) (lf 991287) (lf 991287)) (node (lf 16711885013) (lf 5903651732698609958920) (lf 16711885013) (lf 16711885013)) (node (lf 16040845503) (lf 7231916398394055458848) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8560081977201117233194) (lf 1597587)) (node (lf 15235080355) (lf 7822284264148849655836) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 8412679184486756958292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 7010456379322219577356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 819740903148535836) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 8855256909476329340980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027697860) (lf 1103509461450686476) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407411962059) (lf 7453205263087864905748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408787) (lf 1035927978913873974) (lf 14295408787) (lf 14295408787)) (node (lf 1080969475564880016) (lf 963870381587365942) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307415701) (lf 1103509464806129726) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367650955440) (lf 7969876227838769135638) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888187405) (lf 1080980467862077524) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 8634031095177303195712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 630813) (lf 6494001586253917896712) (lf 630813) (lf 630813)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 7969876242132420296752) (lf 13221568645)) (node (lf 1026919682631049378) (lf 8265060165114212745244) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 9150593984532266614870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 1053928084040663068) (lf 1433735) (lf 1433735)) (node (lf 130303739125925) (lf 963869282075738164) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1103478675795738646) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 7305793440084505690132) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836371475) (lf 105562444988480) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557072917) (lf 9150539923744552026166) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 1103512764146368586) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 6272613645666841002010) (lf 2007253) (lf 2007253))) (node (node (lf 4228112411) (lf 1026943869671735392) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 8855464081656258527296) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7969786148149640167432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 8781397866791225835556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899086345) (lf 3539301) (lf 8781587032269226901566) (lf 4899086345)) (node (lf 2617548809) (lf 9150593952646429409308) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745221) (lf 9150666049822886068324) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 7453340366678639755276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 98965375221812) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 9150539922645040398388) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 1103503965234642976) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 7453205264187376533526) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659209) (lf 116557292929096) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 9150611981338590085174) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 7674476113383164837896) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 7453277323980437848090) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1117019159478976523) (lf 1318945) (lf 1318945)) (node (lf 12953567392) (lf 1080980466318344264) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 8560199052099731406856) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 7453250308979743342630) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 7969903258232626429990) (lf 1138821)) (node (lf 123708011454609) (lf 819740898920677404) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 8634031101774372962380) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 8781316788803793485836) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552868493) (lf 3375481) (lf 7969930299621600002122) (lf 112711552868493)) (node (lf 58827831877675) (lf 1116987273641672748) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1103463281961631756) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 7674521155976508391444) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403111059) (lf 100064618414134) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 9150422830154240180278) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 1103509463195516966) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107217) (lf 7969786155846221561878) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85232590957989897410068490) (lf 1008918476045942860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991297) (lf 1026926274868215872) (lf 991297) (lf 991297)) (node (lf 6107521051) (lf 6125039683181291503624) (lf 6107521051) (lf 6107521051)) (node (lf 15973728446) (lf 8781442900588476366880) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7674755355251759988778) (lf 872488965)) (node (lf 3557138469) (lf 8855301932278463594524) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276964839556) (lf 1053958868151517268) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 6125039685380314759180) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 864776899690758172) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 7527136372163099492404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 1103472078591655956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071986469458690250) (lf 7305658332095684329492) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10537312389) (lf 1053942377691824182) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1116992771199664182) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 1103500669115629636) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007267) (lf 7969885235038023893014) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 117657073041494) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 8265105220901695832128) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 7674593206973476683784) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 7674755349754201849888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7674755358550294872112) (lf 11074183301)) (node (lf 1026919682631049348) (lf 954848888949997596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 1080987063388209242) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 7305676342096147333132) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 819749699241558060) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 1035926877187407924) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1103492969447112726) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 8781541973183208931348) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 1008911876090232839) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566751380) (lf 9150548930943806783542) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631495) (lf 1103512764549021776) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 7453205266386399789082) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 1080987064931844192) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 9150666030031676768320) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 7305793433487435923464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8560081973902582349860) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3539307) (lf 8560181070686570725444) (lf 106507)) (node (lf 7046832167) (lf 7084360466799689891884) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 1103464381204840456) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 8781532961585907662860) (lf 7047274569) (lf 7047274569))) (node (node (lf 14026940557) (lf 963869285632622644) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 8486466143189543338036) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 1103478676735262756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040943847) (lf 6125057705276382412822) (lf 16040943847) (lf 16040943847))) (node (node (lf 14563860617) (lf 123154362794056) (lf 14563860617) (lf 14563860617)) (node (lf 135801968320663) (lf 9150449853951027707962) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 7305577260705321746440) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121032793) (lf 7674737332057157451802) (lf 8121032793) (lf 8121032793))) (node (node (lf 10625756967207516225552) (lf 1117024658312331376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 1035945568885194824) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 8560262102494514708488) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 7674638259462424887334) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3309887) (lf 8191291208715307974694) (lf 1138823)) (node (lf 2885984291) (lf 819740900128636956) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1026932871938129996) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 7231799293808627335180) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552966797) (lf 3506553) (lf 8781695125257353756746) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 7084369478396991160372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1103473177566429196) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549880548) (lf 7010456383720266088468) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 7896071254737473241142) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 1103492970789290026) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 7453340372176197894166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 711654513434574986) (lf 116557292978260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814563866) (lf 918839883140268096) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 745557) (lf 6493992579054663139336) (lf 745557) (lf 745557)) (node (lf 3219847) (lf 7674701306558673305632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8781623050071129653290) (lf 1409392645)) (node (lf 99517413499043) (lf 85767947354140) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 8634085149367948017748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 7231844329804901122060) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 954848891969896476) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8265006135112823734324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103492969312894996) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 8781415872393642328084) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14295408773) (lf 1116992772475125814) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 8412634131997808754742) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1103496271203270726) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 8191264178321450680342) (lf 2023635) (lf 2023635))) (node (node (lf 86321998758028) (lf 1053959969877868630) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405487) (lf 1026926274868363328) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393488019486) (lf 8781397851398063046664) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326221) (lf 8781623044573571514400) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3318163) (lf 7969930285327948841008) (lf 188423)) (node (lf 127005875298467) (lf 8855392004271011168284) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 1117021358502264922) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 7010555458514021908492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 918833286070501428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 1103469879971020826) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 8781623037976501747732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 1035933476472012864) (lf 14429642899) (lf 14429642899)) (node (lf 3691405351) (lf 1080963973643976758) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061571270) (lf 1103509466953613406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6272640667264605274138) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966595743) (lf 1080989263955099748) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 1080976068271767624) (lf 4362592305) (lf 4362592305)) (node (lf 123710025113761) (lf 8560172030501967134728) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 8560181053094384680996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155211) (lf 3309935) (lf 8781587035567761784900) (lf 1155211)) (node (lf 401445) (lf 819749696221659180) (lf 401445) (lf 401445)) (node (lf 58829979623499) (lf 1103473177297993736) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 7674755338759085572108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 1008905281906409524) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1026919677798596660) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 1103492970386636836) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943791) (lf 7305658333195195957270) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563942537) (lf 126452897726536) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 9150503897146556252218) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 6272568599774962565128) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708437720) (lf 7969930273233320935450) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12953329823) (lf 8412490002516081475612) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 136347495645256) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7305766428382346068006) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p33467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c40c9221239d489e913902888a701ac229522784ea3712912c7e5053d46ae37387968fcb46ac3f2481f90be207a6e5c2731b95488e800904304ea3752910c3df1b9709e46e5521f87be0f847c9521d86c20d8c780483f904220fa3efc8a10fbd05460848150a43700bc21a5219810207949035217809a435290ac1db01b1484e27191eca423088c128520f8e4e03ec17d83ef065d463e8c7829ea183020c86047c78b9a07da05dc7c70175470603091c0a41b03ec905c023003601ca904c10309a60362903c103240b135406c517fa2fe023a8aec1770abd1f1602e80bb00ba1f1444a87d722b9480e38584f6a40301ec8c451ff81b203d407f81c0a3fb20b43d547a780ba01f43d391e0a3f7456441751ada35a07da8fcc5d303ed47de08191f2a3eb20bc41cc8a3107147ce04182f901b1123e042848ea3e30c8c06c516b80ba47c2418c0bb22d6054a3e0c0bb0f821f1445088950f5620c48f8c071000e10f28f7c5890bd5124e0428492a3db01a417d80d8a3d3073c03c91e8a3b701748ed51eb8b9a13e28f4c10d06d246228f3c29f001e06428f2c037011d478625e805d07f647828f1c05d23c3118421f51df908213da8eec0f705c1476e00380708f971f2c05d51d980ba054a8ebc16106f947561f083b6a3a71f0405d4b8787361a8c2cc8b86911b22944468732a3a31c9c19751cf87360ed28e6c05d007a11cc03851cb8ba613e28e4c3dd065d207643e881ca38f0b448e2c7270655470e1ee82b9064d470608681cd00f60e6c1b48191235e46fe8b687e2a2ab004c05d91550f3946f642f8804905722544154837904220da8ddc71d065d45fe8bf80ba8f871f0c05d5157873602ec8ab8190a3730bfc39451b7844609328d9c05d01ba46ca8dac0c1064d46ce045807123631ebc3dc51af821a054214cc39b053144f6034913ca35b45b43f751ab90fa200a8d4c84b10421efa8d3c80510be1ef28d2c0f505a20c9a8c2c07f01ea0b448c251a3842a17aa8d0c2fb04c5467e2b481750abd46760b683eea27b0bec89e519ba2da20023e4c7c90175213e452884ea333083c1f85197840e07028b2c0f322c9465626b80d8a32703c48be51418182031c8a051918536463e05d91550ffd1ff645087fca31b088431b825c8fef22543fb518b8fde1ebe44a87aea313017c05d916b02b1461e1ff84b88f6f228c3db514b8e66452c433518580a602828c1c8a30ffd46060e281ab017602348bfc7c111421ed28bec07f009202823d3c83701761e9c3e5517b8f8a02ea8bcc0bb087e1f148bbc89510611fee3fd885f106945d61fd8543088545a602f9168a2e701348695167a2ce02ea8b8c10d22d145be8b580baa2d345a405d516d912a1f5a8b5c7d7112a1f128b4c7c721d605428b3c7c9101b0c5c3d2c7a51019459603f81b722811f4e45087d28f37017c3cd51438176450c3d5516390fa1f928b0c20707e5457e1ee81f2a2bb098c1ae8150a2b707340a8515991461f82416c8a11059455e3f0915591461f0a8a9c7eb03e9454603d82e507ca03ac3d1514f89761e8e0f9879f8176450c3f541a1810206823cdc10d01761f043e187c50f361e7c3d187eb0fc21f5c0fa81930b66054a3fcc7d910fa1fe28a6c7d311421eaa3e7c8a30f9d452e453888a84af020c12b50e1810a43828a4c05f02a1451e3d287faa28b083c2f34873914a21ca12bc3030565093e127801b04ad069604081170349450e45087c0a2830144050513f80d20c1c89ec22304c5221e0348307044609923d4c7a9110d44ee00e8031049944e602790c8a26f02040d2513589be178a899c21507e544c637687928eff1d3c2c1877e845f08b41178748a25f1d84896c58f222144ae3a78786a25305941bf5127812a12e2892c7550ce61de2891c13922431d4489045458eb610e42a2512186720d5a88fc767222144763b2874b0b161dfa88dc13922331d2c19d8356a22f04ec0dd51158e9e14642c2813b0a65444e3a7833b02820d5a888c74b0efd223e4478732a21f1d843c9510d81fe0c9a885c84d10a7229c429510987520eac1a382b0a20f0fc4882c325063a0362881c7150f0d44061198305056143fe1058095037943f618182aea1f70c0415845118d9e109425745098a12031428850f987520eb4041822506060ac287bc3c30751159e2028566a1eb021426c840509250d563a88354a1e743cc6f9845f1bcd43ce8778df508c63792878c4df03d215742e548179142205a877c47508ba37a2876c83321d721f43ec4647889a18f631e86470e9143a619d8354a1cf1dac86c50e5819603440194227844e08a43a450e380d6136422550e189b6124a86fc7290e620bfc86ec4e301b1436e08a8522a1b3077c2e5485b9142216a3c1c74b0f05435e3a587610efd435603280fb00e5434e0328072a1a304b411f80328acf021426c848a8ac3159c39f8560a18f02141ff90c6a19f134c866c06b07fa1132865c4d30a1d432603280fd00e5431e24f84d109154316269844aa187092c1218032a1830c1415950bf84560aba85ec89910d3229443450bb8da61e1a85cc7470e7e07840f1837ca16f047c0cf50b58a36147401950b386261c4a858d0b10aea15dc5ca50b1972215fc5db4b2fa1622cbc2bf8b52a16315d42bb8b32a15f0e5c1c78b1f0aea2c8a856c313058542ae27784f31849) (ReplayFast.packedGroup 6 0x4882936c7d701f6479258ac6bb1629479e1e080d8a1bb0b4c35e8745045217dc1ab8252a0bb0bf40f59206a0b7012417e80fb20b30b441958f130149415e0f590dca05317f435e4fd58bae13d27c9c1c523cd3dbe90b8fc6865b02941968f138d961e1a3ecc12705a20d3412647d78fb23fd43eb8dca9ccb043c0b547d78fb23fd481482ed1ede1f5c9368f9304da3f54026904320ae434c0788e650356416c07681c500f20184432917b0fd645b40fa92590bae3c4c0bb9058a0b71304261905b0f1e4172938c1f5011a49be3db87eca4db1f647fa80f904da45cc7ea4045808a0d3c093526b880610ca934c08d0b5604a2933d0431fa149961fe844aa1bb0c2c86e525f89be497a931c5f70d79498604581270fa21ee292fc55d08a149760b98ee4a4b745b492cc36522b51f6613987d8a34f0afc8d352578e0e1a6292ac49d01191f667b087d91fdd494e2eb81f4a4a3134c285524f8e421e1a926c0310861492e1138250a4931d2c3c352478fa61f32922c54302b1477e43291dea37f125427b45b78b6e16d40a991bf0325490e2608df10f1e37b291fd23f07b549068218e4e8fcb06443f2829ea47f0c2c3c8523d87ee10fa91dd0431f0548e63708df0a46f12ac0525223807e06b404551d382e63a523ecd1d31f0a488c3ec473390ae1cca911c27f1f8e01341f280eb038a0b949118e53035607cc3f687b723060af40458005053548d608681c50f721ed43dd916d0fbe1fc48a4819103e60d741cc83dd07b548ce07b84a9014948c623b847908c2405c80d900b0a5e187c904c3fd086547a636382dca34f010410f808b234e0a6a8f2c04921a5474e8e98e53057a03843ec81791d7206b4085803f01161ee43e8916d02e63c048f1d15b070e049a8ecc4c1098640643c7901c8807100c2008748a3a748a43ec51cb81420b5e16b8786a3670f6c185918d8ed6170c3c851818dc240728bfc1ad070145d630e8786a1e716840464381821620121bcc3790e820e023fdc7fb087d43be401881d07691f1603487c48f3707443cd50d180ee45fa453c0df2301191e03586468f4f13143d348a5827a4342402c2ef10090a6603d8298914713048e548a185e647a244dc063231922562639174912701dc8d948918cca43ca0a8c1c702a101ce0358072911f01ac9044889838e4762440c4bf23c521fe03b91e490fb11dc877407180ba01c20c8c0790321023e03b808e812301dc048429b80f60a6a0c9c0790325065e03c8196887f018c21f408b80ee022a240c07d090110f6031843c8887018c221444180c611020cac07903290976030825c82b3017c0ac415380be054a0aac05f02a9055e02f8156811b01dc046429f80f60a7a241c07d09050a7603d829c90f3226c4474871913621c2435c89b10d5201e45288068027225400947d1912a1f42432c8a123a5209e4508878904b209c4124815904e2052404c8271011218e432886290af219442b4875911221d2436c88910d91e8645387a090432084440486190422182425c8211095217e42f887e90bb21f442e47f190fa1fc23cec8a30f391cce44987329117224439947a191161cca009c7a100251e763ce8012a45f0e6c0e782ef0769456e086805f22b548960e29224a34301a48d0477f8eca1dfa880c083220143ee04190faa1fb020c87e522d80b6434a862c06b2189432e07e90ca8917021424540a980fe02a2052c07f014918963a6862486b31d441ac426380d2098a246c08509191246042849084d701a4135426780d2099a132c06904c909a60348268856f020c15b42af81060aba158c08305610ace04182b2a17f020c85f42b581060ad2299c74f0a651136035844c82d7019c0b540a380fe028a050c07f0141029e03f80a68c471d34311462b8e9a18aa313c74d0c4d18a63a686288a6f1d3c29b45318e9e14c229ac74f0a690d5e3a8835686b71d441ad477d8e961df23c0c74b0f0142de04090b6833f02040cf419d810206720d1c0810345113e035844e88a301ac228444b80d6112a874c75121d1438e20290e2a08703f48b947d78fae410a915c6cf0f0d1ffe6bc81ad1ad91f5e3eb87ff1b963fd2912c079021606a40c8521f8c0600ca8e7c6c50f0d1ffe3eb8dcb0fae1f661458db48faf1f5c3ec8f6f1fea40a4179807904420e6c14f87ff114620640e7817306c2487c8e747d98fae09cc3ec517da2fa06ac0d48e0ca2fb390c0d68eae900b01ec0e7839b244a06423ecc2e91fde3d8403d81cf073605cc7c280eb0fb2394c15e81ab053a201442f87bd0fce48b23ecc3e301d60e6c0e782e901e21f6415c917d034e479e0f987e180f61fc43f6887d1146200c3f091e68fb30ba41cd80eb07c6073c03d829d0ffe228c3f6816f03e606a475c47d78fb21f5c821d00104e6410a3ebd22b1ede3fd48148f1300f20e6c1798221053e200444a87d7235d48ae9148273245548b60458003032148ae1748fef1ec23c04729807b039e0e6c08682bd053a201442f87e7032206ac0d68f8502f23ae2914c049244703c48695221857209328d7c1cf00c20da48d747d98fb2488a40dc021005e11323ecd2211fea3fbc6da8f611e0248740e7805d073601ec17491af0fb21f5c43e88951006206c14e830f239d488690e9220a44f17842875221a442365413a8f6ea4430bcc03c81cf244e0e6c110829f0ffe)) (q (ReplayFast.packedGroup 6 0xa7c400916d235e05b46c445b58b6a05e476645b585da08841cd829f100245b48d7829582e605e474a4195824e0bb4110807b00c21f5c14a8b7d077621ec6ea8d6d1b320e6c8e0807f0fc20a7c6c481f51006460c03385cd22c61f0c0ca84bb0b6a37b40f490f101b2378c17f84cd1be121ee8f28e6f10f6390a75cceb902de21ec7574eb990f63bba5bec295024e08845be8dd5100a47040858e539b1205b46bc4b7d852a049c8f28e6f2382394a3ecd16d02e61f6229ec221100a470408591d2852b049c1768221052a0eec29e8dd51b320e6c14f8803103a475214ac295034e049c176822100f601845be8dd51ada0e6c0e7807f053e20048c1916d0f8646bc25d8d891d03019c90a4b7d824e0bb411087d716fa39bc1cd829f100245b48d78e5382e6388a5bec2ed044246148c982b9053620048b68173162b1f648d787e784da3bea3ecd2591e3d0a560d381270fae0a5429e8d6d0bbf4614273453d85da08848f28e6f22fa0e6c14f880122da46bc0b78e228777073c0e28f9c853b069c8c980a11b3201440d48d78852b1f5c176822100c214f414a87d705fe034c10c85df0f2d0a563eb82ff00f60a541dd91e51baa0a746f842958fae41b46f58e7f052a0e6c0b982d506f248741d58b148a7b0bb411083dd063214f473787cd8736073c1b090ef053d14f68c2919309cf09b46d143bb80f639bc740829d8736073c261918e852b37ac8c98e7e824f1f5c7b08fef0fce36d43ec8e53006e037409382fd053a14f47c281c50776139c178901d0f9a0314081901516fa01c444987ab0f5a0a543ef87b721e606525bec47908da118480d900720160ff4321844c8f9b0bc480e81c501ba00dc7c987ad0f621edc3f887bb811a169c0fa44e78fae3d847f787e71b6a1f6472981270a7a3e140e2829d01ba00dc02e8079234e3f1c2738103202a1eec03887ab0f5a1ec443287b70fe2023427481f48f77037401b805d08f211b4230901b200e402c02d861f07fa2df421887b5092a0232273cfef0fae3d843f38db50fb2394c093829d01ba14f47c281c5006e017403c84e70f561eb43d888650f6e1fc425d808d03ea12542e684e90a164052273c3bb038a0a7417e80dd006e017403c8f93203a0c9c15c808b0f6a1eec43287f1099e13340fa9019201617340f590f1246a3c021ddc1c5053a0bf406e803700ba01e41ee81f30fde1fb43f88291050a1ebc3db915920363f1c038808b011a0ae427380bb05e20a5480e92250e3a3ae419583bb02064052273c4950976139c80a81030e4e143229ec7d71ec23fbc3f38db50fb2394c093829d05fa037401b80ff07d21f3429e80b705e240747c987ab0f5a1f7c3db808b052a064408690008a7b1f5c7f787e70fb2394c29e8126a00305b478047cd87d203fc7b08db5053a0bf406e80371d72042c29e80b705e240743e68f9380e20cbc38e871f203611e480a453d9ec214f46da4d118f6e1f3c9344b7d80f24764432453d853a03748d38fc707d20bf429e47cd8f561eb43ef87b703220a54045453d81fe344440c429d85fa037401b805d00f2069c0d581ad1f0a3ae407f83e903ba08640bd816d202e3c040e6810d053a1eac3d787d302a614f480c878f0bbe407480a84c305e245ea14ec071052211dc19792212035049e3f38db50fb2394c06e80371fde3d843eb900105de0e6c0e7829d234e46043f08fc70f6a1eac045808d00e20ae424a81271d720eec80a87cd02063e147c981f507ba173419380d70a151f363f38db51fde400417787d91ca6037414e91a71f8e00dc7b091810f5601c43da808d01160ae40938eb90776405424a81cf00ba01e468887d701fe1f3406b84bb064e02ec40e90e68f9b03fc28687258e4a1e1a1ddc05708da48c48034127a3021f34085917f024e04a410d834d082a093402d9006853b3d847f787e71b6a1f6472980dd1a221f5c0d581ad1f0a3ae407f82851f8e0eec14e8819864e0b4c3c3429d9ec2394c0d68eb900ae1f5c0d58f8501fe3fbc800839b05de439c1d588190522460c80d829f053a086c15c808904a20cac364861f0e4e1c7435d84b316f90eee80081cf07360bbc02e905902da48741dd5059a002073c1778079103a416405d526d8bbe0862873c3dd245e05b490e505989760bfc80e84c3099e405480c85df21ce1e4a3ecc7e71b6a34443eb80f50fb20bf41428fc700a641623eccf611fde1f647c2900124da1f9c6da80e510f51f6693687d701ea1f9c6da8fef1ec2344493981b71d7200e43ec900105fa0fa47b783268fb3042c3ec526d8fae1f9c6da81a724d949ce3f38db50fae49b68c282851f8d478e0f583daa3030e6c17787df0ffa4604007829e865b0fa417e80f500a60b4419647d9900a460410d821f0fc63f1c3e880530fb146061cd81cf03213dbe16a87868fcf1f5c7f780fb24da394c7b087e71f0a07140d580df10f6400417e91811edd47263dc87bb0fa21fc4093839103e5460606f8041057e0a1c8d3808b20360bc43dd901d0fe21c748e481f290f70bbc1cd83e11f251f9e72980fb1fde05e475c803f035a1f9c80082fd07d20c9c19782b90e0e05cc78091e30f7221ec04580af0162038c80a871f2301478e08587d122da478a910c72720291f9e0d6803f02160bbc1cd81cf22fe064410d821f0fc61f9c7e387d1237a0134093829d069a) (ReplayFast.packedGroup 6 0x100c21740ab8bbe02aa094c4d3089902ae09387d70876065409387d703e20bf4055832d053a05e409443818f0e0b5491b40ab85fa0cb4055829d9ada038c06f8deb1b320fa413d87e71bdd02ae055812982520a7406f826d24810a76136923a825304a406f80ed1cfd04a672180e31f6d02ae0b983e905fa088405580af01b6018419382b9053620048de87d122da1ef414e810b0702038c0d6803f077604a400980911e7a104c89c8f2a87034964711432d85fa036c1c0832d1b3203b46f5826d04f6368c8e38dee870301242da41f1832a049c1c081f109ce1f342db853d1ada037c6cc47cd89ce0e040938221032a02bc3e68dd51b320e6c14f87d910051f3602885b581b6434a29ec221015e0e6c8e0829f100620740b78eef243a0f8491744e78702049c0ca80af02f205b46f841f18702048c0938221032a02bc3eb853d1bc6139c7218e6f03e21f32273c7d7024e06541c081a7230a139c05781230a7a378c0d3816f162914f60d3887b0b6a35b46ca8df08703049c1108195015e1f5c3f083810a7a201490b826d1fb12016110839b100a0a7c08588031d5e1f6640e83e106c248ba2dbce6f01be3e7229ec12704421f5c0ca80db015e1f841c0853d02e6393c2db80e320da09b48218fd88a7b0884024853d0fb2200414d82b9232602941368ded1fb10e066ea83811af116de11091c10b6d393e73791c11c451f860d38e4f22fa461472981a90fc1394e1368eb49c9f069c43d8b151b2a05cc6b64d95a30a05cc2734b15844237c46ca8221230a464c15c829b100245b458a4d959cde36547114df1844237546c48d95873646bc8cd829e914f1bcc3c841958bbe065240cc4e108991ffe19c8354832b1f5c0ca8dc5024e09b490b8fd0808b042c02247e7820647423f2c4c110c91f3e03381e701b11e6e3b585c30f2906560ca85df84f2049a2dbce2322fe3a5214ac6c50d79065609387d7032a0a5421dc43b1b2913a637e8790887709b490b8f5c852b0bf4176822100f6018414a80fb01ea03fc0818d6d1b3237ac0d581c509d209ec6f7843b0f861f248c1885f05360ae419487070e3a48e2274c0fb020637ac07f8d9905da01ec03083dd03e61fac432843b8986490a14ac2fd05da088403d8061052a13a46c4806703ce16dc6cc81c504da09ec6d18def0bbe35b40d5843b03e60f74193832f05721c74393829b1be237ac8c184c30f8510ee03d87ed0fd6460c21d88648bbf01fc8d2918501b20f740d3914e8b6f0a5417684e91b12322c17e83e90b6e0cb46b691a71032368a196cc8b065a139a2dbc1a702da177c3ff44e985fa0bb4110807b00c2073492c827b0faa43ac6f79183017610ee14d82b906561c743938df1098637aa14ac2fd05da0a5421d84e90b6e469c0b7879b038a485c7c1479b85da469c90b82ed00f601847c18eb504f6042c01f8fe52392022c15c832b064e1c7439383dd1fce3f840f984c30f3d16de04387e489d310ec176807b00c213a43f391a70f9e07ac2db8eef1df63cfc91690431e563cf4021849d0982229a2dbd217021a0bb403d8f831fc649643cd85b70fa6454a3e7c43b0fce01943e78e31802e434a3e7c4e905fa0bb4110807b00c2036425d88650f861fac8c1829b05721f3c193915f1ddd34462fb86228fcf021c3f9917c887705cc1f482fd05da08840bc832705720a6c40091bd22da1ef4911829da4b23a5214ac43b053a0a543f34ce98d82335e37386ba8fcb05bc8be429583ce019417e82ed044201ec030807f01b212ec3f281c5052a1f2405d81a7237a1fc40f991c305350a7614e87e784da485c727429d89d20a746748cd720b61f9a674c7e500fe019417e82ed00f61f3c0f58ce90f3604342db81f524b61fba674cd4b04da416c7f147e599d2416c3f0c26d1f051f3e176807b00c2036425d925b22f50a761768221034e0a748c282b9053620048b692590fcd13a60e281cd1ddd10ee0b9843b034e0eec7118cd7065a1f9a1ddc1dd07d20bf41768221039a04343f2839907b60d741dd915a88770fa417e843b1c4646143f3443b85da088492c83bb8faa0c9c8c182b905350a56032807b00fe464c06c82b9097646420cac12705da088403d80610fae065407d80f501fe040c6ca8dd51b3235b41dd8deb073606ac3f087e5053e46040fa800323061ed43e184e90119065609382ed0fae06547b88d9508763d5c0e482951c62344477287cf035e05bc7504d11852a38c421d8f5700c20da43f98ea1007e06bc0a881091a221f523f9c04b21a50a5621d8f5703920bb414a81a70f9f0f841b081f30fe61eee40f83b888771eec21d925d00920d840db8ea1034e0bb411081d3021245243ea87cf2306011414d8f5d057202946f6c207245a410c19886cb095d1eee14a843b9c6249741b481d3087605e4750443b85da088403d8061007e04248a487d50fb643ac3ce914701760fd412e84bb087618b42268f74852b46141368f5c832b049c17682210fae065414a83bb1bc637b46ea8d99073620148c087e100061ed43dd4ded85da469c6f692171fb137b6110917f23823ae26f1c08705da08840d5917d1b323e741cd829f100245b48d7816f1ddd0a56110887b052a37548bf91c11ca50a5617691a7052a45cc7ec4b7d85fe1c741954295844245fc8e0829490f7021c1768221035a16d46ea87ff0736))) (q (q (ReplayFast.packedGroup 6 0x31c013816b128247444d688b7134216b446348e7a3363aa40d68e3c916f031c013816b23a226b44a088e7019224641ed88b70f36031c05e821923812466063802702d647444d6894111ce474c10a89190b4647640c5491f9c5e3d4248cc8b1123e063c751857d1231474e4a091d2a38322c48e0818f1d4701fc04091d51d4547661c488ad06b6485c1f951d59eb606bc71a51d1818e009c0b5894102da47348e891d38b46167446451d1924a231c1c488fb028216b44d051cd8b8617928e4c50f096922de2d1838d116d46c601b8071236221fa8e3c2070379470e10383eea383247c2bd8928a35f01fc04082090379469e49f8969070a24424a0c07f0102244c0b681be922701fc04081bc91cf009c063816b1d3e22cc8d388e71cbe252a473ce9f1166250409c88e70712244a4a0ce9f1166469c489807f010206e41038941235e0d5c1c288e6a35f1d04888838d1295469e03f808102e205d40dc4e9f8b46250a717ce9f035e38ba8cdc1a90356381a8c8c1ad1c8d463e180822b04c9461e8e6914da29a45228c0c0ff04460bec128832b22ff1b243c3517d85f6457a8b7c0550149458e0b285190a62158c2b284df219908c611882330e91457e1118264a2af18dc2205153821a20c2263c07d098e2192840d0810b9e175c7d55081a102174c7d4514f83c60e940ce50ff81fe43ce0ee80d8a1e303fc0ef80d8a1df138422850e785f20ac419586c10d6d41be39384d30a1941b617c82c91ff708941574dd1a0da374413c8ffaa0db0a34139828b1b79416e33f8679181919be33786730cd23022308c5f10c21416680580d901020eb281cc499092e38223f0c7e10879407635f86c50915406e08080f31c1d40662308440a02f195413550158d461b82805c08306060362803c6c50d714006084810d1bf5363608e91369b1336343518d889063017c4184fef80b600ca7f3c5ff1fcb1dc43a44fe3812e0b727f0c4cd0c5e10fa7ecc0d7018a3f4690582649f3b078408b816a9f27153c7c4c4df08a13bee26c8efa9f0b071c8b7815686630b5407a80a486530cc406183289f070ef41a083a69ee3027c0e04b0d961a1a1c7b0c67d161d2c36589868116193d767ae83f29d73085475c4f5da0ba17aa781c3631e053d5e2f7860e9e7f04e41ab4f1f82820d5a772c7671dc93c0636087869df710142264eb98bd617941f9905d07dd10de3688786885b10b400e84369cdf129421b442f87fe10ba72fc765222127be19d83ac93d30cec1ac49e586760d5a4eec16513a71dcc2b449c78ee60df24dec7430c4a188c02d8401085d26b628c853293330ce41ac4981884a18a24b0c77302ca0df24a3c7510f0d241e2fb86b691bf083c1f748cd8bf600ca454c7511ca521de3a6922a90b3051429a48158bf617e40194075938e01d442c8875102a279472f89dd0e9a1e1c36785a113311c5e18d91f08d530eec3c8459b841a179a03ac075135a167c4e3439f8dea1bcc06c820d0a0e179a162c6f501b101d61cf874f10ee0e7c35489d30b361d3c16287910de61bd44548075041a179c38b8786841b08340fe80d8858b1d043a7839f058a21de46687870d9616bc4cc42c58e9e01dc03d87870d921b3473789dd11be21dc40482c5046a08f44838931828e0d62412c13b0a650e7e35489d30b360e7c4e388158b42167c4cc89ad0d4f1b14895459b80f201f42d885c3138e26f428b859a873f279479f899913d20e7c39f87350ea61db43b0893113de271c2cf898113590e7e4f289e90d52274c03c807d00f61e543c883b10dae0c2c353870510ee135c41288150bce3ae41cf81ef12c2251c1f383d1062624c446f838d0da63c7a4c0c9811e0222644398efa9e7f16844e34f1fa49227ba4c0c68513013c063bc856b071214cc0a089069df7397c91589dc9ddf0c841f94ee58d261df275ac32107e11aa635485a51d693b363a687869d7301e403d83b1073e0f0c4a34eb5a25626b2757c33b074d3a86190872c9cbf01f403d8e5e8d5301f403b807b0b4e16a42d28999119a26b436986c50d9e237c4f289dd0be21aa443b8809058a08d411e8907028e0d6a74ac4d50a0e0362737c07d00f61b2436089dd13ca397e2f886a89ca71b1c3c34e4f80fe03cc06c4e43a1fe036403f81bc811707cc937808a9be301540514def891e461c2494ded820249b26f1c7b7105d375617582f71cbd371683082e920dd36660ef81012409365602f8543112a43b40ac4d79807e017c06f8b1502a2347e3e987b4962b06bc045487b8ea21d34129481f8bfa1ada402c2e907c61f2440f83b49007038424d8043011d200601e845b087e1f868fe80708fb30bfc38f84d70e091f5e36984b68f9b172c3b587928c0b022c93781f48bbf047419d819c8b6f03ec2dac04f21a514f60b585510315139e1278251067a0d5a21dc0e30086127404744138d86498a204c32b01ae14321ddc7350f0d0e0629c85be865b181490f429d8c0e1d220cac409080e1d22093c07b05de455a055c7d7024e065406d80ab065a371407480dd206e396468f826f053a3f42196c0ab032a1f5c1c08f8901da40dc06f8e591a3e036c1964381824e065405583811cb2038c81b826d24cd0e063eb8127032a036c05580491a3e09b413d8fd120724614168832d245a081c19880a50e4612ba196c04907010a76029838083e3) (ReplayFast.packedGroup 6 0x1a3c34991fd245a13cc49c825b13cd20061fb8800a47723a411d895aa47348e42b6857912e548e64bb856f137147f634791fca46f245418a8938a46301ac03385190ac948b6493825b13a136966d290d6a45709743fc8158a447163c7b24f3980d601a40338f3906ca4042910c7670ef9487e03580690dda19828fec91704b625fa8f8c6cf128d4796034806706720dfa80fc419125536963b0806900ce163c2c5877d23fa1e443ca91e523a247c41e4837f067201a46d2901ea02701ac03486770872404a90ec5a51239486e2fa865ea42b10e4905c41920093f0e034920b05160a147e1520b80d201946d7827f1b3547f606880cd0b953d964b785a512ed1cce3ad87330a89369606780bf00ca0054011826d04f236947b2869304a547c60328025002a245c490891d23e247f421c892f0d1e24ac21982790832376a8fec06b00ca09e46f251f1922e01ac0348065004a00548068db70872116c49790090d1e10ca8f2c06900ce1e448e8901f06ca3d128e8c0d1017e47428ecc06900ce0f241bc51d58036098a8b5c7b1106611848b551d3856e0d041d4483b87ee115c21e482b905620ea8e4d0e5089944c6325915ea13f1be42fe8658a0530ffc24547a383920f843d14ffd8eda1e4a7c0c22f04c520f624086df10be20f20cbc599032d3d96139832f1b993d7e0e6810d02b13d4602f81d50f913d3e07981b301413c1620687489dcf02fc05e83ff00b200ca771c2ed04b93b860e981589d3f1d4485d49bf842e26fa70cc1bd0382044489b49f18b023a9c8e6816d1ea127ae281859a937f140c2f349b780d2099401480d88e2b1d8488787150f01268637689938ed21e424c1c7730e91251628d843092771064499c5f10c1924b63b683c90f2924960ee900a885f1894311805b085d239619f813506b122ce369809f05b9165e00c921a837302140419028815712cc05581b909661d2c21b41b990ea1d8434c877c815712cc43a80ab0d2e250c4728945127d02ae2598875127606e4055838f126502ae4c180c90052098c259887501960e3c0558597124a1c122cbc38f116602042cb8f80924b22cc042807f0106104c363892d05ba0b7c18682350e223d5c435c86b110922ce04280830dae1b644c989368b2f165c49240ab819603240428083010202ac35086d90e0a427a0dcc983019200a413188b3010227c449f825b1eca0e1c48889cb031e234c09c81b893271b1c35d4983932612cc43a898313d619dc4c4498393261a243388982932712cc43a89a10ec624ec34389929343199425988750efa268449dc9f7071e24ea4d0c6870cca1df42598993927e19f44f18943128b0e1c488494380fe020c368824705bd12ce25988b2837301fc0408207037122ce4a189451d3a3a7c45949438b3a250a46ec6a31ff9231610a83ee915b3c9c1b08f04896712cc72f84b3115a1c864e58e9d0b46234a259c8ad0966276c2ce89ca8c2b276c2d289b48b2b1da4898452b9222049446944b39d5212cc30a91c91e9e22dc2ca877f0a5623122cac5951dc223222cac4b30c2a47247a788b7223a14ae06580c7010226dc2e58ee6896718547a788b70ec214ac3908595223a472488880850102020c05585990b1e01fc70c877d0b6200ac00b88dd118a26fc0448413132610cc362879123a612ca390c5950e42447446e4721a392020c0408297223a23140c78f5f06ca3b8a2cad11d136d14ae3b091110efa16c439087910a5616544e185a513413d8e38287908e431d2c3c391c9019603240428083010202ac35087610f221df488887150e0a14ac34787210da91aae3558e25092e387a355c49909363cb230acea91ec514ae3a5808500fe009c0148081037e1e1c8e9852b0a5e051c38a84b106961d2435586150da9466e3b1877c9ec71d84888858f239214e406580c70b963d3c45b8081233623044d289a10b663b9e0c78ee706ca3d8a8e9c0cb017a474638d850ea39303248e0c02904c5466e2d2919a8e43032c05e808500fe00ac00b91c1086612c425b87210a1d470606580bd010a01fc36786932391466e2d688c89e9f3d3c492859d12513d3e456893f1cbf1d8447dc5912221231e2c38e5e915b3aa445688b10b462492456cf4f116e3aa446388fb11593d4628c85c30ed6158a47dc3890b46270c7a888fa915b22dc4648389115a3d462c6821502820612463cea9118e16b42d189a0918f23042cf88c692331b0448c4e199c320d947154f4f80fe02048e385a90b3a231a770c5a511813aa603f8081238d1f363e687969d471d141aa49418d963a8a48fc5af0b462652473c91f11ce0e6c4a0487580fe020c19088749d3b01fc0408e9c9d4f16044d6494180fe02044a088e69d47021403f8501096938e62f8860e923f020c48f8e39035606b47534e39923e01fc0418e03035238e274ec20f03793a3633e860e92833a741b48e8d1dc206bc70c48b7916e250401380c71d4605aa31dc63b0e913a8e88e88d30b46272a74ec07f01023d3474d81af1c5538f603f8017010600a43c38e2f90f60b7a43ac6cd05b9204e43a881299af19ec4c6491f80fe020c0408e2d1e9e06bc74e4919810a020c66b48e780fe0204473891e916f009c06388b702d624642c289411c5e167c4604e2f8b462462472c38f072a239248cc027018e22dc0b585891282231c2d489c2916f)) (q (ReplayFast.packedGroup 6 0x15b45fc4d5f83b208626acccf11abe174c6aa4cef9ab2173c2eb8ceea54323a4487838d11c5356667685d31ab14a7e2bc857b15b549fe550838d15b520f6264883c8c0b037c302453d83d214f2093c1cf024d369606f8da49c5f1e14717516b81d245aa6b7c5851add36560ea8d948f4f03a43d34f6589ca49fa6bac0611ec925fe233897e9ae735cc6ba419783a2065a8abc4cd22ad416e334905aa4ab038c92a506f820641ba87fc2fd21fd471608191c4962b00fc58a429985de0a62451c0ed1145226e178889a912b018c44a4893806e224a93cc05b24f1284617d8a10a53b07940cf4eb7807e3ada94dc6671ead405e18490169bdb077c6f6415180be0542039c0fb00e521fe06e887e920f1b0c483529983ca49b292cc63f24b144063589100a17f0c0485f529780b610c294ac741074d4a4e3a090f6a5230d041bd4e8d84763a32947c68f10994a361e48ffca51700b400c82528f831f04000800d0fc14a261118266a50f1dc41bf87450cbd4a162fb86c30c49407680e86b8a5071d1c1bf51b7809a46da940ce650315464626e83050d661c12771c2211dc53d6e02b814a949b167c2d685ab149938d671a91911eb549fe23090729ae31dc42fa865893571a1c3388c0e912326ac4484c47875a0b2487c487d935637d443e8df694872b545f48125148526ae6b889aa984f1a243438c0a8837311c20d8c26a4fb199c33d8679181d49ee4358710a4f30b2430f822504a149de07184c321a149d63008032a4e70ff4862408b816e02bc0d582bf0082022a938c643103143ee11590faa4db047c89b4a118c8a09a24ffc6c50c06122435b49f9942227e411d89fe942308dc11c8a10a4d30c9c366832ea4cf0c9c4f3832ea4c70214033837706de08bc3a4840d0065497632e865906ee1dbc0b5525ba4b62eac2b88bcca4b715b42ba8bb2a4b31cf439b8743045e490e17d8264a4770154050515580f204340e69154a46300742255223a446268c2ba899ca44715ec2b889b89b4b00fc6d2521f8bb6172a905c1c701d620c28e5c1af22c7037c0455153a1da110a885c8f50872241283bc5230e9138d60d781a91c6941d60ea854302a541ce839846d08e64232839d07308f241da80fc06b002a008c43d8cfc9d6f06bc75b4f6580f608843ce4eb781be02326d2c1af24e1363e3118d8b8e8614d26c1c06b00d21dbc32f497f88be25fa6bbc46308de375a6bacd7520ea11ec83b4d7588e211cc8484d7388b6119c23290829ae311942308467214535be3b991629acf37a422b8dde9acb115c6e449e78d9a1e1a4efcc8f08c632224ebc1c703ed275601280150e9e1d3421949af9bd6126c6b749ab935611dc23c90909357422423d908c934f20cc8bb90eb22f600240a9497f88b2376a4bdc5f50c4925be3a1873d0ac9240634f869d0bea18a2330c0cf017e1c8c34f86d1065518362f7860c8cbb198439e865c91b70da41798f8491731b4c04f84b890ab1da490f4853839a454a428c76b24611cce3998d731ac606ac6b847338e66359c0d68d8e8e6706bc0d48d648a8b4974493433390a2435c42685451b4a01ac01280150046214c2c7858b0666256448a895112a613cc8fe89631dca1a44219895b04a648ec4af841908723f6a199d0d710a6162c2c78851109a3694035806900ca009400a83910666249c48e892109e624e43488693125e24ac2198439083221546eb4333a1ae162c2c78851109a1dec2b58da500d2019c8fe837f11fa23cc47a833309e614544848ee50d22240448285ef0e65214e86b858f10a221342a290d71b4a01ac0348025002a0e2c4ac895109e6162c4b189530d221a4c4af843312b610e412d920a90a3488c86b4545a1ae163c2a2884d8ec21df22f6c4950869177e36486228a8b3d942f686930d1e177c09190d71b4a162c4268545134613cc4d74545a1ae15ac6d288b909e61512426cda508da407a2f6c5df024617b442688510d2216944d748518bbe048c2f6884d10a216944d348518bbe048c2f6884d24b6177c86b817b0b16048c6d285ed109a009400a843300d6019401185a5135626744d784391dde094446d82391fb611b46d0484da1ae15ac4bb89a3139a275c2c584190d2215164dc89d10a2a151488585288bdb369486b85df02461dec332856b00d601a44b78977134627342c58419137214542948851109a21b4429893b0c1a15144ea85ed13a225ce37b866292df13cc92d45df8bbe435c6d28025002a3d946ba84330d1e1a4c2c5896f09e622e44d7496f80d601a403289b913a210e475b82791aed22e62d289d68bbf177c13c8f651b4a1d2c035806908c211b492c900490ab09e480245dfa1ae1d2c066806700ca277c4b7858b030225cc10385151172049447691fd06ae0d6c19987450bbe215405f806900ca00546c981ad239635a242ac973122e1d7c86b877b0ad63694035806900ce01941b289e706c2362c2a3897b1b0621543c7888d0cc617bc4bf49dfa4923694034806700ca490c80f8d851b620d948ec89e7124e13b4279891b0d96277a80fcda500d601a4033806508aa361c6d9836523b224744f3901e9aeb01ac6ba846108da3b3a6bac06b00ca35dc22a8d7493bf019c03289af1272277c20c83651b0949762798938a4b716944b752598f0e490e01280150c3610ca920c43704a547f63b391e493cf) (q (ReplayFast.packedGroup 6 0x27aa52cca5926324e169c285a10b3a30929c2cc590b4e308a0d8c1b107dd4e0e9a383a6a7031dc49bfc6010e91316e62d859d18c54cce9998bcca63b4c745e1537da58e31642d18a6ea58f16742d48a6a95c32b842d08afc94b34c64247809714b2025c96393190922102c1ff937511214dee87d83a6a6471d0c39f9322a6e70eb41d4830305612bfe57f859d160d283e9b98a0f0b462bf29b9c59d0b522832963c09726e64c1c24784d109ba3a84963537987124dde5b1859d16b54dd609d8534a6e74c64247809714b24c641c98ba1a6e22e842d08bbca6e316742d38b9ea6cb42f43bc534b9466167451a532384be198a98cc097260f1d3c7894eb98b1a3ae2973c5a911a12b7636485f50d1a188a09fc13f0065296626889eb8b1a178a459cb090b52284a448c89115c216bc50748918b4e16a4503409791221b2c92480969123025c101c891091d025e52c809715ba1b2c10188b313d64b3436588b313d6025c3c3873526960e2496dcb470b3a2d22964ca8f0b3a2a42459c6cb11664b2498c48b386421b2c459420395ba1b2c52c809715d2080c4f592e68407025c57486cb07ba021419092c504064b9a56eca59012e123c24880d709a213740188ea105624b6c2688f8315ba0e2494acb390b422d1a56ecae915ba28248a292e69d431b347504a59812e4a549958a5926162eca52cd295012e4cac9914a5794ae16742d18a5894af30cc2d48a56a5f72ea42ce8baa973b16845ce52db98764b562d08c1aa59b30ec2ce8c42875f0d041d75295812e2bbc55c809726564c1a7f1c38516b902862cf8c5e812f025c0508891091e1aa63659248812f0f0c9638797012e4a52050c6a903fa4b3436580970bce3f8c05052cda656167c2d58b3b173e0e3461152cb8d923b3294ac4dd091d4166332884c8d53307404b8fe325f6124c01883ff0d521bd41588a670d961e1c94a873b25aa416428291269fc71b2c96d4a678b5a299a04bc6cb25f602143c392db25964b5439a83d3012e3f8a963c3c30f2e4a5426e86f526ca124a354c6cb0d513d3e131866298ab167c2d28c5494cf167c2d28a6693d707f48a292c683fb134496640a1a5f602142498def003a03cc3c38f4f01421cec1d683a903fa27aa8f3c59f23cd2a061c48a80a6df0e245ac51e78b562b7a459c8b30542479a9b6c5a50b3e31629b5c39117854da62d58c22a6cf167c2d28afc983b167c2d585a518394d9601882b0a59b140424752c7810a140496687870bce035c06a92c70e760fa488483a7033e00b415852cd8926007496689bf01414d8e2a18e12a6c316ac52a4a538b56294a9afc01b23414d7639f8794a6b7169451053598726289a466c62b0c4a10a446642038a02179c479820315714d5e1c48b48a6ab16a457553538afe2b328dcd1b90e614d462d28a6ea69f1694507534b9f060ef49a343bf8ee605942b142038f0e26fc39d8203220a036439683bf26954d3688283f2a6970c141d353498a021ca29a3d0fb252124ee33f893aa68b1d843c84add8b5e2b729a1c5ab14594d0610a85e49e0b102c782533f8d1a4cbc32e872f1ae244f295bc341077a0ea2527d2b715d5292e527933f1496169c52c533f8b5216bc60a4a4f8b5616942d68a4ea67b014c051533b94c216bc60d5339973a16bc5175337a61a2bbc99ad31f17654c369869308a6670e145b45331870a2d0a5d1c39317454cbe2fa868d0c494b1626892c4a65b1344246532b87a21db43ca53298ede1962993c3411fcd4c9620284d909194c8e1c2932187262d3a98fc385169d4c761c28b60a6370e2c5585295a52a1e5298cc32105b60b7496382d709261cec01783ad074e078c0cf4fe38e2e3f8c06c53178ec6198a98ac13300654c4e24984d109714b0e1c88bd490b3109c42c52a1a5424b0c988c9670712245204bc2a125f6229c3ca849307420f541ff9059012e141425c4e19841e3862987c39117ad4c361c9930b87122c72956c39325594bf61c48b20a5f7009497d51e7a5fa0c848f392c7004a124a984cab9260f0e3455252b9a5722b02982d2eb157d4c0e1c68aa8a60307ec06c52ff8822199449952fd813e021426e8493004a0ffc45c850501b21e1c0cc873b037a07741d452fb81a2124a97cc40d09251e661e88798a3cf027c04283211d424b1c24f850523ce066406c47998eda1e6297bc7690cc54bd61828796a5e74b9c57452f18d0a1de2977c37d25db078408b819ea5d70e3455552e98b3a2c12973c59d15d54b96081832ea5c70f3c1be52e18aea15fc5f152df8a421d22448c761114d057e0af856890fb224443e52dd871e2aaa96dc3bb114d4b66290816913a54b5e02d8432a5ab0f5496552d381de477a968c38f14014b3e20c8d36a59b14046f752cb87761e52964c2a1010a0c849638493004a00bc1ff92c92596479e3c384b90e7614148f383a8a5970c849638085012e03643c383c10e760ea2964c3a5033e07641f852c789fa4b1626e872c93d70c0c4f5900aa5034a040c452c387264b061c2893ca57f4a7c57952bd8896198a95dc89f0ef14ae61c68aac849310a4124862896db0e145b652b798860e4c5d552b587262f12959c38916c52d961c48b649f0b017c7c252b18af215ec52452af8cf624ea956c38916494aae8698180a5530c841f652a784560c0415b52a58ec21e52951c5790af6) (ReplayFast.packedGroup 6 0x4c645a14b5f87a22d0e5a1838d26422a925a1d30b15712c0e0fe93b6950f1b2c25b4a8587a24c62527c59f16b10d468f39397150a07f45278a8706a20e4c61f81fd272e2a145278a8725d60d460fe8c651532313c584823d06a230fc5b44351866a1d7c1a84a87949e2f345438bc9176e2afc11e925b0eae219c3348679178e2f2c2ca83d116460cd41a84b0187262baa542c5a515092a5637985ca950b07f49cb8a85276e30fc1c99308950b2ecc5d38ab9150a2ebc92d8757047a219c3348679175a2ec42ca83d12615219e3bc90bd1c71082e10580d8901f167c62941fda23a07f2308cc570b3e3102293c67d062a49ec71c41fda6f607f21a8c5f10a2a1e84433880f0c22149c1a84a91805a2d0a53fca950b3e2a420fed12f03fa3bf488d8a7f26ce167c6124a7f94fe2baa547c09b038129fe5a48385175529e611a835890d7169496d477f8b3a169454745839c72144e404886e83fb1d2c09985830f0e1b2c0fe910907860664887937b279e1b5c3bf93890a261d762d28c388a27144c387c5a527a1144e28984f30cf61c3c44185a5259221a411e8e39186d144e2d2859d17c907f62c1874b0f0e1b2c77e813322361d7428981fd16da2f3a0fec1fd0b3a0e145af451382661d2c77e85830f0e446c3ae851310d60e149bb486b8b3a2efa289c1fd0a2616741c28a7e8a2708f4189859d25fe13cc33d8fe30e2507f62d2859d17822c845d485f1066a445409d858f03fa2ed429988670ebe144c3d0475d8d961d742ce8b028ebb2bfc3ae886b0b3a29e2435d0590b4a16745748ad1160213cc43581fc9fc7220c4348e391fc54e262d29388a7a3167461a53898b3a2ba23aec59d157917ce2f9875d0db2096c31c4f0589b6172a38ac4dd1e0a124a2c1c13327120f0c9bd8c130e96160c3c387150da94f3e1e187cca71316742d38efd279e4e245cf53cf8b3a169c9e6d11b15bd4bfe1c28b3083fb163c0fe92ff0f054f269b983ad005a4f229e5c19508a54f26018852304614f1e1848f8090471ea4411451f8a3e430a3e6ceaf0f9a0ac49e2c22521d11f3606b83050f994f0e0cc84e30b954f063b48792a72f0cec79f532f8a3e1d2257ecaeb0b3e2bf277ec3d11df904ce0998877182530969cb8bbc9837306c61251098786442260dc5a50b4e306a612cc430b563092979c4db09194a462fa8626983b1b249974c13983a304a8f3c3c3238530ce8f392f2982b3e0c87d876d2521304e60a85a70b3a304a60acc150b4230ca7f2c74d0bea3f929dfcbd90b4e2f9a9dec4210c512a7e1c78397153d4eee1c48b2ca7732da42bc8b36a6a70e1c5a7529fa53e2b6c584857915dd4a7e9dc929f26a54ee6569857d15d54ec65a4857d16654c4e2d292e18b3e2ef2951c3950ae70e1c989456f8ade4a8c97085729873167461c53af87060e9a2b7d3b1275e15ba9dbc59d18754ed610393b383763e740c253b1985a310c2bb8be6a75f15c42be8bf2a75b020401493728adf30142b78c4e8ae730c42b98bf0840704ec2c782030a6523fe47f88fd26294eae2ba8acea6f71d841e1939f221e138c2e580c726f54ea626d84dd26894e962f986d90d494e8e9828b08826704cc19d93a1828e0d5a099c8770266244a9cec59d15a14c6e98d8ac89227244c570537183ba06ea9aec2f901ea0caa5d0c6870d162b62489c5a70b3a2b7a1d5c3a90756020c1c1461b8102020c1d541338c3604cc212813b17420f0c10381c107e203d48b7461b82661d3448987870c36213298ac38300662d0e0cd9372922704cc212839327090e0e1a3834900650516040807f037d04ce88a93a50b622d0c3b0833307064e744898535028a04cc06584db09be439498a840e870721dc9d2838326ba4e841e193a296872d0c9ba41b1878606c4884c3ab0752020c3a09108968721dc9d2838326ba4e841e1937107260e145a153a5a74a4dd2949d293273d4e9e1e183eea74b0e0c9ae873f273e21dc9d1d37127130e149c14b4396c216845a153838b4e167459d531387222ca23ccd313096d0e0e3a6834107a21db47ee83a703320e0c158938304610e0e1e88341074e0e0c06b83050f324e842e585510a614d769ae9374922743642e5891326f707949c4535da6ba4e841e1938326f54d769ba873f273e4d749bdd37b03fa4cca9d0c519274544261e1910907564e46182879296a71d5c3ac8b52a6f744549c8937487070d041e8876d26f60e0a9c8d3a127064e8c1e19390a7471d1c39f83a903ca172c2718792a7071d1c39f83d127054e869d09374a2030e9c8808748a7431cfc9cf939126bb0f449ae539f87861e529cec74d068e17ec3a4539b8cca466a8b8c05f22e1082e10583f0a73304ec8cb5397870a2d62948c3bd25214c563a185fb0bf24c5429a5395877a470a9c9d33327230e241c98b22a71f097c9c6c65f0cb64e2e270844aa713034c0f59108a70f0e145a3534796b2168459e531986824e0a0fec58f03f942ce1de8f830ee64d1a7eec34107a20ea27edc34107a20e9a536ca6d0b4a16a452e4c3f86820f443b6938294db30fc2d68a6c98ab30dc62a4efd86821d9c9c14c378b4a167461b4c5598aa30fa435c86b21653be652c8ef908da11546d04ef99dfa150c7ee4a599fb6150c77c49eb82f60fba101c73f225907f609d8536812f025c0fe9307040507f604b8a5903fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3461c851e938f05945d889c71b0b0c1c1324d8189be1132632c54310a5317e89b81ba93070ce44c14c5d9b9a413422d905098b711646f341ed965a2ccc2bd8b36833306641e781fb02c207b2098d0c3182a04c25e6c771178a1d225d9cbcd176520f6351883c98b30ff460a4bcd8b4a2f3262bc3911775314e2d28c3e98830e5c1ca8aba987f0e541cb8ab8826304c41ab4c398ee64b7a61bcea30c491bae35e86eb055d30960988032982b0cf419f8032911b108c4464bc586862f125e4c05524652f161a28032976b13542854b679b92150c6c04b6586120992446c14711ca0d6419e8032911722344454b538ee614841a28748968707040df81fb226d2c465428bb29607027c25a4b0182ca0de254fc13906b52a5e4ee859295274ee45a74a9187be0f847ca47c180c61f02542c39115dd263e6e88291051a09ec6d74113822604543a449238d1e1d8c32f48ff840a4c02446c391072a2f32445cb09072e2afa435c8230ae715cc98d485995920c545894823872a2a7a242c4b51bde121487047cd971e15dc5d346399e5a36142308f28814318e409980a1187e445409d82090f9a3e740dd47cd827606123afd2c31621199e3a09110841b178c2f585c5041918e6099858d014304cc43580a08a27167c2d58b3a814318e428983410676149c05046398142144c19d83412619144e0508513187e3cfc293c59f1759144e61f80a11e7e4c321f3c7710cb507f62e189a0814302840fe83e6881b162410491cc87cf0f9c435813287cf0d0419d83d3266a167c98e43d3960a0d7e2cf8aee83fb04cc3a088fa814307f4050835f06a1028605081fc873f1bbc396435f918e04ca189c2390a4d02869d681330b8646341ea879b0ed623fc36b83b10786231c1af80a102664eb42e183d50ed623fc8c686d70f360ec41e1932b118e0d7c189859f16850c4e099879b118e0f0c8c686d7092a1d442cf8b0317862a5c5ff8313255e19ec93d435f952626cc5d9839f0362312c2f3888b062649f40f7871110460f9a1a4c513058d07f60fe834906a30d442cf92d486a34da461d434987aa04cc9d692490daa0d2410783c307e21c64887434982661d8492486d515c20d242cf85a1131e0e7c2e28e95041a16442f543499dfa0d242d58b9f16760e149e643499dfa2ea49c3911b15d107f609981fd10d60d242cf8bb306a21db45a7838506bd0d465d9835106bf3cfc5774349892a2f0c62f8c3b152e31342f8851506921cd43a9876d0ed22c0c5b08c5d0626199c36c871111062214446887106be18e21a4c9c907aa04cc54893ad150a4c74582875110b24f241a4875f0e920f4c2069315044e04e41ac41fd82662a449d6874b1dfa1d849e483490ebe0f0c0fe8023002a248c2cf8951123a0e143e688f2924725544918385223623e20fec74b0ec21d7c1e981fd0e912bfe8a5929a87ab0f540cc83a895c30f4c37a879286a32a1498f41fd83321d2c9d68133081a07f4303801b08660d4254cc5c50f2d0e7e1cf879091ff0f4c97a83a683fb04cc0cc81b10c024c5404d888b0b8a083497c81c100b207f2445c7910bce1c04106486b841e4e9a206c403081a07f242cc14306ad1f3612883548ebf44043c9435183fa4ea4249434983321cfc29180250806102c0fe833587a64e441d341fd836212c40d980950bce171406c41b18a0613ec06c4133836204cc19a81fd18c60d2409981b103fa0cd46318351160e0e4c1c48bc5272a2d8a1a8d3a116010d2619d834125662c1a19acbb506820cec19a81b102664de457f4347a55a4ae219ac1b103fa04cc62d41b186a20cd43a081b1222a222a0d8c1b10f9a0cd41a081fd272506c619a833b0f9a0d241a88341068e1d1c98281b115c214d442c841f11fd0d260fe87cd066a1d1c1a889d913b60d241a3875f27091f363e6911510d51f3619a874111161f3419a834106762a062ce8bac90db19ec56d47cd83fa0cd43e6874706920d1c436488b878644249cf93c30f2521b62ce9385139627243afc8590066107c9ba433597922ed419a8c2503fa319460a8b64866b2c0488a8335176a2c046128bc9182a2a0411e83890ebe19e45b39307268d1d7e5a988670ad604ec9da4335960244545e48bb503fa2a6411e8b0118b2313c28b886d16d21d7c19a486d982a309219ac5f1066a222c9c2886d260e38e4633867b180930965e48bb503fa30fc9c94bcf8bfe49d25e5caf30aee2b4a5e4d1e716022ed40fe93a1187e4e8a5e3c41f0a692f0602d8431177f00c41284bb58b3a2ed25dbc0ed23bd2ed68f38c3f176a3cfc5d64bb58b3a2edc87b83c3074e081c5da4bb7987e3cfc5db81fd26392ede0fe8b04976b0e941f74b5f96be2e925d8c77322512c0609983510f9a2c049cb8b0717620e2460a8b6297630d440998b010f9a4e5c95a8b06960304cc1a8870e8f9b0d440fe813318c61694622435186a221ac5d88b01176a1f34859859f26de4d9a5dac86b272e2c045d892e107264d9a580cbb106a221ac58087cd15d642cc9ab47cd878644240cc87cc960321ac5d88bab272e2c022c1c6790b0642b25d8c86b03fa4db46214bafa6662c22435c5a510d52eb65d6839326052eb697e8abc96db1bb44d0872b20ba1ca25afd33115c92d0e98e8b04960731847898c2290d70d440fe8b03272e2d0c8599389071221aa5a1cb5f0ed6) (ReplayFast.packedGroup 6 0x16cc2d289508b670e4c4e845418c720ccc86b858f0b4a26742d9899e86cf1504479912f0c7215044798367254227642ecc06700ca1d4a2a0c5a50c710d9e47a8639115a243c3ab8575047a01a4033837f0e7623b42ec8909117e227c43189cd11da18e41b384ed1e2623c21b3c54106cd22fe3bc91250cca249c482436780ce01941b345d991da23d448787570c7215d4033806525e213cc44f8863139a15041b3c5a90bb222ac0f78366915b435c2c789b8912f15ac41292228ecb18e42ce89c8847b08f43b287a10ec2243c3b692c08f431d844b34765847a1d941c9838d0eda238a3b2c8e907121db448a4753840e0d9e09d8180847b18e44d183670eca1d4c11e46358b4a16a445f423d8ed21db431a889910d21cd43c38389125e1e8446b85a712361b2c3678939125608f494d47a18da6169c48d47538eda18e42ba87528c6b18d44e947538712248231ad1250712245a1b3c6390eca23d41b385418b6623e21b3c76d11c6268c31c876500d601a403383670a8240447ff8efe8a831d943b4910b11d90d9e3b688e30ed2241447a85750ea6019c78e86370c661de444b836706ca3d2c3c583611e490d9e3b489050c6a1db44718753115a15041b387a0915b1e343c48769120a18dc3b688e300d2019c4564f1d8eda238c03580671e721e341b283611e393ffe3c683631ffd296607281f3231601c24f6c45b20f9268e3b286390ec21da43b689c1131627b449e843913463ce43c691c325cd268e3b085b313911d9631c87651346296488a92e694b3268c3b98a590c720e2488a90138b5222ba52cc639222a27662d488aa93a70e2449749a38eca18e44d189d18b4a26ca4d1c9a3139b18e44dcc5a511e5268e31c8773071248724bbc76d23c9249e035806900ce4a1a47ec6d7268918e69ca89d900d601a44e98927070e23f488e8977137218e43a087631e3e274491689a30872404c91c877b201d18e69ca89d913a644744dc863912ee01ac0348025002a1df489686910d26268c21989d1245a48544e649d3a72a276419985b10c7201ac0348067004a005401191fd1dca447c3b388fd04a627341bf823b12ee1d1c4e9858f1372268c219841914b13be62a187e092471b34190872a8c7318e447e93ad272201ac0338065004a0054011839513b20ccc3b189232336447489689cd04a626e411d91d112ee10cc77c4639a75a18e48cd89d9071e249c549c77123c918e69c893ad0c822a4c4e6806b00d2019c0328025002a4794493838f13b20ccc88e912d23a225dc21989b91346106431c83650a864012549d3ad2722248c4ec8a930c820e3c8f2892695274eb449189d90bea01ac0348a93071e249a491c5f500d601a449153ada72203440678705272a276442693a38d324e863619248a72b0e5c1c793a112b14e469c8939513b20e3c9d0d1d9124d4e5619985b126894e464ac839707220e2c4ec88fd23fa249a9c3c7af00e14dde182823123a54abe32a8b64a2d7448412950dd897e45aa2c3c7650b0d299e36092ae94af299c52b42498da609224c0c6cf13012c5606f8b1496bb1d9c47d48db80c2236a402c1c910092d0616490dc934f017c4d3488988da00f403847e1a2d6118487588890022000c3f0485380f2214a3c0c31f063203622c3c5870f0128963b487030f2524de2c491cc926b2d745128937126a4ddc5a08b4d8f3646341e683cb09ae4e5406c4b41a6ee2d749c385db0b1a2d349c893a109f62d029c8ca25126e24d49c883cd079606c45a0c5ab16814e865128937126a4e4c997939582060fca9c9c3eb0fb21e5a9c3ca2526ee2d7449b893527264e1c1f75393944a17142f253918ed21e4c3ca83eb0e06171c9035387879a4cbc07e9280a6f7268437685950d1a4174395537996da16529bbce5f16e62c9e1cb8b26a6df048c0c0536982d60cfc1ab4b5d944a17ac2c68b5d16994d9e3c785e6a6af04048ca5341846a184a5aec59f16b928961048a24a66b163429942c58de60b12512ca250b462d72999d32f0f261e541f783ed26630bfc878532f879a0f2c06c4217842e0fc2990c58d26814c7e35c90bf0cc54c7603f8085096d316e6b98ddd18b637da98dcbc518712a065409314a63305741bf40f18e7e1d0409040a581e202927d0c5f90846188a548ca91208e0f947d04b9d973a2e7c2d58ba8a62b4e4c982530da2b21eb2985c03f0392458a329c6530e914c2610781c097bb4efc2d285ab17b92a4e3b8865e83db07b4549488d88562232981c51d226d4c06953865b25ff1b9437882b6875700cc0cd83aaa5fb1dcc99752f9872e169c96f4131849604c297ac397072a2ad2970cb1125c216ac975c39115c94b862d58ba4a5bf0e5455b52d5a6d62c12964c24d2587088c5d852b9872a2af295acc5311153f9e19c8fe697230a5c16147cd8f9a15c42be8b90973b167c5ce52b38846146c29a52af8dca1ae2856c22521592a0e1c58a82a55b020404183aca1670214859527d83d60ea293dc2f90565495606b9254a4eb0be415751b581a646d292dc2fd064d49560628326a467010c92a514b840e0fc288dc225056944060f19136a1670ffc01950ad81ae0aba7f1c1530012219277ec10902a53a8e27085689d2b0c0c15b4def8d460a6a6f3c40b091537460a385351b9b1d1c1ab4daf8b1a14da0f6d3b10afe07b228fc74d1306)) (q (ReplayFast.packedGroup 6 0x5944b09129077e159418384df180115ee51885250e961d448e692bf1186081c445857b18ad230e8e68a311339225e518856b0e961ce453888c3112e270295fc74b0e9e1d4495f8ae6933b26742bd8a64999f33643938cce99ef34043938cf69463149410a856b0e961d44518935710d54f9e11d8c4494631494104821514ca0e5c51852b18e961d4443545258ad6048c292818a94df0b4412745258246149453751cd8e961d3c3a88c31072a2b9a537c56b030a1d2c3a7875127ce47342b7929f02ca1bc61c381ec8a4b1bc42b581230a4a48a40e08a6f0bd644e46738d390a4a15ac091874d0e961e143a8922927ee1a7c0e08a6f0bd644e43938cfb27f2328a4fcc1af13f129be3a5874f0ea24a7c09292b114de15f49f753f9835e0b844fc53f78ea21d340268253044a093c3c29229242e0b72575c74d0e9e1d4461e823b15d5082e3c0820aa7eb083c2f253f39a724fc602d8c2ea7df2f9c0928a40a7cf1d2c3a78751266e05949f38c30a7db12a42164829905a20a29f5c0e9111129963a5875114c94fa63a5874f0ea22fc456d812514914f9e3a787cd0ea24ca41c9857d15cd4d5e39c85c3077d4ca63a787510f9a0e4c56751b98e76032495683da94cb2bec3a5874f1862049453242ab95e629c439a873905560362531c50714c5142e3a687370e9e1e140418017005601fc04280bd01961af421987990a1531463c28729237229c439a873921be0364625c4e10abd30be3a6874f241130b606a878509aa437a600c8ff01b207940dd4bf58b3e2ffa5d3c74d0e961d3c6228c4b0cf62fc2579c7350e72077c0ed8562936b1cd439c81630ac6077c0c1452b82461d2c3a78751028a14ac4da498b8e76262a538c7350e72019c035856493174ab445b46f18de214945d346f181ee1bc43a6874b131631443418bf893171d342be868117e91bc63a5874f15e630c207bc56b174e199407b866d0d021a0c33e81230e6e1cd43a587850ea2262c56d898d181e30440928a490af207ec10285c10de24ca4395865b089247b2378c6f126ad17063c291b90e521bbc47f4579838248a40c540f78ad62e9c091874d0e961d3c3a880f70afa15e423d8689161e318c637812514e208240e085eb245214042168c8681ef1d343a58c0b0ad62e9c091874d0e9e1d442bd86750d0e03dc2e0855d1802290c10481c12452060a2e0c56b0e9a1d3c3a88c01148608242f240f78cca15ac091874d0e6e1cd43a787510e7215942af806703d230046038a43181205942e086590cbe08240e086f1238203dc2f54ba78e9a1d2c3a78ba7188a1a2c5f44ba78e961d3c340868317e12bce3a6874f0d0230ba531c2130bd526763a7875114c62bcc0928c2c91871d3c3a8899d1186049447a4a318e9e1d445d38abb024a28c29f2c6c70bfa1ae29f1c2a9055a0942949c1df03b24a4a9f0c6f70d714f7e0f585caa62f438c98b53dd8cc64f641b58748a7b7153c87153d9860e3e029ebc40b09254f560898032a7a71bdc32c524d80364932054c05101514f462128530a6374c6c019537b8dda1a34364937b0e514f3e1e4892d251a0fbc1f6933189c64cc29e6c4e309b6207a93ec1e524f94f263b486f70cb5361e02e805f00c6361a9e1c5190ee605942b2482b87f21204415841c814b012405253bf859a0ca249dc93b0afa4d922c0cea70b0201642984a678bfa299a9dcc71d232118ae367862a9c571b9440f41a9835e06a47154f6b80f601e47b553b784460dc49dac30704c54ec638284e30f294eb618282b6a72b134c2285391a65e1e5264cd39119be06bc64c5391835a06a464d4e9b9d3638028e6d1cd07920fba986c0fd1d6f4314752c01d21a53a6e74d81ab1d4931a66348eb6a39b17ac07e91cd25cf006486951cd8bca07a48e6816a98d319d4340868718d13ade75b926f98221a0c6374eb78d1226aa4c2c6a3130907e606f81af1d6e49bc0fc51c1a3820362962c03b00e14b0e0158430a58311947fc529b84620aba943c4db2051494e3228264a48b08c487e5239806e01c2916c0c101aa1432911c11b02d5474600c91d0a42b00bc00c86c50d8610c2902c37107d5480e26184cd1cf147460178430a35b03ec1f9519b838e46b48a4518b809a094c12686d10c4544961c58387157d442e0769252a02308ac18082629fff03ec17d832e9fcf136420284529fab093c9088f4b8672015c1ab4f398206434a792c45d1fa91d4e3618752956f1b3416d4aa3956e2c6c1c98aa2956f0e341c48ab6969b08542e18b4d0bd13c760b28188937326e45e28bb09dff12f427b49d980b609524e9c25f0499274660a8033025a0d5a4dcc5ff088e197a4cfc76d133d268e19c92c3138d267e19c9121079246741be495589b6122a49cc7511fcd24be85a85308dd34b1437486b6925707fc1e383ea924f016c85942ab9b32134c2af42a185560a8409940ef81de480a48dc22f04cd242632590cc920b09344f290fc91e3088c131419383264c3403848ed899620ea46bc0fd00ca07ac90242b3898a0fec21e423385660abc11986b6917f045c94e48ad83aa491244fceb71a3e05423b2c0fd0bb62ed23a9c5f70d7116ce373872a8a830d9c2a0876486cf0d9c2d9863907260e243a9859d12a9218e37386b88ea747642ec90128b6715041b3863900ce019401080150b2606240c3814b040e) (q (ReplayFast.packedGroup 6 0x158e07d80650ea20bf40f5856311d6172406c456381f601942e081650ac5170607d81230f0a1d440c285892452434c0e0804f097222422b1c3c30b92158c997455f83f6048c3a88abb07de17040c2855f030117063a881230b8206ec50585a315e117061e48f9c8abf07ac17e875111ea23dc3a5874f01f603642e285928a57179c54b43678ba6072c0fb41fb8abe07ec51842058e9e2eca0fdc70d06ce14ac2e0874b0f0a1d4439681fb121e08141f6821103fe0c2c82b80d909c2262a102c57b0b820d9c38681fb10da1d2c3a88ac90e9e2bbc34a8aaf04091a562e083670e1a07ec3a8874b121e1e1439686d70a560774185869501b121b63a587510e9e2bbc1098aac840b34941ef8d2c83f70d9c3a7874b10da17043c2872d0a5607ec5308205042a230e2d48c42840b0d9c3a5874f0ea22c420fdc74f0e9626cc10281fb058921b609283670e96167c9b6820914d51c361b3874b0e9e29922afc3670e961d3c53285c10f0a1cc41b3857b0e96157c1a7870d1ab63554683817f02ea324c7b0886d070a4fa41038b9a8e1b1e14398855f069e1d3439a874b0e722e9c461817f02e6354469285651a061c340268c1118de30bc96748c38f0a1cc41a7829111852ae6239847908ce34d49f88d3e91872e9c3a6874b191a320c63e870d182231bc20c845f190e4fc4644486d88c211b4628455f8e961d444364367872a0d9c1cb87510e9e157c55c45278a4e4cda337c74d0e6a1cec3a587850ea221ac34d869f22521914396466988c233f22afc59f15790d9e2e083ed079217043c283ed06ce084446186690abe1b5c396874d0e9615ec34f8d5b1a4e05fc1458c928cd31d343c286650e6219ec33483890cdd19ee0ee87370e6a360c57a80d9089219ec4c54af58e6e1cd4183830b0cb519be337905b16d5262e39a8739233d230e39d8785010601fc95682dd0965157e1b385c107da15ec2af46958af61cd439c80d10d2a357482b8c4a8d2b17040ba817f0cd632541458d288cd7034439a873920ae3a8a2afc21103ba1cd439c83c30796157c0ba856311861d3439b87350e961e1439c806900d615a43c7872d1ac2198c34a45638f0a38f4259455f8e6a1ce46ae878f0ac6157c4c584e11d010d9e2e083ed03ba1e143a8866b14621cb410a821106ce0b141e183c9154321d42594a318e9a1d2c34f466b946217042bd87850e6219ac6ad4a318e961d3c339c2150b2519ae5a2874d0ea22bd433c8af88b8315ec3788c4f0ce62a841a785c102ea0d748dc8a31227a332c1b18cf88b832c2c295857b0de2313c3398aa1069e1cd439d874b02ea05fc7b0866b221a0dfc49e85c0a21b03fc39b87350e761ce4034913d221a45f44b089dd0cf7415c32c466b852231f22e0c52b0e9a1d2c3a78b3716de2d3c335867b024a2dc45ba85c1144d4436035917d227a112487f89609ec335546838cdd192604240aa80e921d61ec486e888918a34fcc6a14b0d88c2350a585c3950ce52a861a78d5b1a06485c1488c8e8ce715ec3788aa1189d19a63a687510ce62b543348ad68ce71d343a8867f0ce62c2a436cb1310da2c346aa8adb09e616245844b0d8e961d343a88f6090db1d2c3a68751161e21b46ad4aaf8b122ab62d28b08954303fc3a6874b0f0a1d44550852b161e2ab42c4817f15b62c243418d55192613cc142827908c22c4c6838d171a861ca411192ae955b1d343a587511ab62bcc6288b0c954303fc091874d0e761d2c3a88aa11ab62bcc1df8b0d07d231444b089c0954303fc09187350e761d2c3c287510e721624550886b12c244a40ee82fd04324434197872900d2051438b90df09c22772550c17f0b121cec1f4820712c20e3c94f874d0ea22aac5508aad0d02355464984f3050a2abc96e8d06989f1bc42bd874d0e6a1cec3a58751168a2bd457d83970d020e3c55d8d5b154e0fa40ba837c94cb30c453282090b4a313a898c74b0e9e164a5a2c74b18ae0e541038a648de31d2c3788b4507d244c462bc39518ad44c63a5875115f6342e1cb8aba968b1bc407f857b0e9a1cd439d8751168a05d40b981db1aa2323c0748d0b069e340c8e6928b049e04940b582b905a20dec65582fb112644c42308d409a171d3439a873b0ea223dc6858aa706f60bec8f684bb050a340c8be91310446094c3168d4100b6200469b4d0b8e961d441c78afa968b1cd439d874b0ea20df45a28afb071e2a9a5a2c73b0e6a0df43a5874f168a33461c38b56968b0e241c98b45163e04941038a1c946328c4685836519a12a865508125142d46e607f87350e961d4439c81dd07d246e417e92a1118703642e48ea30f211bc607f81230e9a1cd439d874b0e9e1e143a887390de221ac4b0912903ba0bf4034910d077e162434d82190c9605148ff89dd09b62c0c60943bf8e6a1d2c3a8873b10d644a40349357077e230a378c74d0e961bc49a9c71d0d3d4b76190824e999f333c66a8cd301d22002518c36306c23332378c3e90de1225e331869a8de31cd43c9457b8a4a28c444b86f10af54a7e3a5874f0ea24a7c9a98aeea53f0e543a7875114e30e3c552499d872a4b72378c1230ad60efc461899d0e961d3c3a886f1253d270639d80290106005c03f92ad1c5e12ca4cec73b07922582461caf30e961d44435821902ca03e40c343bf8e6a1cec3a587510e720514103820510d6) (ReplayFast.packedGroup 6 0x5c00e804f132e1f4469a8ca319761c7c4478129218a058c32d80f719a6404469b835d02fe27866bc8ce68fa30ae418d85c90646434c02586cd24524fdc16f8017003a265c00d87350e761d2c3a8832108de1f443948d51255e27160bb89c386fe21aa3e8d0d3003a005c02592290e6e1cd438f888f025243140e181630cb640441ae80911956330c5798cdb1af233b2048d0d3003a431429c80350032012c91493f70e6a1cec0bf858906fa0704928914f092a02441438cb6812332643e887b901220a1c64e47d18fa245b477e8ccb008a331a4cbd2290e6e1cd46aa8caf198a1c7c4478129218a058c32d853919ba40442bd835d1ab635e40bf8cf08b930c8c36684e50e521724235845508da350c64990d30096007466281230a724e2a2e4c997245217244d88d3908f2321a4d8c055185d172627285c908be11e464449978d9a1394394874d0e761d3c3a883230636265c2168685096a0b7c35989d507fe13748f984330036025c15b49a58d661cdc39a873b0ea201ac27083fd185e036440c801b2602025e93e8096932f34e423c8c8727ee0a1c67d46858e9a1d3c216805b0d09264627284b9194634c4992887f093234ca4c4c2f1202925f641889a7002210f24bcc9791f9a0a446cd4979850a0a1c6de412597d629140928ad692cb0eb40f183a6929308042f2491f823a0672486c46108aa377a342c43307fe12d200fc01f12ca24344e246798dda2c2a2c3c1470289007e33c801f0b0e26c42cf8964803f161c4b2801f0d0a265a2c3c90d0b0e253c4868ea91182247c45d490d8d16007a2c3c01f0b0e23bc34283931219161e0a085871291259600f868b12e9252600f8949072e25924a4c687003d23be1c988ee8cf319e400f867f0d0a278233cc01f131219e44be48c992e216944bc48c18d9e270a2c3d1210b0d11fe14b808500fe020c04080891cb238b423f818f129122f645e85ad0b5e16a44c88941134922f646085ab0b4a22f44a088c8938b16842ce896d128225e24e1c4252639265e2cf8970932b270c4cb859d1329270e2d085a71385232e00b802904a518564e285a31195161e4f7801f096621d44a185870d0e27822c3c681003d144603f808323d1007e5788511133618544e5858713b6007c065808500fe00ac00b808113f2263422584ed0a32161488a89ad0a62234c21885c113e611fc7be90971cfe11ec0d58deb02f23eda4fcc0bd24a1144630a85110b0e1d3c06580bd1e26143a288caf1010a01fc28884b513c61b2c4fc4b0b8e9a1b2439487250e5518562c3861515e3007c0158027002e00a49cd91c88b0f007c065802b0cca2bc42c3844a95e32bc44a0899b0b42272a0dcc6c703712bee3a087450cb12be6332846720e52bd61e483ec946f06b471b401f803e199451b922115e327dc344898c946f4b2c51b457392220e444b4401f946e19942b980cb0192031c00f80bd23822bd22b9caf1146e19942b980c9017a005c041802901020cac19386c9015627bc1d6824d0e8a18922b9c57301560f0c30d4573946e250c82c857295e32bc457c8afb0786199457d89ef109a469a57dc0c9018e02ac1ed4af9946e0324014866504c62bd63b4921a95e328dc332884d15ea2bc44b44af580fe020c30d84b30da20b72578c38b127d2b5606480c709660f6a55fc0bd1c612aee1a092ac955f36246bf4aad9b5a1a8c6df4a6f835607d2297c52f086529960e6810d0a86225441990eb02a528de332884d13c61a0c4c649ef810602044f74a31912a47ec0cb4a0b8ed217f49e949f999ae27da466c6cf11992776367862293831b34924498b884a362c4c049598ed24dfa47ac67f0eae23d249dca031d1a28da499cbab0b5228ba47bc9590b5222d247ad365126521b633f893a8e1b4d445304695a69616a42d18bbc8cdf081c335c13b1ee1170604180850825149607a80a2848317ec1208980889343a44f2805727c508162ba852483f7198c87186b6824711241ca81fb0e9619ac09183f3177647bc102412388920d3c0fd874b0e9e048c618866f253d048e2248125069e07ec2bd81230e961a5466891ef070e289c5b481c10e1a33946818d010ba6341491485c08e1b1d343a88a6e8d2b11241a781fb0cde1d2c2cf8c4c8cdf0d740918165030203ec9fb90d3245233946808ccb009e327467d849d113d19ae1c884488ac748a40c044498e961d442248afb03f61d443a591ef16121d3c3a587510abf1694577444983f611242af875107e6342a2afc1fb08920fcc3a687510abe0e5c560455f83f611243c287510abe199433f86790e622b622afc3f302461d343a587850ea221ac0b2818127ee48a43378d0703820b8465789f919e111261cb81fb0e9a1d2c3a8855f0bce158c34a844915822afc43586810e1a3562224c3ef02461d4422483c703c606ec9148c9925a111261f782fd01f6019439a87390892270406c87910cd613848ae444980ca1cec39c89dd21a6006c00b89c708920362386c74d0e6a1cec3a5873922522774325869a8d2b1d4455d838f125a2a9a2b1c1fb0abe179c091874b0e9e062c0c085930e9a1d442aa85630d161a0456a45638bce1d4434a8ad30ac6356234ac5c90ac71cd42b187908b93324c5868d548ac71d343a593528abf07ec091855f0ac6062c2e0c5510301158e39d874b0ea2158c1f7896110d5)))) (q (q (ReplayFast.packedGroup 6 0x2bba22cc7d10e961d4422c8aea8fa31d343a587d115d615c411d8c628fa31d343a5874f0ada15d49f346318e6a1cec3a587511385182e3a587511aa233bc44545c98e6a1cec1bf446782ba21aa10fc21f0c6218cc6a2421f9a3218bc68740478642011c646872701ee087a231c7d118e5087e3938c930ea21d349458c7d003200bc3a5874f0866321c3058b97072e302a0d1d0ff06f9011e00c802f0e9a1d3c21984670346139419083232562057463b805f06ba1d443a6928b18fa041c0108027005a1b3415c8c87008e118c6498729266232440ea91490faa1edc21d8c730596320403d821f0f3a0fdc1388c89255e31fa231cc870e3a325426192b102ba31dc1ae81070e9a1d2c34d862d08c632241fb843f105e20cc3db90eb0876456c0aa907518e631e429f8c910366357c2ee8c8e88c7057439a873b08c5119e190801925620574017874d0e6a1cec3a5874f0b9210cc34d8c8708aa3224231c64b06fd068e19080192562057463b835d0ea21d349458c7d020e00bc3a5874f18f6068c2e484330d361c740e39149190e18b464a87db08aa451c644864b18fe0bd410e825c834731ec076832125620d74191810706361c1c231810f022204ac63b8c79039a45243ee884b034632440958467021e03b401080270e6a1cec3a5875109ee12ec06c81eb06fa21aa233c02f00321d343a78495086a028c643849d18e5118e63d80ed09ca1d443a6928b18fa0c841918019005e0084013874f06361b34383846303321c7464a84c308ce210c27b8495086a321c24b849d191631cc26d8c010145119e64a8c75005e1cdc15c91830f6e2c5463982cb0d723204178821f05361a8c8708c8a88c731ec27285e71922174c3a58751111511662b88b088347130401780190e9a1d3c45184f7092a028c21a8c9b093a339a0ccc021004e1cec39c90df03d207940904125a35213da04bc6cd0e521d343a787510646275421685b5012e10cc018802f07fe21ec581814b185e1b34581802b0062125439480f706361c1c0cc871709761bbc132812508c603a427b88450f5e4b140388039196d04963a787511926322463a8c7f0c6604920ccc6cd096a0b2c58183f5005e00ac01884950e5203dc39d832306360c8438389650346066422c446388c6355222cc7350f2a0f6495841998386415c99881e91b0e066423384591aaa348c7b58d2f01d212fc17791de88cf34fc69e8cd5197a338c6958d1d19fa03a425e803905de087c8aa445988b2118e1448d0088b303a425f84f7108a45dc3d788810c5a18cc13292c519e506666468c89191632046428c7b097e01f41778bb6812f1d3c3a6842d13aa1cec3a8832306361b3400d801700b6027416f84b509ba1acc06c8097275903de19185c9033203dc22c8d551a6a34fc23385b519191166190819901ee4ac439b87350e761b3438f865908b234e4698846308ce34dc643922902ee11941bf445981ee0c84958874d0e9e0c8c18d89d5085a44e427e850108b119ee3a6874f05be291496b4465a31e45f416f44598a16119422c89de88cb324c6a184651ab5142e39d874b0e9e1ce42c98a970a1641744b044598e6a1cec3a5874f0e72007c23d846701b235040b08a9720ba0df207bc74b0ea20c8407b867b10d503de22c801f01ee06642e4874d0e9e0c8c18d86cd0e52323469a8ab9085a26c416f89a5096919ee22c80f7033219ec16889b119f60a24643467b8636116400f888f0e3e03dc0cc87370e6a0c8c36682b913c2321c61790cf24e6059402d80590cb60b7c33d89b493c30a4422cc0f7033217243a687370e9e0c6c19086cd057234e46aa8c93256210b461789b10e3e017424a849f0036005c01a805b195e35846a686b7111e0b7c06e84c9056e070c86883cf05ee34ba0ccc19908e617246aa845b1a860c8495884711ab60c6c56b89e105a2116256bc4d30aaa0584225802b111d27860cc847306421d44958835d0b92355422d8d430e9a0c6c3668ad705be291446590c513c2223a56bc2c908b30a1468341998b921cdc39a873b06421b340cc8d5519264ac438f93f7245203dc32c82df1a86463c22b8d5b02ee0dfa0ccc74b0ea20c84435846f08b2172439b87350e761b340cc8d3f1912350438f93f7245205dc32c837f231e0b7a0ccc35d08de007c2e487370e961d3c3a8831b0d9a03dc6468c8f0e3e223c2698ad702c22784871859308961adc2ed8201006200bc00e8a45056e06649b7814b18e92b5e64a874d0e6e1d2c16582d119021ae463e860b0946322c351868b18d9128e2519324948b00c400e8e2e93f30d7443549e1838614e407b89f902ae2784657847318e527e663b847319b92786021841101ee17243a6874b0e9e1d4419182b90faa1edc3e889e1082a105c622839515d92786047887f01be323463d820124a11f463ed885f0faa1edc06a86cd05721c1c24a84b9096e023c43f871f1df6101405780b1192a18b436f86a1092519ee808835d0456463c0e180830cf61f4429c858924a212544fc8c2f00b231d464b89e1196527e66518c8719a6278643f8d1f02ad1f4626987370e961d3c3a8927321c6164c2258cbb0d6e176c017801d056e06640a5467b86ba1d2c3a7867b24e6164c6518cd30402278233dc7350e764dbc33d837c81ef172439b873506460c6c36682b927ee48a4869804b05be) (ReplayFast.packedGroup 6 0x1d3c02a87fd19fe19a421a8df1004a069c0d981b72662338465b8d05021600e42cc81d1032519a63a78751092a027c27b814b108a32dc3d7803900e1165e25182d119fa118425f829b059633d43838d090b2e1ff467f86a307f6228c24a866909ed228e3a6874f08591ff602a874d0e9e39ba2cbc2d1059633d468484a319fa118425f829b00fe056c18d870719f60fdc3fd8cff0b2e01a467986371001165e2cb84db21e11fee24b89c30d4619a642188390901165e39a879089470a6c16882cb19ea056c39b831b061a1b346808cf70e3e057c07b86b91a120bc42518cfd099a165a251c2d1059633d403f873b09450a6e16882cb19ea01fc0ad87370e760c6c18686cd015e02c40748d0119ee1c7c07b86b91a120a6c2cb84a380d6134c44784a31b3243fc0ec896519fe341467c8b8719c1165e67d871f1a12341c3838cfd07ee3f84317883510be1b8a14dc74d0e9e4fb20adc31b0642056c07280dd19ca469464d415b8e9a1d2c366859702b60a6c07b871d0d361fec1688cfb1a0226c433447fb80ba1d343a782b90d0a33ec6808d09085a11dc2308495096a340c67e93db0c9648246828cf305ea327401a927703963392342c73705720b2434286b91a6a12e468d8d3b08c20bc469889910c964c943da8d0d1a661ff41108dee8537056c2cb874d0e9e0c6c19082b90536340469a91a50592016c6548a450bdb17b48d8429b82b6165c023874f0ea20ae43fd88b90536339c6518893034e06bc7ad8cba85370b24522874d0e9e1b3415c805b086a125425a829b2362326a14dc74d0ea2016c129822304361d3c1648a45086a125402382b90e0e27547ad91b11942327c64b82ed007201c43d587b30ffa212c14d88a30d42438465649d58572069c4498279193d22e63a7875119ca33ec64e8893034e06bc65b805902951fee0ad874d0e9e0b4467d80551cde056c1688cfb00aa011c3a6874f0ea21c1c67f87fb00e200e465b814b013e10b23fdc4bd0e9a1d3c3d9884b09ee1254216415b8b2e0c6c19082b90e0e104401e87fb02b60b44680846d00e21ebc3d988451172270c67f48b985a201c43d587df1a020b2c67a80470e9e1d4418d86cd0e0e20dc42588a31a0a136c4ea84951172027427b814b253a130c65b8ce11a1248943c7839b19f1275639b848f13aa1ae438e8d0693ab122c2b3848f00620fd467e8a6704ca12fc21f863319e5056e15c83210636165c3fd803d08221b3438384b902b632a464e846d0592291403887b31096228c65689a509c6270c2458ca69387125c77f49a58e6e32c435c84c325e613dc24b8ca682b7011c3a6874b05721c1c0ad80f708da116c34d871d1a02355c69f862d0592348453382f1107b4c9441e8d4682b700f44d2815b1a01269601e874f0ea201c444987ad034e06bc3db8f5b087633023fdc03d19ca33ac8d2846d1936056e0ad843a8b2f1c9c38f87370e6a1b342cb865b0cb201a426984a9018e4de22cbc72701ee1c7c3a6874b0636165c8be82651a0e3424018812919fa18bc4d2459782be1c9c07b871f06360c842cb91a505922914094821f1a724ac46b08d171a46350c1ae83f7099a226c31b87fa843f1d343a5821f134b303c3408c06907b0fe424d883c8b2f341c13e8cf282bf1d343a7815f085912a63a6875106461b3438b91f300fe232c16f415f8e4e03dc36682b9092a12a433d82c9236232720add3870f71011e0af831b005a1cd439d815b021e0c843a8874b10d60dfc132862d06ba0444023874d25161b3438389a508ce0a143a6874f199633846808cfd22b612fc23088010fba33ec42591bf0b2d26960af831b005a1cd439d815b021e0c843a8874b10d60dfc132835d008e1d349458107005e006401387370e9e1c9c38f8659111e070c21982851996341c8c38cfa82bf1cd439d815b021e0c843a8874b10d60df409580470e9a4a2c01780190042009c19186cd01d2039406e815f050a33920afc74d0e9e43fc0ee817b043213fc2f18ca90866136c25780a282b7011c036873b0e72057c0ad812103b20602233d2af0333192c394415f8ea21d2c19084670ea21d349458047134a0c6c01080270e2e057c4e1802f00321c1c0cc8d0109761d3439a874b0e9e1ce42198cfb08da22243d9884b09ee13e424b85cd19fe164c26d84d90ad1066639c81070ea21d349458047134a0c6c01080270e2e057c4e184bb005e006401687350e961d3c19186cd0e0e00ec4ea843313be03dc0cc872900e213843d98569109647ac2c949df89761d343a5830d0e3a1a6c4ef89e10f564b14137888908c234343258d3093c31d2c3a6869b09761cd43e9882704de278454b84df114d2a5e31687370e6a1c1c7a7835d229202dc37149e18c5a34ec68c88010c9635124efc62d199e192c1378ccc93ab011c3a8874d2516269418d8021004e1c5c0af89c3005e006466c89d50f5612ec02e874d0e961d3c2198d350512355438e869b1aae18b44008d3f09b2137c3258d471aa6344c0ea82f5098d2756023802f00321d343a5874f258a09bc07b8d1308661a6c3258d3508b634fa4e1c0e9050a34020afc021004e1cd43a5874f0e72223c90384ff02be164a4d2c04700da0c844d249b58e961d3c27f856e934b1d443a58467030d1f462eb888a808f006419190d3008d11663a5874f0ea21f4422c856d0aea)) (q (ReplayFast.packedGroup 6 0x14402c846324a110d679c841b99260a1c63e40f78e4e03dc38f812500d200dc39b87350e761ce4191831b0d9a1964232826504d201fc00d837d20ba15a48698c93192a31dc6448c910c5e150c5fb429b824a07bc191829b086a106c0e884910e3e1c9c03480470e6e0c6c19092b11ab6058400f84a9111e49747ec443583de17ac0928069064210d424892b106e21162248c74b0e9e07b40b2856e88b307bc2f5829b06421c1c9588d2d1aa2182c0b081c901da12a425d84df09c6136c6a085b71aba35240318d3705ee01f424b845523bd10d614d832303de106e3f98184853707bc14d8188843f138410f43b38e9a1d441118252843f4abc32a803108a504960f78125064200dc63f821f1a2a1cd439d874b0ea221ac1bf816f03a232e4102c2051115087e39a873b0e961d444e2412583de1d3439b87350e761d2c1918321024a019c10f92b102c2059425480cb05360dec89884ff0bce30b426f9057112d0a6e0338321006e4ac40b084a902ca07bc3a58751191e07444da87d11919087e092806703de1d2c3a8832102de05dc0e8821f198621ac445816102ca175c25489b51981087e0f781250d9a0c84191817703a2019c0a6874b0ea221ac445816102ca12a4102821f0246315c39380f7159d087e06587350e9e1d4410f8c3f0eae145445385b1185a151c33288572575087e065874d0e6e1cd43a5874f058a229c6ae84d509b6137c2db84af1a824bdc69b8637083631aa102c74b0e9e1d442bd82050ada2c420e8c0670bd6179427f81e9095106ce0e381938a7e055a0c8c4bf0bae117427c415f803a11320adc10922d104961908630816317144534097836e052a01cc74b08b2315c95f4037850a1d343a586cd0072025c01b84e5016203dc236871d0d0a1a6a058c03701d200e404b82c9148a1d343a888cb02b60c6c3668707016204940af8ca311121ecc42584f70976130425f8cad203e43c20afc6cd0072025c1648a45006e02c409280e90e9a1d3c3a8870700b6094c1118c9f02be32c4261920909ee3294422863722ee1ebc8ed888082bf00e404b874d0ea2016c1298223193e1c7413e8cae824b1d343a78495024a049e02d8434824b1254074805d0e0e328c24b8889194e1eac3d9884b024a1c7426e8caf091a299c8be827d193d04964168ca100f61cdc35c8cb1134a4c9426182f1195a329427c886507ee16e421e40b1806e139401c8097059229143a880470e6e1d3c36682b9016212e40928499093a34cc44981a71eb6124465d86b90e3a064c69c412581d246c2058c0e90e9a1d3c02d85ec806f00e404b82c90d9a19ec01b409d81ba46c201bc74d0ea2025c465803902b60c6c0928037013a32a438f8cb1099e1334656901f1b310276092803701620c840ad809700720b2452282b9013a46c44498495034e1244093871f1bda057c6a784cf1a95057e264849b1a75049e69a849b1a8d049604b82c900721d343a586cd0e0e03dc34d87270e3a18b453386851952348425c8d5708b60bc441e8d3e806f00e404b815b006e32a438f87370e4e32bc3a6875111961cd418d8125111e19648be821e824b1cd40ee8792806f0ae406e91b10072025c1648a450e9a1d44465805d0e6e0c6c3668495006e32a46508ca30e4e1c7c03d803d195e1ae4658932d05e2329c1fc80710f5620b44328fe10386223c6524037892a00e404b82c9148a011c15c8707013a1244092849b1a6a346c38f8d3b006e01c43d58827131104963a787511a8e1c9c6a68893034e3d6c0c98cbe813b0b2439b86cd14ce1ae48be871d0e3e344c13e8d54812f00e40ad805d06460c6c19086cd05720b7c64e808300ee037401b809d00e246c444987ab034e025c680871f02be37b46848cfb1a0a126c2678cff09a23a0466581d510ca0bdc17a8cf919e60774034900a812f00e464e809d01ba0ae48d8849d19f6139404e8039193a03743a6874f05721c1c04b842d0e3a1254684887f0986049204ec039193a037403b86cd05be01743a6874b0e9e0c8c18682b901ee1a6c393871d19ee34242368461098633ec67e901f085a192c24a84b519e621fc26c82f50f6a47cc0e1886480730b442518127007211b44d88cfa8073049c251829b05a20b2c67a807b02b61d343a7832306361b34383809d034e02640d981b7013e338465b80390e3a48242cb8cfa807300e4085806b09ca01fc02e872909c24cc40388e4f1d0243fc68287ab0386332c67c84c10fa61f7c43281910766452204ec12700d6128c14d82d1059633d403d807f02b60174023874f0ea20c6c3668707029632dc01c81d10036027402a8cfb0b2e138499892af1c9e341467980710386130417691428b2f33d439b86b91a124c942618cff07f21fea0e8c12700d6128c272829b05a20b2c67a807b02b601743a6874f06460c6c3668707014612540e88d070e3a482468484af09860bc426c91df0386393a0e8c12700d6128c272829b05a201fc0ad80470d9a1c1c33286690e5213049988d04824f128c16880470e9e1d4467e84610b2e1c746838127032632dc0a5c0510295064e3a6874f0ea24fa43408a42824f0b4467e87070646011c0ad829b0946165c0c98cfb07ee00f423084bf059633d403f805d034e06cc0db8ce1196e042c03881270f5a33e46ba81dd19e61bcc8f6419388c212fc168807f0e9a) (q (ReplayFast.packedGroup 6 0x1f4317843f105e45dc41c884522f612044e182e30e0e1b6c1978e170f1e0fba317c0fb0c5a45cc8698dff003609b49218e008adb16dc81c80ed097a174c27a884522ee15b22add177056618bc2ad8e128c5f12f41fd9177087e0acc29c862f0392071c0e28e071bf237ec7ce83711c0218dc318c78f1c2d18be2f684bd22ee0acc29c80ed00c601f443287eb04fe37fc8b9857b01820314305c5cd0b9516e603e845f1c2a115470485b71c0a17b42488dfd01da12fc03181cb10ca16e22f6c2e305ca0b9c1758e031c02385c11592528b7312446fe85d30396115470485b71c0a03b42cbc7eb0af70f940fb456d8566156e2a1853b1bf2154e0bb8e108a9737fc141c2831c09151e82b93628837132c20d8e12833320ec0cc446388c614ae1398e0088c700e470b83090c8a457c155c27f1bfd00e615581731bf214ac70282731c0205fc70884cd01f216d47048457107620cc8bb90eb108a00e41ae83631c0e0c1c231403980ca05540ab90010386074c0ea80811c0e384c18388d701b2383c26d803901dd14ae15584cd0b6e38240bf8e1108ae20ec419883522ee43ac8a388450a56380417a863706ca097400781548a5716dc70480f90a560d7422c452b81f23d7c0ab8dfb038602b40e981d5010247b47038e1307d2136c26a8fff1c1a383c38389c28a1747b4233c14b1c010aae155853f08cd12a602682871bfd128e1ae81548937088c8b5449188c211746b1846782fe3842231d1d521a511669af90d2879f463c808806905f20dc41e784591bf10f3e3ed885f2022463c316822b060203041e781eb065e4a9c709870725fe1a8470b84cf0db91166356877106ba10d4197845903c6456c6fd4459a3e64f34453443586ba0f1c1f483bd1bfa49b40e390012291106e26284bf1c1a383c04288d6877f127c704431b8d961caa155c1731bf10a6e42f8848840b19543218e0104ee38520e8c1ef038e07146fc81b59bf6070445f41a3992e1e1a0ccd1391c11052e90b812584da37fa091c63707ee133422140f78c8218ea04bc0930381024606c82c5114e1354396408f8b46307a024c5530a961d22023c5570ab608ba022c0e503e5010601c8ed90936383a01cc49d092e383201bc321006e0114958804118f61cd439d8049191e00e41bf8bb100ce076c25489b5008e1c743a687370e6a1d2c3a7869b0ade44d43314047806e011401c8c7f04f6324a01cc045006e0124647804118f60c8495887350e760c8c18d806900721c9c649801f055626d474081a2807301a40248041006e011463d83212562011c191831b0d9a00e412f8467011d00e664792b10e6e1cec3a7875108ca463c8be807f012e320463e818718ea0efc01c834f03b63a041b885e3041232141d384e309b6067c64a86b9191631e4351839b1565023e02280370092323c6468c8908ba010463d874b06421b34048872919261bbc3bb808f09522bcc5fc4091991e3234644845d0e6a1d2c39c808f0de231d40b6856526522fe2047c74b0e9e1d4429c853f0ade31dc104816d18ea4fa42b88c3e8093011401b8321008231ec958874d0e6a1cec3a586cd02f605d463a837f06fa01a40ee84a90122048c29c808f00923222047c08f043e1a6c39440498a7231dc3a5874f0091024639a873b02ea0dfc03485e109a6142a024c5430b26177464840458e961d44190886b009201043a5875106420114048817303a232d41028cec8123011404883210092019402387370e6a1cec19186cd030a0dfc1be843503ba12a491490d31fb20b7c00d84590cb21c9c07b8219037e0e9489b40f78b8a178a022c35d0092010402387350e761b340bf817719920dfc1be84352452339465a82df0382453c66f8c9922b6491c022409186ba1cd439d83230d9a48a4869801b01ee05fc0bb837f255e1194048819881ef0d7402080f702e607442488cec81ef0c8c19090d3003a006c91480490e6a1cec366818506fe0efc9578465218a0662024c3230fe501063a58751064227e40f7841b0092060419080370092106c63b80f7191a4ac40928069008e1cd439d832306361b341be8041011e1194132814b006212ec226408f84be119a020c7350e76106c190803700924ac41be8c7701ee32340928069008e0c8c3668c89097e052c232825f0082015c43d4041824a0c8401b804925621b342328c7301ee3234076841b18ee0a6c03481ef06360ae463e82df0082118c0f584a909b64f3464592a709320e940478c79035648d20a5c1c701da1d3c3a8807f0596052c0da8c81034e31e403d810d22b645a48b682f10fde32540fa90570ba63242024c3210e961d444358125086a0a6c20d80f700d207bc39a873b06460c6c366837d21a6006c024826508ce0b7c23181eb09524f341e892a688c71d2c3a787390a55116637792ff079e12a221ac04d0765106e14d8125006e0c6c19082b902ee4ac40b8837118ea32141f081c9083631f48d283b318e600d48e5441b8e6a0a1c649871d0f2503de14d8125006e1cdc39a831b06421c9c38f80f7086a19648be8177083510d656b92b081ef0a6c09281ef01ee024603484d309520c8c048917308b20eca048c06909a612a40e180c70e4e139401b832306361b3415c8435003600741318459009205f416f8091132d116600e90c50a7200d40e18037064631dc0c0858902ae) (ReplayFast.packedGroup 6 0x27160e182f7099a1e742a18e1303ca37ec80087a780f245a23cec9a71f0a01ec0068e03088618b48c746319872112a0f7c1ef050705340c0414f8456380c03d82231bfe37e431883070a86384c0f5821b0c5a325c141879d0f4e38340a78e0f0206228e1408e048f4f0314115822d0c0200c44ac901d27ad1e766ff8df90a86384c10d80290046006c06c84d509b6383c706814f0a8f434c6b1414f87f6018c01d91e10f4e20bc0a7879c8507088c6ff80290046228c32a82830a8e382a451c5390062270c4518e0a8c6308ac70182231bfe14e4018802900460bc470b863120ae384c2a18e0b0caa270e27084528c630bc470b82e51c0a0a0c31849b583ce05aa4d8c2e505e2381470b810309ae47b2254c0fb21a612a470a43b986e200e41dc920f1c1d0ee62db8e09007237f41b88e0707c2229c1ae89b10c960ee422a8e0a93630bec9068264877318b432586451c16385c25f83f705ee10fc1dc883291af45f43ddc2851bfd0d9e07483668e2f0f948fc45d580d20dbc3a48403023642d42914465a31e380a21ac30701fa00e46fe81c7157e44e486988d71c12006c70983f704ca150c316843488370d8c70380391bfa071c143826d04fe2afc70a8e011c0a16dc18380fb08b2434c704841b06ba006c1fb82650c5a0c9c70788d71c26150c21ad15302ad0c9e92c8373192e0dac3a485b71c120fdc1ae8307083603ec01c8dfd157e071c032855b08aa383421f883321d6055c8a484350a8640047ff83271c26079426d871686c7119470780391bfa071c25f80ed04da38041b183e10f7626c48b687ef0ba926c601c8dfd038e018c0ab91490a8600248008e13017602040f282e905ee381470b80fb24251eee01c8dfd01da071c3f885d58baa07da232c1930ff90ee640e83b8832700e41d88463241e064a231c2871c29064e13f8e0482ff0d8c6fc40398072385407c828702e745cc6ff4125824a380201cc0f9136a382c01c89b11c2e381c2318e0505fe1c745be817f065e38441ee84651c020bcc1b081731bf2074c0c987bb0fb5119638e86451422119488f86d10d2d26d607c81251c023a943f949b18072385c07c89b108c638124d8c30b07d246ea092c0f902490efe1df850c934b074c02f8369001645ec8c487f7001e0972005c009001648aa4cbc2e305f60bf47008e0704420da44c8c25d0ff23d7a45fc70b25a522e670b80d7099a13247058e0d088e43d42fe901c914f071c0e48df906e2381a141c6451c2a031406080c3017a229c6b187df0505229e32282891c29228e2a188978f1e384a449c1031c1e12f425f84c1098638347058e131c2e10142ae938a8c6303ec6b181031c1e030c13c8e010c62224c132463181f6358c13c8e01018618c4705889704c918c607f8dfd01f6358c0e3807b00ba040c70780db08c21f842a192c51c261eac3d788650d5a0bc43188e06912f00c4062844c9127325c25e84bf098238347058e13008e3f9a42bc307192e00b408e88570e9230e43b7826a90af00bc01683070c9a09ac40c878f25b1212607e8125a2e6049241ec04d024920e6422884122da3f8a413d17321a637fc00e880b8fe61ff61368e008fe7192c7ec844c8fbf019407d80d8876b01e405980011bf60ed452c87d18732126e0d3819c806b036c05f92c500e209e46ff80351c02088c859406d80da03fc0c0820502ca040c70780db018a1ddc9328e0b23c2118414888371c2a1ecc962807104f237fc01a8e010c3e126a3bbc1031c1e03fc6fe80db018a03047049039111211b43d9884b09ea17342e985cb1c251ce60e482e910c91a161b88e0706120dbc1bb820502ba0584033835d192e021426e80d901b61a1470881751bfa1ce470186b30e291ce61f081c900f60bbc05d87a3103a069c91783b51bf60e640ce46ad80f60bbc8bd468580da15ac0c580ff04c30a2c702420582c2019c25d867b1ac61ce435682051c16131426686851c1a385c700808506120362102c1650976114403381650cf61ce40c582051c1e358c3bb8e170992133c7068e13010a09e46cc82611c01081625f84bd0982130c7058e0d1c26385c0428fe72662081470247398cf6358c0b287391c1e12fc25e84c31c16383470b8fe70eef195439547398cf6358c25d816502c21cdc70584cb243e384a39bcc97272a112c3b8819506de1cae13c8e008cf705dc33d46f385ce0bb470291f71c051b7626584cd0c62384a33dc1730dba19ec70746f1832a431236ec1650db91ab60b286ad031603f470786dd897e12f470586dba1c63832356d01b01fe12fc25e84c31c0a382c7068e17040a3f9a33dc67b01fa062a33dc67b03151a1625d84c5099a383470b808501b20bfc13a8e048cf705940b0806709763adc70584c5099a383470b808501b219a618482ff1c0219061398e048c5f4a746fd456d88063fba2adc063097a01f4076855b08aa11747048e11009e16dc70285ed0ada21943f5880b0af613cc1f2831704e609fc15c8e011bfe187c908456d838e05dc6fc455b81da07bc03184bd00fa15b470285ed0ab645ec0e381c51bf237ec0e092ec8adb03b41fd84bd00ca03ec2db90390ada384c31781c9038e07147038df91bf605dc0408e1120ae3c9470b884522ee0acc21f85390c6e3e7431dc3711c0118be2b68e130b6e40e470480fb01da07bc1fd8063097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bca3fec9b105da38023d3c78b0d621d223cfc7910e7a1ada2e7c5cf08ee463460147658d46380a39cc34326464e0231dc2f50a8618dc4c8406180be018431d8df888cb130c26684c91c1e382c7068085111d087e1778e02800f074c02f80e9000e01243d587af105a1f4c0ab91490a72002400887091c2e087c70584bf11021ab43168464809303a464b88891c12100c038846108f211dc7058e151c2249643258049089d001e0e9805f01d200040038003007645246ff87dd22da45f441b862d1102382c32a8e170e13130c17b917a8aaf040c86985570bb720f470045578206434c00e90431bfe11643f983b91c16152e20d8df889d70bfc8ca448d8d5a380a231c0e500e10d9e1ee80e907d237f40e5879f06cd0f3e1788dee84e318b41388d63079e235c70043cf83b209c603780391bfa2afc2ad8e0d09b647b43ef8e0105fe09c213bc0391bfa156c70684db010a01bc0f48e0501f647b438e8e0104e318dc70b41e98c5a0aac8b980c322be14aa0a5c0fd09aa01bc0a58e05157e47b40e1c8491c01059e4d3843c8297410c1554125807204941fe840502ce385407580fd0296070c0c240eb803a01cc70285ed007237f407584051c1a01f41fe8e09080e00bc0378c971c1e12c402084bd03d238442eb846909ea25ac42088650e72071c0e28e071bf237ec92f855d02d64c9c88041e99f26192c2954167824a007486a81668387157475b414b8bb61d9454390ca824b137c01c8dfd1b02112c29c854f0aba38446fc81251c0219543258e171c2a007c0b9814b0386383a0a5c4c3029505ce03782e305d605ca0e1ce15003e01bc07e917323da152a0a5c1c700be03a42eb870908ea20e427c412589be112c2ae8df90aae14e46c0862d00de325c4248e0f029603a40928e150c86191c70b82f510a626946fd8e07074636320b9c7df1c09052e4248e0f0986385c9388e15024b09c413b8dff242e3812066d1471dc501be0e1806f1c02118c70780e9024a0f3c6b180391bfa033470981e903d607946fc8e071bf64004179836900f245a4275848c819b118c70783cf1ac600e46fe85d3098203a40378e0100c2070c0668df903ce07847038dfb05e601e405d87f10f8503362318e0f09820f3c6b180391bfa03a40b98e0b00de380406a814b03c6381c1798369019a18b42288efb0a72383403e8f84829701bc70083cf1ac61e9c173814a8f4f37ec03c900108c6383c26080e900de38040e1836522d104962318e0f024a12f470684c11c2605cc70587a727b638423d3c06f1c02118c70781250982384c0f58e0703d237e41b481df1bfa079480080e90bae12361f0919a824b118c70780e9024a37f41e78d63091a381c0f38df903d6384c2e981e3200201bc700836523360f940a5c14b1c0912362318e0f01d212341e78d630f4e04946fe806f1c0201840e182f301761fc40668df903d2384c2e987c387c207da066c06f1c02118c70780e905e605cc70589a50a7203323d3c4631c1e03a40b98e0b00de380406a807d00f202cc7068dfb080a07840f18df91c0e269429c844a853315546fc412580de380409281d881d303a40768298893f00e46fe448d8c5a0f3c6b180391bfa05cc70584631c1e01bc70080d5089a114477d83fd0a723834258807d2072058c6fc88db1c0e078c0f58dfb1c2616645ed417380de38040b981d984f2358a0b9c1731bf205dc2318e0f02e637e40ed8dfd03d2384c2e98e110bd2117429d816317e505ce2318e0f097e01bc70081c303b237f407681730a86384c0f581e51c0e37ec80082f306d21e9a0b9c4631c1e07646fe80ed097e05cc70381e31bf6214c0378e0105ce38142318e0f03b237f425f80ed0fc2358c037846682e7118c70781d91bfa12fc07687e11ac603040b941d988c6383c25f806f1c0204940ec81df03ba358c6fd8e131c0e03a42a188a088c70f3c6b190431bfe01bc3fe443584ea38021e7c06f0e5508c611882b6878f1acc24940e781d6039c14ccdfd0072358a143c64b04c9064e01d8dfe82e70d8c0b940cd81aa030491890d280df070c06080d3019a37e40f481db1c2637f4037819304d223c46ff81771c22118c14385d11c2e385426785b50c9638244768e0a832703340b08df8819b064c066806e851b1f7441b84408327034c131801b0182434c03740cd819a18b410d86450c96385c70584cd018216d4704835d007237f41468e0f208637fc21a81931c0d0a3626683f701da11544e2843f1c0e20cc0f181eb21d640044568e12843738542548167851a3812066c0c101a63f42037c0d31ac601bc8af87ba80df278470a8d6300ba070c06080d30c5a191432586491c2e382c266806f1bf2079c0f081db1c0e37ec6fe82f700f2039440087c30f9238248c1885f0dc61c1c06682632022086c701829905720c441958e04819b03340638c9704be0a141b781670ada37fa037c9e11c2a191470b864b1c16133431f86491ac60f1c0378e1303be07ba1e3cd6301a6098c11187ba80df382c2a18e170c5a070c06a80c1192e0d740ab87dd21d620dc86e889513aa110c7078e0d00de116c1fa800d002245a470482f705d60bc424f8e071c0a380c24683c7079e4f724f0c2911ac5277e876815683df07bc6fe446381a6058447882691bfe191423148ed8a7623b442ec5bf10ba20ca4eac5430881) (ReplayFast.packedGroup 6 0x38341ae8d9481e302cc0c680f1005a04840738e0523420d141be41219c0e048470a86451c2e045c14fc0051c161334147c0b31bf201e40e68107002645a2090ce07031a001470580b31bf20084013806f0cca0484184828f097612fc06c8e0f203603f40f7428f816600140c6866502420c2410f8df902d3073403c805f0026041c05d90eb022e4522090c0f115f619643a18120823702cc1b28df8800b00140598df9015e05a46b1811b000a0d74016864b234238541478e0482d300141ae80b31bf2006401690d30186098c0574155816637e4010802700de055208dc02f023611320aad05d0206381c8f683691c01046e002835d016637e401680d704d602be1b28e00800b001426f8e13016637e425d81d509a6383c074810700261364706807d22d1001600c80051c1e02bc8648d62815f02bc702802f089a09d4700864b051e3852057c0051c1e00bc226844b0042009c03781690206223c27591f311710016017844d0c5a112c00980e9015e384c2a78e11024a358c14f815508ee38143ed90eb0236451c3d88e0100e2001412e429f805e112c0aa90eb0f62073c21a40af81d200bc226862d0896148429c80b31bf2004c0838c9703aa13048c48079001637ec700811d015d073e0738889051e38244848e14823700b4037816905f6046a0aac0b31bf2041c29c815482d302cc6fc8107005e05a417d82fd05f238047038e030896113429c862d1dc205fe3fc8ee282d302cc6fc8013020e00bc010802700de325c06c888f0fbe036c07f8e0f1ac637f40e3914922d243ac03c80010f6237ec038811d023e11e43238e148237119470b865504c9045e0bf80b38166045c3348e16822f02cc08d8e0505fa0be417d8e071c06380408b87f502d218b41b08ee282d3045c3fa80b30236381417d8e0105fa381c17c8e0302d2382c1b0889a82d302cc06b881a822f045c6fd80b30236381417e8e0705f2380c1cd82fb1c02088406b8013005e460c14f86a10d460bba08dc0b301ae046c08c802f005a325c1bb8e01039e382c057845302d2099a0e7c1171bf602cc1bb8e01060e381c1808e030736073c073807900260e0c6b1805d099a02ec40e83df076d0e0e05980c325cd0dde05980c3003209d42a341cf8166035c08b8dfb0042009c0e281cf1bfa381c01c90ff060e358c21a8e0485df124c70641d98fbe0762171cdfd00720762166ce05055309d46b142558d5e1e243a4421f8042009c03780db01d2036426b8e0e816702cc0cbce01032709b413982791bfe381490b8d628167057410f40af8c9e195c3a44013815e385c05986f700260b8c0b9c02d04c902be059801305c600b436b82f705e20bac7038e031c0a02bc1318265103e1b0436393bf077a0aba057c01305c600b413180b305e2380c35a82eb1c0a0bdc70386d702e6382c00980b9016e02bc1718107005a0d741b883731bf2099431686590326358c2ab83271c1d064e40091491c1243ac86392790f62383c6ff8461258905ce0598013192e05cc7068193032e385a0c9c02f005a405c32a86af068a064a0cbc2e3002600b413181731c1a136405982f11c061ad40178c97068a18c20b9c0b300260b8c016847d059a0d140cb8e0706e205cc12a8e1705e2380c87e86c7103e099212ac02f0caa270c29088570241065e1a280b3002600bc64b82f705de385c70186550d62064e61c89c282e70e64166835d002602dc08383711bf2064c6b191490faa45640b984e109be385c70982f1032e380c1d28dfa82e7004c017802702e6385c32a844c83270b340098371068a00bc013806f0326383c3fe84d31c060e9409085210895064e05b82cd00260dc46fc835d020e452487587b113ca0dcc1a2847d005e064c70b86551031064e0598013003200b436b82f105d6241c7018e050552012412a8192859b004c171821f805a098a059c0130166385c1788e0305d6381487d82cd034502ce00982e3020e00b405984d709c2138c26e8e0f1c16384c706838304d60d741d7821f1bf2150c45690ed0565087e016801305c60e0c1358c97022e046c1bb83711c0e4ddc10f43af88c216e46b143838e0202ce00982e3004e00b403780b3056e380c1728e050fbe358c13282f38c8a0a461488e148167009c1718021002600bc00c802d192e0e0c0598265043b193432940b3805e009c010801907060e6400982e3020e00b408d811f1bf2124c6fd8e0d016618b432a8e0b075228c444b40b384d60f448e983ae80270b8c01780190042009c0378e0105e60b9c1768e071c0a380c00987df1ac602cc1c183a5043a311c1378dfe843b38041798e0705ea385c44b8e0105da380c17a8e170d66383435082f31c0e02cc1d28dfb07320b9c70280270026008487f8dfd0de6383c05c80b7020e00bc2e98599032e1fa441f8861090616ec1fd85392716382a059ce0105ce3814037802705c6004c3ef8d6305e6381c01090ff1bfa03643798e0f05da380c17a8e17017202bc017802d192e0adc87e86b1063e0f6c1a28c390f1e1e9c37b8e130236270c6fc8ef91c15004e70082f51c2e137470684e11c160fec2718e1300421bcc70782ed1c060b9c70282f31c0e02e405b80b501660b8c083802d0dfa0ac415b82c907320e946ff8dfb043a16640cb87e30fd2004c430803b0b7a358c2e9849e8de70bd470b806f09ae)) (q (ReplayFast.packedGroup 6 0x9fc6ff822322e6013401980c3081623c4931818481cb00e46fe855b1c1a05dc6fc80e522ee03c4702811b1c1207a408b411b80ca001402790b304460aaa08bc4bf08aa48f2078d217083637fa072c1771bf200e46fe855b1c1a0214031806f022e039470287df01f6485c22c8fd91bfe18b41b183271c0d03963f780391bfa05dc6fc81c7097e018c074800505d60f942bd917b03e6174c03c81a70c5e384a023c8d709be325c70280e508a614e42ae80471bf2073c3d587d301e1045e074830706020c247038e031c2e074c03d870881e3099c132835d060e055c0e98e0681cb3e4c708847701d200c41fa83fd080a382470684bd231e2d947018e170e161fea066c53d1c2502ce01d84631bfa0a0407f8e0480eb17dc31440218042381470a807501fa02b61458d6280eb135c702852b00de009e1848645136d008670a80210aae19143958d628043385426b81030fb21c6c64b91cf0a19004e17d80131c160994316806f05e6385c232880101d203947078dfd07d21f9c148401385f60a1c70a84a913c1002e08184ea800b325c01780051c1603c46fd811d023e002c25d84cd0996131470b8e131c1a0954249400b819a385c08d8e010016384c0108027002637f401c93310599004e05680cd1c2e06340058e13022e01d40598df90026041c0e38830819b002c70980ad022e01d40788dfb000a382c0598df90026041c010802700de033470292191c1e04846fe81c70fc2358c3ef84db1c1a01f44184121815a002c709802101e237ec0668e052432383c03a80b31bf2046c7008117002600147058637134a381c013803921e20fa407f84911ac6136c92a832f22ae09bc7068707106a37fc42f82c90eca1b7a066c11b0a5502b603a811b1c02001470580b31bf2004c05681211c2e18dc4d28e0705fa1902056c0d700ea046c700800b1c26001470580b31bf2041c05680e901ce383c702815505fe0be40ac8e171c061f6c31b80cc824301d408d8e01016637e4009810706160c147038e0303a60da490040758016384c0028e0b016637e403785390a7e384403a80e9022e383c06b921e80eb02cc6fc811b1c0201d40e382e280eb02cc6fc811b1c020d940598df90026041c03a8e17031a45a203ac0b31bf2004c0839169000a382c08d8e010c6e1b5c0058e13005e01ec03e80751c06383426d84930d6a4bda08dc00b1c26046c1808e0300f6004c17d8e0501ce02cc6fc805f060e381c0e988650fd6035c083806f024237f41f1883103a614e43e385ca8243046c0598df901ae002c70980051c16048429c853f1c22177486c412182360bec70280e7016637e41838e0703a60c04701807b0241046e0bf811b000a382c0598df9020e00b40ec8d6308c205cc3168441106643ac251826282ff05fc6b181d981e237ec08f802f00320084013802d192e098c1328bcd0c7e086a0bfc0b31bf214e408d800b1c26045c0098107005a05fc3e281d31c0e002c70980f11bf6047c08e802d192e1e343a482650c7e0a420bfc0051c1611840058e13005e01bc03e80011c1a01c426d848b0f66172c24a884b0b9a13d208dc00b1c26045c0028e0b016637e4010802700de383c6cc84d51bfa03640e380fd1ac6046c29c853f243e384208dc0051c1602cc6fc8013020e20c43e0807d08b638348638e08822f0084013806f01b603a406c84d51c1d002e0788dfb0b62045c08d835d005a002c700830704d6325c08f811d043a264a090c013020e20c208dc00b1c02045c18380b31bf207540028e0b0a8603c46fd811f023a004c083802d192e22b43ee88370236462403d807d001a380c7068443074a18b4953826b0d6a0dcc3a4411b805a048208bc00b1c0200b470381170236039c70282fb0243048431682648237381c0028e0b020e02cc6fc8117115a1f7441b916d001638040ea854301e237ec08e805f002600b48c486ad001a380c22183010c5a09ac3b6837c8017046c1398e05000a382c0ec8e170c6e05fc0598df903aa150c00981070242002c8c4417f800a382c0598df9020e0be417e8e031c0e0da40bf88ac83b309cc70280b31bf207540028e0b0a86004c08382ff043e20c40c6c02f00f601f47018e0d09ba0f1a0b4c4cb18c903c60c681691c2e03c4700802700de0bfc10f81d902d2385c0598df9039a01e40028e0b00be004c25d84dd09c6135c3e58e0d1c26383c41b83fb0a860ebc21e418d816637e40788e0106ca38140c680e701e2380414780051c160084013806f097612fc06c8e0f01fa0aa20c6c0e702d2385c0788e01016637e40028e0b005e035c1858e0706d20a3c2628e0d0dfe124a0b4c0f11c0219040b480d7000a382c0788e010c6e02cc6fc806f05f20bf47018e070442265c1b4863b0a7214fc14f8e131c2203a490f8e0e82d3001470580f11c0218dc0598df902d20d940904169816637e40788e0106ca0a7a090c0051c1602cc6fc81070042009c03780db01d2036470784d509a2384c6ca8e0c81e300b4078812101ce490c7024121824202cc6fc818d060e05a4703418d81e205ca090c0051c160084013806f0976133426584bf1c2e384c7078309240e036407e82611ac503c60028e0b005a03c4183812104c60d7436e828e824318b40028e0b016637e40838021004e00b403780db01d2039c06c8e0f1c0a135426891a11c26) (q (ReplayFast.packedGroup 6 0x1423084bf22ae0acc2208e171c1a18b43198e152772380c17687c103960332020c039105a006c01a81031c1e009c29c80c3001a358c64b88d70c5a3e042ac8e0b1126406201ec18b0aaa382a01cc035004e00346b18c970326380446b876f007238442a6822f2342006c01a81031c1e03fc6fe8027007238442a88e130ba6064c70087eb01b60dc445387c31c0d00e6013801b001a358c01a81931c02235c3b787ab0206383c06d80bf017a001464b8477016622246ff8e09227a088c1b7856c806b3814295802702ca381400d80c3001a358c14088f11bfd009e0068d6304c20014037816b001a358c0138e0706e21caa013c01b01fe37f40818e0f004e382c002806f02d608141ae80db001a358c02e81c9006a38041378dff007218b431b86331c2e385438e803d1c121ddc4448e0d0f5e4644246403d8c3e1a6201cc01b01b600346b1826f1bfe03fc6fe81c900ba200413e8e091c2a49e40308e02806b006c07f8dfd0392009c705800d1ac6040c7078461000a01bc0b5820506ba036c02e88d70c5a0f84400806d1c12383401a86850f561ebc70b8817076a1c22013c00500de05ac102801b018a00346b1802702ea499401c81050eee1b6a01cc00500de05ac00d80c5001a1cdc6b14027804e00847024027801a006c07f818a8037006c010c00d0159006e0068d631c0a006c70a80210326380432588d6804300e400d8e15192e382c01e802700421c9c70b850d0082013c1958495099a00346b182f91c06068c25084a71c1a3824351845b090247d421f404f87f60fdc1df8e0c808342ec2864027807a01bc0138e0301060102013c293009e3834705800d1ac6383c230803d0036385403781931c02496401391ed0d7e261470b407385f20cba030c6ad0fee3b8a027c03d00de0214020d1ed032d00f600d80d71c2a00346b1803d16fa0cac3938723128e0a1413c8dff1c02093c99f917c807b00346b181a305a61eea01cc0391c0218b400d8e15009e018470b86371c163bec01e8e0f0e4e41bc86787d7065100f60278c97007a0be4933403d81d2006c70a804f00c2385c01c8e010c6e382c3168efb1c1a132403e82f5001a358c70182210d4600f470483fd219a113c6c080d724aa384c93482b90d760f3c2e791bd1c223d4414c403d8d461394264803d08da01041fc882b0ff6182492b40618e3a0bfc197404f80723804316801b1c2a0184383871d0e4e0c741908e171c1e0bd431b8e0b01d201bc23283dd001a358c02e804f1df6137c7068e1300fa0d9c70381d701761f2c40e8821076e1b844c483990d4249ec70140618c5a006c70a806116fa0cac17e910f0d39018600d80391c020c640308e0f0c5a38540068d6300ba1a740398e0b097e09c4709826f1bfe0b24701807b05da0d9c952407380363854316869d00de013c26f88fd09c2385a027c06b009e0362030c62d00de008470b86371c16134c447804f8056113201cc62d001a235c6b1401b801a2782008d0d31fb2057a006c21b0036383c07480391bfa01846fc81c700be013c70285ed00e6385c0068e0b0c8649c477d80eb1c1a384c26385d30b2d003601c80611bf2001400685431c26004403c8dfb03824a72008c04f1c0a17b40308df900be00e46fe81c70036383c07484bf10ca1fac00685431c2614e40398e170ab6383426e806f0c1615ea006c0391bfa01846fc801b1c1e03a40278e050bda12fc0e389a7001a25f49058f8508aa00441ae8e09088616d431680c304d202ba006c04f1c0a17b40308df90036383c25f80391bfa071c07489a700e6385c2ad8e0d09ba01ec004800d1c06054c22183050d6645b431687050fde09dc38b8e1281cb12fc0e3845d0a7e039c006897c80e7013c70285ed0036383c07480391bfa01846fc81c700be130c38580731c16039470881910a7e20e2072ce0b0036383c072852a81cf117408d40738036383c261804f1c0a17b407480391bfa01846fc81c700be0f940928e130ba603c43f5886500f600241398e03233638041ae9010809f03ec90b90d31bfe0074027880b1c15013e030854a8037047400d80fd21a600743f981c2803717b407386650042385c0308df9007237f40a58e13099e071c70590c90a86006c02789a71c12048c1fb8e01088618b43ce835d04cd01862a9866500c2383c0108e17023e052c70984cf00e614e401c8dfd0ba2155c70280f10fd6216c2df411d8aae3812078c0e70af501ce01c8dfd0396052c7094061807237f403081cb03a2384a030c06f00c2381407d8abf01e201cc70984db0a1503c601c8dfd1c1a156c0788e0a80e70184702811d00e610143f985da823b13040308e050b6e382408e811f0a72382c22a83f710ba10f208fc00500de05ac08f8e0f0072055403081211c0905566fe81cb038a06d4709411f823e382c002806f02d619ec0bb8e11007237f40a58e130396174429d81211c0a039c1f281f70fde45dc0cc41218772119a08fc0391bfa049470981cb01e24c3470740f180c2381407d882680c304742f6830d007237f407484e5000a01bc0788e0b07ca05dc09281f71c2617a43f584c1023e438c0b58e0d098e01841f58956823f00e46fe83e503ee1fac42d81250702384a08ec0391bfa175c2a940f182ee14ac01c8dfd0ab603c4706411b838e14fc0b340f1807202140328005192e) (ReplayFast.packedGroup 6 0x2e64608839315b100463f9864b006200440618264878f378c21d43a383c60e8c48f43bf87da0fcc10880068043008486943b980ca012c9ea43b78b5e16ac51e41dba67616b49b0410b898622fa070c03f01c20af408541ad83ce076c1f791b48217042c0d69260876b07741f482fd07b60ce43b6837e822b1d241ab81150ad90ebe19c91210e9214b4935439b80b6088c12980690106404419c91210ada04d493543858206143a03dc07b00ee395a07ac5010e6212d407a838482470c3c11c812287331d043a2865a870b12d491d84ae87070e4451c438187ae28921bbc1930cc50da69e8874313010d9e34e928486c715ac0c2434989e62b6a193c5a317f50c6628c80470b0a0acc09783fd0a610c3637b881e861703e48b94307802e4b0a180c1dd03190be6340868b172d0bd69ac8a0085e724cc2d685a514690bbe9878b1285db2f441c88b0e85cf0e5c96f4259a3a214d2118caa316bd07163a0873b0e8e08c208cc119136904fe2c2844b09be113c9c58992825f04bc09f40df838a037a080c10104b109ee8e7827a85c7132c4ea40e581da0392166c68d0cf10b2e22f890c81df130c07742c18d821ba2050c60901410a461488594857f0b2c9ae42bb809a484215bc5fd2791037606e9238856b0c8455b42b38b0a4f0a0dbc6c110c501460db805085571b0c68842a98d8238aa0f0c5190b0106960f081a4853f1b0437542998ec64af2148c85516d90a3e3a8898285130d0c9c0428787fa101c29a40df81be29ba141c05507fe129421842818e7e4a0a13fc141008d09f6366912a84f742ec09942778dda4a3213ac837022d09c69118e650a6509be7ae88de84d304ec0c542678b1a2092130c76d1fba0d041e892ee84bb08242f3425989ae001a12ac44f212108be3b19110845b1a3c91041838bd644e40c1422b8ebe0e541cb8ac481d303a44e842218bfa180415b421f80b214ba10ec6710be5086e364862484330c1c13542058cce0d520fbc0a5030106d60da879483df0ce428f40758d8601d20f4c165227603345e292c883b308d454f41d793461ffa0e8d1210ffe04f490841cf8aea219a0aac41111e9053e0aa814e83971c643c341c38ed217143808790836b0fbc1f693310f25068e0358c588333376c24c8dd8832f1aac7954193832a112a079c30723c5029e07980a68323132c2a18442831b48fc3ca417f89a2122a0b9c0bd018e08620b5c2972749059e35288130739057e40a82470089028e088819e80a303cc02880a282b34c545d7415584f625e20a9cb9b166e0e1456d414f92f209e41368da8807b00f433f9364829700c415782b5060a27fa092c3a525310066016801904a1048e1a4860e8243205431340af828602ba08fc6e70f2504760b0834125c5046e36683210e61041660a835881e3189c3a2835881d7109c29a40e99e961ffa073c58d0282062a066c057009a061a05dc339176102ce36982e0815f09144f440ad8b562f92038c5ad147d00160028e6b1ca20aec72d406f83ca3c12036c1e5226d01863a6843680bb1b34369850c809f02c453180d8807301a401c40498a324f42023c585135901163688628808310449a0403d8cfe184a01dc24502920d6201ac70d0b5a230a013c033216a2f1a00dc6c50da604ca009d36d259900363a2873d06f5001e18590f2800b001481782bf1fad001616082bd1fa5000e07687e48003009c6fc800d0506000405c801b001a358c07f8e0505ce0ba47008e0700060a040028dfe8003006c0068d630002004c003901a8027009c6fc800d03dd001e39580071c1600346b184c10986384c70b8655008d001e0138df90036003425f901b03dd001600d80c3044609943b880bf017a00346b18005192e0dac2b6828b1c12004c7024001803602fc05e800d1ac6001464b800103263804001836b06e60a2c1428e051bfe088c01c80131c11000e0138df90036036c061800d1ac6098c134913f1bfe0a041448e051c2a040c07f864b1c1e37f4705814f0fc100060138df90036036c062800d1ac6017470381d3000e38140818e0f000238041b4827d04de38540018dfe8003001c70280011c0e00346b1913d1bfe00ec00d88d7004e37e40818e0f03a6036c02e82892342404470a822d1c06192435687af0091001e000800d1ac60a0413a80071bfe088c70040218186098a003c01b018600346b1827504c63802000ce07006a380400380011c12001403d8e03045601f4706801b017e249c6ff800d1ac6228c013801b001a03fc0c04001800e0024000835d004e37e40e9801b01b600346b180211c0a040c707846d229a01c2003c35d004e37e40e9801b01b600346b1805d10ca45ec3f5916d000e009c6fc81d30036036c0068d6300ba00140378e0f2036040c6fe8e0522b60f8c4028dfb0fa20112003c00d1ac6001c1304039844615b2003c01b01b600346b1805d004e37e40e9917b22da0d74002806f01fe235c6fe877122b6001c6fd834109361e8a001c03910ca45ec8b487ab0fee000c007888900e2097470484610c5a433470540398036040c70780271bf2036c0068d6300f60024701914924f243ac70487b1111100d6013825906f1009e0138165006a009c0068d630072380446b876f008100e600d803501fe009c006803d007220b400d803501fe37f40818e0f004e14e406d800d1ac6)))) (q (q (ReplayFast.packedGroup 6 0x2dc0d5819d276e05dc83582e920a506ae0d582eb1cfa424c7da8d7902fa3b5a0d5d0531f22398c0be845e833b3cec1758f10816f15ac90b803f0a56013486980c322be019405e8223004210f431f80b5059e1dc491480b7091a055e3c980b98446013401090d30186457c3b8830b07664edc1b5850d030902de1e88792807f013486980c322be019405e8223004210f431f803f057602e405a875307f602da05ac04d04460ecc01090d30186457c3b891b70672448c06090bf016a1d2485b83a8816f485c296854702ee02da05cc065009a088c1d990d30186457c05e8021087a18fc3b8803f236e448c15d861f01fa036c0609217061648a40a684a127ba42dc05a875307f602e417882eb1ece39548158f87204a06ac91a9232817302dc0be9120816f4194172903e816b01348698223004246dc19c82bb0186457c3b883b3120a43ec2868906807f02e405b8065009a434c061915f017a088c010843d0c5a0d7407e9217061648a415c80b5059e00fc0ce81b305d2055c14682f71f7e05f48b58eb30c3e04247d6827522910bde914830b009a434c07e822300420d7415c828d0186457c31f87710c5a02f490b83b300ca0bdc0be811320e20f941b5850d0ada1234258908509ae0ef422a8b8c85ef0d748b5861f05ee35e40a88e7704eb09d43ee42f780023b441e38116851b42947de8e8702fa35e476e4157817202dc1ae853f02ae1f7441b84411076110c22e907f07ea187c0748252836741847cb854b08ba06ca0cec03f00ca013486980c322be02f41118021087a02d405b87710c5a0d7407e921707660bac0ce853f051a117422b904d0c3e0e6a0cec2eb007e019402690d30186457c05e8223004210f405a82cf057218fc3b8835d242e0c2c91483b3033a0dac1b784a70a1a0bda1b7c04d21a602f411180650186457c010843d016a18fc3b883b327ba0b3c07e80c5242e48a40be916b0c3e12e46f382f787a212320cec2eb05ee37547c690471af205f4760403f857202dc90b819d05ee0bac1b7803f276e05dc823403f809a434c061915f00ca02f41118021087a18fc3b89217061648a41d98f171e1a3ba470e817d06d64f748b58e8f095242d4347803f035e164c2e6860486df067417582f700ca013486980c322be02f41118021087a02d416782b9017218fc3b8862d01fa485c1859229076615ac1b78f0d1e2a12641b593dd08ba06141dc850d07ea10042468197074a10fa1b7c2eb05ee02dc02690d301fa485c1859229276e05bc6ea90451f1a3b042eb803f035e18120cec065009a434c061915f017a088c010843d0c7e1dc407e921706160ecc0ce8f1920c23e5c9db816f02ee0dbc9028165209245ac832874907c21a3c22e854e833b019402690d30186457c05e8223004210f415c80b9016e18fc3b880fd242e0c2c91483b305d215340ce8465276e05bc1b7920502ca37147d1916b0e9211741f2868f0a9f42d43e68b9a88cb067402690d30186457c03280bd0446008421e863f0ee218b407e80db061648a41d98f471c523c9c22e836b27ba06141dc850d07ea10047a0819708ca200c798454d82ee05f477a8e291d3200fc0d783e522c506767a493b720e102d615c80b9016e02d402690d30186457c111802106ba030490b830b24524f941fd854d0a5a151c9db816f02ee0dbc0ae83a71dbe025c7df9065207e067471a91508a9b153417882eb1f0e39548168d7902fa3aea2a6c54b05ca40fc72e8f8b02fa35e475f454ba0ca39b47cb817d1af23b2a2a3d2170a5a151a1fdc04d21a6030c8af8223004218b407e80c5242e0fec296853d0a8f3c2c1728f188a7b013486980c322be088c01087710a5f4edc3c9452da42e0bdc17882eb1e0e4edc81143fb817202dc1ae853f02ae1f7441b844308820fd41fd845d0926426417890368a5714ac82a82f1204d14ae17282eb2069148626893dc851b0a340ab42e383aa150c4ef82e28a3f071c0e98f9e80f301e48b8450d810a1d2420583b88a17136c6f344f989c213ac0729085093a3a2a275d079093a39f2270cfad093a392a26bd085092e4272246c6b70919134685c80a281db130c02f8079039a0434085916901da3e42267c3e523350a6e218829b098f130c175870b0dc513163b9856512de1d1c25444c1a1121c2c8294315861e0c5454e445988b2297a25ed0b50a6912ee1fb84a289534bf498d44a79cd23e546bc8ec8886b10d47cb416980f205a2252c4a507160e3c5dd44a596ae0e5c58f44a380c613348bc44a18ee2127e19c837c8937069c94e41cf8eae073a24ccf151dd2175c78b4491810a119c074448da54e0b7221fc43f01c603b470d443f88ca13d4422884722ee1fc421f80df1e5238844018f328907120c5b783971649120e1c7838b17a112062408a15071e28e2240c38b072e289a23ec04d04a617d48c54467881624e20cbc6ab032e388c24e8f3c88cb1ee43df9177109610fc27a8f370bae3bb2231c1c72291117e6bc8ec488b329342d78c1888a70e0c509444da5d62e9206fd0531f223db473185d701bd10f63b882231ae2196412985ff01d110de1c58b74886b039482a43e3886a14fc1f19050886b3c8429f90688863130c38584f8851b133414641b3836614fc146441b835e1e8a203c52d21b510163ca85e50202178a1fcc76722590f7e06a848a84cb) (ReplayFast.packedGroup 6 0x434c061915f0ee2019405e843d0c7e03bc01f835d01b60c2c1d981c70bae02dc00784f9086a41e476b804302260f9426789d7021a1fb43f58f7b0f6e000c046849b2129003e914804d21a6036c111802106ba00fc90b80c322be1dc403280bd087a18fc07780b70002175c0e3814d00be01dc261916900f221943e48107001e1ed43f58841237a442c4eb81a700c63b3c76284690861018e02682230042485c86980c322be1dc403280bd087a18fc0778063016a0ae421d83e52095018e000856b009a088c01090d30186457c3b88065017a10f431f80ef00c624bc7ad4063800215ac02690d30186457c03280bd0446008421e863f0ee2485c18592290766128429080b91ed2037c7ba82bd079d000601f804d21a6030c8af8065017a088c010843d0c7e03f406d9217061648a4031805f00de01f4000817d1cf6414c7d8909300ee071c1f284c10986459c15c82bd016a40ca000c07d00de018c02692290446008490b90d30186457c3b88065017a10f431f80ef007e0d7407e80db061645ac3478add024a390473e8e630002071c901870b021205448b489f50fb601ec1cb87a5016a0ae418b412580fa01bc031803f009a434c061915f00ca02f41118021087a18fc3b8835d01b60c2c1d9807702b63ab47da8109098645a40e681d303aa3d547cd81251f65056e03e806f00c6017c02692290446008490b90d30186457c3b88065017a10f431f80ef007e0d7406d81c7016e3b5c7678ec50986127402190d105720af405a8ebc816f071c03b8109113e45a426184ea80fb01bc031804d21a6030c8af8065017a088c010843d0c7e0d7407e9217061648a48288e7921123ebc0be8ed31af20ae415e80b5206101be02690d30186457c03280bd0446008421e83b324520c2c90b80db01fa0d743b8863f007e03bc03180b7032e18b40ad8e671ce63914743800107ee071c26683e50212054403c916923361f74719807d0b9a20dc73f8443032214e40378e8482b7013486980c322be019405e8223004210f41d992290616485c06d80fd06ba1dc431f803f01de018c05b819722d61a3c03b815b1d623ef408484cd22d207340ea819d8a3e3d640928fba82b701dc111804d00420d7486980fd01b6485c0e3819d20c23b1c266815a833b01dc0a6830b030a088c026802106ba434c07e80db017a48a4032819d099a0a3415c82bd016a40ea0cec1c700be3e1443285390fd60f944eb85cd097a164a0cbc05f02fa417c8528fb91d06044c26683e5038e01dc43280791f0a1fac7bf854303e6126c85040ef8766088c30f83af04a502de031803f009a434c061915f0446008431680db242e0c2c91480b7033a065c22a8117106620d48bb90eb0fe2217c42281ab02fa3a2c72383e501de071c2d781f2835718b41ae800102a2131c7254197833a088c914804d00420c2c90b90d301b6030c8af862d007e018c05b84bf00ca02f421e835d1cea39dc71f819702fa1c2c3478add035627d41ca9121121506761119229009a0084185921721a6036c061915f0c5a00fc03180b7097e019405e843d0c7e1dc41ae83b300ee03840ce817d03563aac0849169039a074c0ea8f531f323eac092d3dd024a3f6c94c41ab897e017c0e387cb22d2208408484c71da1067625f805f210a3ea40e387cb1042131a0cbc063029a00fc02690d30186457c03280bd0446008421e863f0ee20d7406d830b0766094c8b59123094205f42908fa91ee6071c03c40e1822e065c41786090f6e484415c843a816f013405b817d20ca3e54734904f038e01dc22a84ba816f0d748b58609016e000471d8e6104ea054205bc4bf00ee065c7c78ec3038e056a031c065009a434c061915f017a088c010843d0c5a03f490b830b245202dc29e80631dd2387478a8f1702fa45ac747861f035e3c3c9198de3022d018e032804d21a6030c8af80bd0446008421e803f016e14f431680fd245203840be916b0c12187c0318f471c523cc40cbc49d008611541fb811710521072031c065009a434c061915f017a088c010843d007e02dc070817d22d61874347861f0a7a018c31f877101fa036c062830b24520ecc266819d1de2389474b8077035e0f943d18f2106d64f7425490b50b26173425c81f91bce065a0cec0b7099a013486980c322be019405e8223004210f401f80e102fa45ac30f8add0d1e14f403180db242e0c2c914870b033a12841f5826508aa387c03b8eeb1c3e3c6c20d8e90833b019402690d30186457c05e8223004210f40be916b0c3a187c56e853d0c7e1dc407e80c524520ecc9ee90b50972379c0cb8c190b3e3082070c53d00c6013486980c322be18fc11180210ee203f406d80c5018202f41859229076601947138f491e863bcc03b84cd0e1606141dc83e501c20dac05c84030962065c7978455171a4d345ef40e189423c8c12681c90572459a05bd217016e3c440bb9052816f013486980c322be019405e8223004210f431f9229016e0ae48db80b5069a448c0ce816f02ee4bb476a8e7b206603847bc419d9c420af478440b7807e013486980fd01b60c2c91480b71e6e3cec7768e211e6a05f43858e93162a0f9440687bc816f485c1859229276e05bc0bb8a911daa39ec8358fb1035e4c2a01fc04d21a6030c8af8065017a088c010843d0c7e0d7490b830b245200fc29580b50572)) (q (ReplayFast.packedGroup 6 0x36e2c688f30b3e23e2068c079004a0e4c060858d1366167c4e440c1804a01e41c9806b0a820acc0094025804a47f40604025a1ae163c0128015109a037c3478433019e02fc348832f21ae03442c8850f01b5037e86b884d0e96037c2c883330b62440c9a240df8ec2435c06f87910b62164419940df909a1a6406780d127421c1206dc07900d601941c589170a8a48dc62e407980f223a41ca838712ce2454060cb5d223a150203cc94d00f2258c06880cf017e01ac034806700ca0cbc06080df01b6039448a838f12ce162c2c889530c72143c19984f316ce09cc6db40e5a3fa2a4c34e40db81be03040678079017e0cbc4a680d100d601a40328025002a09e41458ff31f86118422d8ff71fe2143c06d861f01ce10ca06fc0cf00f202fc197894d00d601a406f827905164b047f940df81be03040678079017e0cbc4a6896300d60194070861f048e23641888dc71aca373a070c0651f8609b41398d9e81bf030403c869f045e1a6206dc0d1017e489a060c079019e02fc0348065065e263a05cc6cd128d01e603c80c1122901e605c807923ca0e5447440c1871e01e205cc0790172257c3b880c0817302e411e87411e7e23da05cc0790172254c3b980c1871e245205cc76d129a10e403c85770e821dd40358069122a4c444748f3f116a030405c900e818301e44a684390aee01ac03383651e6e02e62c685ad12a101e64b3876112ce23ec4a6896700d601a40338025002a1e8419991110efa16c4349869112b6257c2c789510866106403c891523fa0a042b4854080f301ac034825b200a10e42c5895280c70e24502402b80f200ac78f833f0e8e018c0a0835b0a6a016c01992b309cd02de05b8c6b0d06303a05bc6770cda302a03dc07b1bea27b4846407980563c7c19f806302820d6c1228033050e01e418f821107e501e60a0912106b61d3c78f87470e821d1489680b70056091c03c80ab251216148899173017204640c083b5131d02e63a081b481571d143a087470cbe4f1c57d40798d3e1a6c77792a9042201e49ee402b816e3c7c3a0912d0e8a1d1c0a0912122261d3c01580c9096604fc7c080ab128621d434f865e816f050478f87470a6502d635b86bd060a4a6a046c303038901f620b803c80f73d941658de880f31bbc0034077838201be7ce81f680c70cf478f405f8d9e10946c7403f8bf6088c312402186362ed2008c809172100260048681184e1a2c6044009a4de19f4613400397fe1674602400180ca013411183b321a6008405e80c3018a457c00080110c9e000c1fe8bc50952112a001c771017a019423e8339032a03a2000c223009a008486980c322be0ecc00086450c9a0024001803e8087485c18583f2807f01348698065017a0ce43b884a10f1e1d2485a8a0b0e2a045402690d301fa0c2c91484b1224205f42f48c1280070134111802100060022007c00f156a0e545cd400f87220e5c56d40098446013486980c322be0004129864508fa18841d98786800705bc89040018446013401090d30186457c3b8862d01fa036c06280c1017a485c18592290766019421e863f007e03bc000856b0a7a1314001800908ba010c02f80631e1e003c775406388ba045c07091771c3a386c42285d70861017e71480e11e61010e25f845d06ba039429f82e3088245dc422805f09ea010c270405f8ad617342e58e4901c24202021c43109ea3e3c24e8e3a80131dc4316835d01b600247788fa71c8a3ef429f83f708ae01dc26682e30946214c0ce4009817a15ac262835d01b603140608043001217ac2e540098ad617a4004853b09962fcc4dd84571f0a3cb2021c35d0b9a17442e580099e8a429c742853f099a01dc7c2400380ca013411183b30042434c05e80010ad614f426280fd018a030418580031f5e00242e685d10b96422a004c04d21a603f4001908f00ca030c8af80bd0446008421e80010ad618fc3b880090992055c843400980ca013486980c322be02f41118021087a000429e80fd00063cd41858faf038e48a473c807700be00fc31f877106ba036c90b83b31f0a21948b480790fd604247bb81f513ae3b4c0d3852107c5000e032804d21a6030c8af80bd0446008421e80010a7a48a490b87710c7e03bc01f835d01fa036c18580031c42390473e8e631ce2017c0e385d7240611a42188845108245b4432800908c5000e032804d21a6030c8af80bd0446008421e80010a7a485c3b8863f01de00fc07e830b00063ca4234849d1dda3cec02180770bae018c385810b130e25ac365872c80c73c44825816f093a36947624043800601341118021242e434c061915f0ee2019405e843d0c7e03bc021916b15ba187403781c900c61c2c78893b7208101be02690d30186457c11180210ee20c2c2978eec80c7000c000804d2452088c01090d30186457c3b88065017a10f431f80ef01fa07240318f29276e419a031c469093a12e45ef4043800201341118021242e434c061915f0ee2019405e843d0c7e03bc31680db061605bc7948eed1e2211a4007c5d70535000e03b80010ad601341118021242e434c061915f0ee2019405e843d0c7e03bc01f835d01b60c2c1d9805f029a000c7da8f911f4a130c3858469093a010c27b91df01da210c0e98f550f6e3e6c04693dd034e13440c2400380be01dc000856b009a48a41118021242e) (q (ReplayFast.packedGroup 6 0x24c0ee82eb00060e4c18fcb950b3a2e4a175d39d15a50b4656985a71595068e04f8b42812700b40a38dd106ae0d6c02d833f03462d0c10b802d028e0d6c1ab87410e8e374402d91210e9e024c168869f21a602ac48d898e842f016c27341dd815a00b20e2c7430e8e0dda0d7c0c701a603540f181dd035e0bac25581bc82b7078c9b840ad84ce04ec2c682090bca4a640dd40718b8e0c8c10b8274805b01c40ad80ad063e2f9c8f381c480431a6c01081ff1d6a0fc4016927d03ca1d0408f9108805b0f0c9cf87970e6a072a010c3c30c360084192832103b209d43c987970e821cf426d83a721ee067c01690e680430fc410882750f2e00843974323864a0c8a196c19f014600644f4432383b209d454c431f87862312091c5ef0112048a18dc3b717b1005600a84c4863300549994317802a1012185c01509210bde00a83be8057005401542f1802a0c62097c015025d07a600a81e88203005408040e9802a03a2137c01504dd048600a8120820b0054082415f802a057a175c0150b350ba600a8bce85cb00544dc404f802a013a16fc0150ad90b3e00a8926801700540054007802a001a013c015004d024600a80908417005410542cb802a2f32162c01510290af600a9390857700549bd42b3802a4eba14dc0150f010a3600a932e850f00545a6427b802a274213ac0150589099600a83aa84bb005447f4131802a04c20f7c01503dd096e00a8c1484a7005444641b1802a06c211ec015178908ce00a88cc843f0054492420d802a3ae20fcc0151c9d07d600a8e4283e7005482e41d9802a44120eac0151149073600a90c281b3005406c4033802a00ca0d5c0152169069e1c9927e83331db41e8932b152a1e4a0adc071171e069c5f381c5015a06643a5815a83332fc40cc93970159069e03881a71cbe02b40388b8f17e24e5c0cc415b84f62f72038c1ab00e200540ad80ad039a074c3c2873b0e6a4ab41ea8335036207640ea80a104ba027c24241d9802a08320eac0150362082412e85c501b2449c04a81c1096a122410f41d3a176473c05041cd8b3e16ac5ed41c98606047a0e3c5ad0b5628ea0e2c5a9147906d611a8e38836717bc3ad8afe835f005406a922d0b3505f600a876903864e420a8c7510672064a056c17d015a1aa40a8417d815a05440be8bf10d96251c1ca8acc833b1d043a2833d023e43f40db417d80e202b40a8817d033a06ae2cf85a517f506764a080150d961e1c39a85010162083c8a285c7220a441c3c7872c82fb02b40a886cb02fa2fc40ce8b8e834f28f42d18be482fb054405681070b3e05f20cbc5fd263d05f65ff817d172500de39680371e25059e36293e082a305440b38be50b3a397c5f3416782ce0542038c59f00e1059e2cf85a51cbe2fea008c0111c7105460568197034e2f945f88151159a4eec00a83c90eda25c40da415196f22fc45f48e9f151605441d8859d0b462f9c46f8a3c82a325c409f8b2d02a2008c5f64151866e17c414b8167073a167436b881117ce46340a8851717c5069e5fa81970b3e25d409f838f1661065e056819717ca2de45f78be917e22e3c2d18a3d034e2fb40d58a8b052e0e4c2c181d9159906ae369819c834f1b140cec94703330e4c56641978b3e2ffc5c9838d166216b451f839322462b420c8c6d3013e0b7a0bec39315a1056e2cf8bfc802300444374125860608cc092924481db33a407681b682af00544d0859503d61bb43b486c10bfa0aa453393cd0ace0494245900b25ee4c7c9ee801d06460ecc8ee872c82a30cdc3ac8878829b005436086e70e52039448c879f0d6e417439e811e827f00549e741258e7e379c28584e8822f17f437b86be822b1da437b8792815b02b45ed859f17b102b62d080ac8217005419640ef8dfe1e4a076c60312a9039e1c48ad081cb1b042d940e1a1c6282a06fc3c92385033e37b899281831b3c25c40bf883e14c2039c01502863092035c0ff00e501a612f83e680cb06646b54015802a039488e80650a81019e22d900880cb0054072863900d601942c7863480cb435c00a4025848e1b4461b40238d8a251a00ac06900ca00540118025131e038443d87870c3a045434f4025819e02fc0348065002a008c01289470cc203b40a74025804a01a4032890f01de0e1c0a7893d0cc2019a012c0e7071e0e5406f806b0182009408b8215071e0e5406f810b0ffd037e06f88e2822f039c31c838f01be4872073c11701ce04942a0838f0282448449041258b0a214208bc0e70c7214e40128541071e17640a09121202503460a380d11261045600a802301de02e4128410b804a033c05f80150046042c4a3410d850a09e47e5410b87e603b616980ed065503be00a802301de0932084cf010265041e365894680cf019c3c340ef802a008c43d924080cf01a403385c881c3038413c8fc281db4b2c128406b804a019c032820700d503962c880e481cf1634072c02500ce019410a818881bf476401240dba17a1832068c7470a6902ce368912a80f3027c059406b82720602012c079072e01e4012806b071624f2035c97700d5030645785ad123901ae012806b00d2019c950828101a2030406d8541047a159206dc06500ce062410488ab0b4623e2060c0d100ce0094950807900ca0e4c0c480c1041223442d189c881a30094950806b01a2036c2a082b31399) (ReplayFast.packedGroup 6 0x288c2d48b62803f1a1c01c801f0d160e3c59a430d8b5a120217ac2f514290aee58f8393154d0a0e2d6935a803f07bc00f82ba83df1a2c00141cb9696167c5ad403f87da0fbc0ff81d8807300e40e5801f007e07bc14183390486092c0d58fe5074d0b2e076876d01261634027403f807200fc0e58665075610ac16583a70d920dbc10d40a5814a07020fcc77f14fd054621089dc81c30f648eb403983de0e9c01f81cb0cca03840f782830396199401c803f0ffe0ce43b6874d038605446b8871503f21b3c89183b283f319943b681c302a2486c6b883391fca007c1258243070217d4049874d0c4626f42ea81b1096a07e49b3837c807307bc01c83a682271d4c20986fd0915038636180e08073304c0e58283067219942fa803f003e1db43a687750d9e27742c983b112f6044c01c40e181c20c321d9ca4d0d0e11621d8c5f524360ff49c6428383de0e545d041efa596072a08dc28326aa282201fc1650762046c1d381cb0d921db433283b3007e007c0e5861903de0d0c1da43b182360e9c0e586650762086a08dc39503961d3400f85f505762d4c5d0811b0ffd0ed60e5805b00c209321d9c6650bbe0ec62fd8745138d03b61eb80ec875f10944ee43ab803e199431387430bf217ec097853483e70fbc2f281f30bd50ea62fc85fb02690e9e3458775135619d460642cb8bea1dc400f8665252210ac211938f05950e9628384ff0f9d0e763ba92b486df007c332836f02ba0b12089c15d06fe0004089818687374cf416e436f8e8a0dba1bbc74d003e199416282df0bbd0dbe39e803e823707342fc81ee8203248c08d8101255100fe1bf837d007e3612024c58500910dae28284fd01b1024e3b683d901250d763a7813b0412163429b85eb13ce2f240e0434587262bda1a0c031003a0942199cc350b46296a0e5c1cb05ab1a0434582d485f306140c4804b219109de2c691a283970be413b81ca85971d3c0d582ca826b052409a4331827a0942193c3230a6614c420f812e8647146c0d5812f084e14da18fc6010e8617fc09785328637167c2d28b8485f30e5c17c43178caa1582183c6cb269108061008188850716b49a74269841209a213ec92d09c64a32137c341077a4bbc95b42598b860c5a09ac1350065082e2d6859f14d107761a2931883971dd400441c789c6082a0cfca470b5a2fb20ccc1c7063504964b280a280e301c4524411d8a0217aa056c20f1d3a09bc9fa40718b5a2fc2031c6f90df60362016c1bb245201c2013c6f9213e136440f4003805a44bc00140218dce1b04013811e800704740568063000600b41e18595024a0664084802083334c1c1e1861b0e9e3c0488481990646466485b819f014609620ccc3c30b8e4a4c3cb81cb07e1049600180ad00c60f0c9544063815a04940018063005a0e3c599930706d50496001928d079200b43a781cb07d9039e09d8207038206ec0528071834a0602031c0ad0006049403180e712ea01c2073c0e71661018e00180ad00c601c44a085a112d9018e0ee81250332168c03141998b46285a092c02d005602b2038c3c9125a01c494640ad815a04760168bff00061d3c092410984fa0422056c0ad00060a0c18381530eda0f441a0811d12c20662084c74f02110a0e0568003005a1d3c4f3858d00ba02bc18f81530eda2aec141431f8e9e0cec0a08f0113d20cb487c428395c2013a057c5c7129102b601680af063e02b414140af860e02bc183802d015a0e4c1988a04860f0ccc183832686670c1c01680030e9e0d745ca87870d960cca1aec02d060e0d34001838d06ba1d3c891878716661b2c1b5c5a716550c1e001802d0e9e05042c693350a6e1cfc3a3851d1e26493418382df06b10b5633a8c06824b16847898be081db1bd47fe4027824a03b2001c02d225e000c16a802706d6168c5ff85a301cd0dae0318a48804f009c015802c85ab009c00182d50b460b444ba813e85ab22ec16a400b87924a3400583ea85ab04fc50b4027804e000c1414027804e435c001839705a90d7650b82eb14090cc62d18ad085ab0b545244317862e1e42013c02700060cc4193c5a9064d0d2e0a08998866329042ce8a3e85d7050489042d58b462ffa0d3c6f7034d0b4650b85a316610a0e51585a31725069e4ff844b1415054e0d38152804f16340164003804e000c9d382070005019603289af092e12746b64027800600b4013805582760152101c3c915aa0a320dfd101226e024e2e3879480ab1d3c3c380550e7e147410380930375015629a84ad232d009e001802d0e9e1e1c01386d502761d3c3c38207038206fc39f873d0a6a493402a828322de0cc406183f1055e1e2c35f41bf840e06ec0df851d012506fe10381c1028a1d3c3c38535249a485402a810b06621d241f8802b07920d2a013c02d0276009a049d10125321e52013c003005a1d3c3c3820703820b541f94003805a44bc016802700ba0c7c0138093005a0174001802d00ba02bc889802c80bb04ec104858d038217ac5e48536804f00b402e831f005a024c02e813b0406009c00180af87260baa013c09f037e066c0a280af13d208fc0134203812600b402e8003005a017409d839313ca0b4202ec13b0e9e08243c3858d0bca17ac04b85c500b9024e016820301250cce2d38b8c812700b4049894f131a161c47741a7834e2c641c48ab48127))))) (q (q (q (ReplayFast.packedGroup 6 0x118c940837d01a615bc1318feb04da4082231c5932266117e8d0814e80e30ecc22b8071004a117c89988c505fa0cac05e8043042a109c096823303b5117e1d98034870b110c32f4071876611741d9800900860e1422f9133118a0bf421380570766115c1698251065600c406281030866112c03d807088bf0fcc1d98457008615bc2c98df722fa115613c9020870b0ecc22a84570766267c89e845b118a109c02b82d30453094401882290ed24e3206ec56f0b26420c7448df727d603748518d7309a60e1222ec2150069116e2c9845983ce0fba025c35b009605e60bc91ad21a5115e1d9869f23e2076a20fc407083e1084259827a88ab44cc01a4443832a43940c941ad831206b494044418d3e091c8e280d705fa23141c242cf859e0ffc121843286d30da42f083f28863368c6d586a31b39038e2188db6811709b40718d931b5a35a40458d96887f35ec6c88da11b4629946d3443d9f8a11847e44435850a09e47e78fc10d463f1a169c2d3128d10c66d884551b65109e1ab81190301108e6e58dd30d46370218cc0cb06310a6689f876309ce12cc00e8319000e0a6218cc3191326137c9ee441b8d32102630e924882d309e4033c06708da1184802406780ce4032071cd691b6e038c0b444019fda23747fa43fb9b8e11546e441699afa364c6d981691b750fde5568db487670ccc52b407b876601ea1dbcdc31bc21a8c6ec43b580b2016c1ad43ab9ae6359a1b4c103081103ee90b80fb06b604f486943478b5a167c5354333a2662d742c88205242e0df2186c4ed18550bd63c793dc85a30bfc382409394e616b4624404f81261db44a080ed009d0aee20d85af07ed099e13385af0b4227f2133c9fb0b462a32118c423173e168c516420b841628342cf8a08841716b42d18ae8839728bc2d18ba882ab04ec133415384160cca09ac7550eae2ee2075c0eb071e2c9a075c38f026a0f9407581550b1208240a981390af105563ba8155061a04d41b7415582a603ac1048139037607047ce856282a7109c09ac13501d60e3c0a38153008a057a0a9c38f026a03ac0a381530092057a0a9c0eb026a051c2c6838f0eea0da417a85af0461051e88a8400826b03ac0a98147071e04d420683e4828f0e3c0758153026a0f941c780eb02a604d40e5815301d6007c21e8154826b16340a381410a6e104415d813505a20fec5a885a314390aee0a383aa82a70d1c1c7877502a60aec29343638a264a5215dc775222a0d8a0a9c0eb071e1dd415d875708621dd40a98363876a0bd2184c3090f2505561048139153e06ec11a8f9d06c6219a0a9c7750b1a445409d82bb0a6e05540a940eb871e1dd421a80eb07a2011443541ed9442168c5ac40eb871e1dd421f80eb088207b2075c38f01d60dbc2d2839716450dbe1c78397163903ae21f8435071e007c13f8141087a101420e836f076e219c0758a78888309fc597443f8eea2a0221ec7570eea129221ac38f27064d1a022c8c10282011216ec32f05b9107e4a1841e8493091c369835904921d149de4249848e250c1ac81050e8a0922191c5ad0645107e123841e88634cdc4368152884f1dd429344238b5e1684519441f8d9e0d543a2833f067a18a4210842900650efe1df870f101d0eae0a08209075510762c38141080a03ac79f4417882e15f42bb8ae6882f2b3c2b88acc86d31b3c1b482410802109489d8537082e1e6220dca070b422832191c59f14650906460824106464f421dac5a3175901162128045080a0ed429a4417a28245948c99280824b04941d6423382a2073411942678412070404c8f7104ce16344a28536880f1b3c480862a8803082409d83ab8b1a4eca01dc247128600ec211842b04b60d52035c07900d606421d4cdd10b0e108c09843a18846096a16ac23b047229da134ca150b5e2c6a0afc3ab1432168450f4045930223041d4898a807723940af80450e8a00ea075c74701d509662c6826884a71dac12c42038786080a05bc2d5016d08ce0a8823281a3094c2c380d080d31804034436d8802101a0a8c5f902a102361d0808c82330db408c44058a362f1a172c77305c90fee2bb88f4850f1624143415f9286057a159c61b056504c6098814287ef168c56f42538b0e094a1fad0e3095d0fc6207873f0cbd0c66380831887cf106420b8b7a82ab15dc0aa4041953e01046e843e587ca16b42cf8a1e87cb2d1c2d18a1a87c705046e6933487c31d1c5e380ea826b288c2d18b5a81d70cf409a80eb04b50f665c0859d17050f4696d85a5149d0efe3878c3c86030c043ca43b7916216a4494414782823a9a068c14701a214d412583b686fb085446281e7a502079c0c4408f86fa16bc047439b8736294c52e439b8b5a16bc60b410f8316043c0c442b58d9a0e6c15a40ab8e7602aa0d4ce9b035228dc7a643b98eaa0ee20f7c3bf071a07ba1e7c38918650f1e58e85ab16350f061e08b3d0b562d221e0c5a70b4a2ce20a1c35506b6050c12d407384b601cc1ab43bfa67216b49a1428385062d242d48a1a874f0f0475741ef83de2ce42d78a1a83df16b42d58a18803f007c1d392cb03dd0ee63ab875916a90b6e1cd82da876f090c0d543b58a3a0732037d1150276081c0e0806f03750ece57c897f1bae11ac6f240478b0a146405f812f008d0eae2d785a316750e061c98a1486fb29a42d08a5086df) (ReplayFast.packedGroup 6 0x292a049c4130ea6102c07b404ba1ae00fc02583ed000e024c2e08243048e185c30e90fd0d721af426e82f681271dec02580070d3217f41f68751042205ec89083570e8e0c6414c821f0d8e091416d85110d7a122412d404b800e03fc836809300961a7a049c2470139012e07f81ff009605ec11780930d3202765be8752809744841ab913d0e8a012c5be87530d7e4c5c34c404b8d8e091c1228b410d721a6404286f9053500fe1f9800720da00fc025869f0d3a104c1218247061606b2025c22f083500fe8368007007e1a7c34e86f70ea500fe83680070ea20fbc3bd805308360bf402b83530bfa1a3c3a4803f0656484406286f7038900fe2fe86c70372075420586bc803f420c83d84791bb9007602c8432800f010c00e801f00961ffc1aa833d01ba08441aa833d013a04f43ff90e9154209ec3a2821b0e821df43a38751023202dc0558445007e4f64003839881bb117c1f9404b803a012c04ec3570e821df402981ff042a164c0454053884e0fba025c01d003e1d4402b804b042a05ec0b687830ade019404e83ed23020de40298282813b007c00e804b00ae01941f492cb2422263a032c8750201012e1a9812d00ae007400f87511dde0fcc1f7831d009606240d68065013a1e0c2b791a30ade22f41d2409d86ea1e0c08680b704860dda032c37506e20c741928065013a1c7c8d1406586ea0dc4032809d0dde03743e7887d1191027632e80690885019638f86f10cb9012e00f83f301c61d4400f83f300960074777872500ca015c18387290bce1b247c9819f0331019600f801d025a3bbc1f983ef0096019402b87510e4a0274071c719128d03769c586510329027632e87290bce1b2426f82510062112a032c35300ae1d4489e917d24220dcc3648add059e03d40f8404b803a21342c9401d80861d4400e804b0ffe0d543a3874101f644cc1f6856f0b264f64032404b803a03ec89983f30b2607fc025808ba2420372025c01d01f644cc2c9856f003e0fb43a8805700ca088c6c2868d0c8a012c128401d803e00741ad820502f6038c1f9401d86660074536407184e609e4211406787ee0a2c200401d803a435a032c06504e609e46e740659b720a2c7fc405380a60d941b08f2280a73c0c801404ba49e3a8200ec235003e1a4c34886650ef6012c136808b013a44642738aa12236085c00e8053089e03ec1f983ed03fe08440ba82750006080c3c893a909aa12c40338169076e2abc038806507ce0d94139801114f903ee00f80e38e46251a04ec01f0d26012c199805702f6067c1f987230e4e461425c8a4a80e32abc0328365167d012e4e0801f803e012c07d913280cf019c071401f80e2007c04e8a6d2266231410a82fd065602f40f9410d84c637da06ed369030d03064cf8458813b007c74f839a812708143c1822f048e1a62038c09306b605ec0388355067a1d043ff877d021901c6049801f00e21a7c06e839a8127024c1da80c1033e027400f81930b2644cc462821505fa109c195812d017a08cc1cd419f977e10ca0c9c09d1099030604982471d3e10b204ec093003e187c04e869e8127007c3a880c101261dd42c99133118a085417e842706a6079c19580c50206067c03d84510ed2064a0f3c3b30127007c03880928183007c0f3877502f2164c8999185088203041cd41e7803e067c00f822903ce0a146388a731892164c54d9133230a11040608c2909de10540448e72850b10240f3426da2420ce47ea817106fd08a612381e780e21a7a04ec59114d9022e89e913f07d901c62c8804b803e29b2021c0430095007e00f804b0086007e045809d06b60d5419e87ff00e2007c3ba818b8232043622f810c823308540bd856f1bee0a147f5410da2660fac2c981e68117027404580710eea08540bc8a4b01bb0d6c09e8355067a43a43ff841e811702741aa833d06b604f487487ff00e205e406e91330e8a47c403084b304f614941be88c50746023408c82fd0e821d1c3ba83dd0ea24f6434e832b06d218b4062848f0316499417a810d011610fa086c28504f20e3c0868ef71f8a10f4171418b881e190c21a83f704da10c206ec7ff0eea116a04ec071003e1dd404e8247049608a40c582b9042a15bc6fb80dd0ea2460422a42b9848e267c0d6426386e211520d6c1e7035a0faa114c09d0452027412380710eea164c89988c505fa0cac06287510486092c10a842706a604b408180bd058a062c119899f227a098c228819884c71da41c242298c42251a0ccc07b0331062e04e861d128d0276038801f0eea05e404e810f842a164c2b78df701ba08542c9856f1bee0844169832b05f6115204ec229013a44cc46282fd04c60cac08191a2813b08a40c5805700e205e400f87750ade37dc04e921108a90276038801f02f21dd42b78df7021e062c0c4809d01bb0a2c831409d857201c400f81790eea15bc6fb805706a61d448c282c91d1240f406e8433085a49ac16783fd092a426c04e843b0d4621f43ec90a888771dc44da919c81bb15bc7448df701ba420c3d687b7087621fc85184950a1108a603881790eea164c89988c505fa109c02b83b304a20cac9088031020608a4219844f00f6000a1d9c7750b26098e169913282f31dd434f407180e2115c1d98179186e1b3c0ed417980e20d6c09e81790766117403883b308ae1ffc1aa833d0012)) (q (ReplayFast.packedGroup 6 0xa5c0c7830f1ecd027651c8b7717aa03045e140578ed217f437b814f035e02a402b8662808b001c02280230b2a26840f583db01ae172c0118045134216540f583db01ae03cc37687690ea205040e29334808b011405b937c808b001c0118769016a070c05b80450b1a050405782710a6614dc0c687430306084c04e86d70e0603644fb89f311c225a418989e2808b008c3b481c30bea01144c993c101e6198c22581412565011601181c3016a02dc381858d008a0504057853704e2060c109819f01b1030614b818f1ecd02de04780b5800e008c3b48073023e299a039c0230dee1da40d780730d3d02a606786f70bfa027634f81b080e71b0c0a489068047001c011404b92860924096869d0465008e04e804b00463a7c039409d82fe012c047c00701d501d61238366809722a4011c0070046012c075937c8097008c07580f70182008c075804b02821d043a38533032e0532011c0230097012c03a80eb011e08c454181b7061e02dc11c8011024501d6060804b067a1d043a3819d01de0ca434b8c69013a068454180a900ea0d42054c3530152001204ec1ef009603040ce8c690d2e0ca419e874101de1d1c03a83530152001413340758a6a0d6c0dc92968097001c43b80c1067e01d41a9804b01d6067c0e692b300e501d606087450ea201d4075809d033e08c43648629021a06a204ec751018201d404e807280eb1d1436180b500e9027619f81cb01d6067c086869d0139072e2e0810d00e90726338816a836f03ac0c4cb7307162f52060c00706ae05043a880c101ee473c075416d95062a22091cb8914522dfc0918b7682d70c4436c871111062214439887102d6087458b41038d961a6c37380e50e5249548da810324b605b2069c6c10dce050c39e81b70d6e06248d584db12aa172c01880d3055d052e373814b0d360c1a0a5c7510d36052a0d4c1c90716167c5b041a197862f445448b2917a62eec5bb8bd70a2e08e40d441138d8617dc0d0869d05563e8481490ad022507261c58b4e83734acc1a040c58f3603143c341b382e20d5a0d8c769278203cc32d41af829e0ada06ecc5d01ba0fea0ccc1b10969014e19f805301362d0a070c76d01c1053619e83e1029a06620d6c14101ed05fe1f1937c823f064c0e486e702fe047a0d4c3370365068635e86b70dfe3fea0cfc9f311a6252c470899b08fe272a028c0510b5e16845354199916e2b54469894b11ce24fa0a6c26b04320c220a5c14d0286052c39e81b6832f17741804193a182095c3c940ef855e43f4077418b8342078c0f28794831343f418183db00620f7a0bfd1e30f2103562019076816b1d1c3a080b507fe122c94380d5031905ee071800280e31b04373807102861cb439e9275036d05d6373850109fa05d40db873d023e4f7c3c841759ff643f4069816d8b9646aa038c14302fe01c20b4c5cb1ec5058e2c48252829f1bdc3b480cf01e61e4a0a5c6c10dce03943949275006205fa0a4d0e3032d0086373876b0041050e373802180421e42090c75d0c21046606982b112c9043e87793950e51043621583a08217065487293ca8087180c0a58042820317fc1f840ff81d600d207dc0eb01ef0d1c61d85a314c103d619181ca818307bc0ed40718e7a01c2046d0ab018101ce07581da80a70cec12d814b00a501c6360829f0d6d014e3a2804304b5014652a85a31845010e2448294800f010c003403f828608fc1228072800f00fc79f805106a60cec19f803f000e081c0c0816318bd014654f803f81ea085401f80f5000e162478e403f81ea44cc07a8215000e03d401f8321011a0fbc18e858903120e948f7403f81ea44cc01f82d301ea44cc046807107d203d4003858903e500fe1ad835501ee3a7c02983f300a20b84363803e80a703d407b8007118e014c4a1828680a71a7c02940f781ea44cc07a800700e20bf41f4832b020647ba038c8c501e9019e038806681eb00ac52b40f18e6609e40d4405386aa053c19e91a0803f014c00f847b08de11d46ed40e398b635cc6bb83aa81bb11b4230904a80a7007c029847108d237d2029cddf08ee41f2003c0dd00a6001c1ad921722c1037609c8006818b07ac0d7401f803e0314235846d1bed03166f98473214503066088be109e23012029c007040e04e402940ab8dca065a051c28d2725027607881490241001e015800680cb1a6c0328eee811b27bc259408b817a0324195403f87e60fb4028808d05b1002603d8f890bcd001e02180070ea23c0401f87ff000e0d541ad833d01160274942800903150276003808b00961a7a045c03f06aa1d04003877d274600fc1ad820513d605ec1f982fd06aa1d043be833d0e8a43a4003808b21c6190c35b86bf0d8e0aba045c03f06b608144f58355067a1ffc9da87410e8a25cc003403f807e012c003403f807e001c4f2833b08920e9c05183ac80af438c321890680971b0c4a3403f807e21340258673000e07fc0458057025a0274012824305560b3c2098907060a0aba04ec04b007e2134004810e8097030401f884d000e164c011913320da012c2fb86c3085e104a025c03f109a164c0298057000e008c3a8842d0096394c12883690062113c0cc40938d721aec042810a8097014c02b88a924220ada01fc03f009619cc34f824b048e090c00385c10d3a1d440ff821504f6022c1a980930296) (q (ReplayFast.packedGroup 6 0x9dc49b85c704e20be2027cbad009e168c1c04091872a082a029c053071229c201bc5010d8a1b9401b408f855a0aca038c1ed0b52167450f4065864201949548eef10ea1b343b4808f079a0844048404ba49a2762011c023009601d2011c7ff0096008a004c0091405012e05a804b0ffe01c205ac0250097001c02540b18a3602fa057ce5f000102ae19082b481530b9c226409b87761e4a002c69f000901ee1de92a8801b169c4454003813602cc001800d013601ec02e809d8eea4be4445409b801a024e1cb8b9c81170e545614041a1620e4c020407b801a000c03a4077872e0e54475407584620e4c15d4073872a2b1a030c7570eaa0d1409a404d872a29da012c3c9118900360308073001a013460e808b027d00360398025009a0f24946892d04fa00341f781df05a200a40ec400d87921db494682ff27621c745b2800d043501ce57a804c80e30e5444840699f064adc8c792ed06f10136030804d00d2015c03780ea80d301cc03483c100e201ce361912a80e3000c1e78069809a051c02bc38f06c5014e1ca8aa4809f28042d18aa8809b000c025c15f07120aea020cbcb0afe4eaa01fc7cd0726105a015c5b501f20612012c6c31d99000e54f87ff000e1dd40014023871e0e5c13440198d8202aa001c355000612042d6836e8007072c01580ea80030024891800904c200240008003004602e405d82cd134205943ff8019242218fc0668549051d008e00481d70007000405c800280331bb4166833900d20cc41ab40038002000c166804d06821bb44d08009067203843a880190b96032c26f873901d100660008003059a01341a08009067200643b6875107c6148c4ac803f0095000e004800106721db43a8800322421b34096813d06aa091c11f810b004a00243b6833901da457c1bf816f02e21d44029836d0806008a012c6e7013a41b40494003804a0004004899f0eda0ce43a8804d00320d04001804f00ae148c3a482270046040c020405785d60022027c001009a00243b6833901da457c02140038682006400483390eda1d44001804f0286008c1f18522800700243b68751067202c49e580ed22be0dfc1a080190b1a05dc291869b00064b5c113802300f605d40a140538d3605ea021c37f02e24482012c75122fe00060048001004a02ec0b2804300a30bac52b4043a31a170c2c48316807f005c074402f8bfa059c0174025804a002489081411d3e267c028402580120ce40268001133e1db43a8804300a600fc0a0812d027a484401286cf00a303d41cb805080a7013402180090ea2448409e91752421010e026800100121db419c8751007e050409e805321b60db4233819500860402029c3391fca012a021c751009a45d41a040258bea010c31140018012075c004876d06721d4401280530d2e013444382230002457c24f80c901ae057416f93cb036605ea029c02500121db4026888704862d943c940258012267c3b683390ea20dec0ee837f07ae00fc0a0813d02e205bc0128697009a015c11f810b02f6100c09382df0da6014a02bc0090eda04f40a0834121b6012a012c009133e0094194876d06720dfc01f816f0d3a263a021c61901a900be021802e80a7020c03f80bd05b901363ff800880971d449254043819e142c08b40418ea20d0412881270c0e0134038801e807f4484004401f8d3a000c0718129003e000a004c007001100ee18a8bd7062a01ca017c5fd0dee0adc31e92f68013002409c802e801300ec3a890bb0082002419d802f024a010c9e2803e80871124004404190ee00ea01fc33b26e60464196403b805e01440a081ee805f27940044023844e0a72010c6ff0dfa0362004c007001202e401080eb0012041c9c28023004203ac004810706ba0d42010c02f0012041c3a8815702960082017d2cb0011008601080d28013008c09c8053028a00240d1802f007d0026029802300121da402080430076004c09c814504fe10141f0869f06b200645a1809b24220ba49c6404382721d4410481c1037606fc19f835905ae0062020c8770081002601d802300a6010c004841d0025002634b802302721d443c3820900ea070400184ad095648a40044043804604e402981450076012c02b8bd717a62a24338816b00862f5202bc04b0272051421b804300ad014e01d9385004604e43a88209235e07040dd81a500a6026416b810506aa00bc3a081be80a704e410481f70381010601d802307520d4201dc023027203ac01d83570272051419f81a300a500ee0758023027200ec3b485fd0dee053c3318567022e0454181815b07b500ee03b8023007601041cb838f078d010663491150772120c8579365008100ee03b80eb0046304c068803b022501de075802302721d443c38209239e01d40dd86c700ed01d63cd80c52365010e03a80430261009634e8024813b1a6c0724023800e008a047c3cb144901ce1888a8880af03ac0b68189071607245b8402380ae008c9be4057804601161cb86948047011401189f101ed011601189f100ad008e01180451d3e0142011c0450046023c3b485fd0d8e1bdc35c901103f50116003804480af0e3c1f24045808a008c02b8769023e299c07d4057808a015c03980fe80af008c3b48057032603ac194818b015212040b68311013a0e2c49a8b1701822d82054ca9d171629d46388bd718c2) (ReplayFast.packedGroup 6 0x1d3c2d390bb0151002e0168043008a081c9cc91170cde026400581ab001a012a005c13b0042001430485350d3e4934005850922d63b6c1a78fe8809742e4981404797661694542402d805a01160028021002500b601080050c12093c0168b1314f60c4411c813f06520112016c021000a1824127823b005a0ca401d80458d3e3f5a016c02d1f060ef40229399057e452a022c3bd00d21dc4137402d808604ec9cc82070059010e002802126f901063418ada807f168c582402196ba00841fc803d8e9642ec6094033a22205c419c8051093d008601086090ece444419c876703a2010a010c02100470fe401383910135008606f8767225a295a00cc161040100361528f8280170234633830d1821001600580c9017a01fc00b80830052003401c87750c12094400c87ff00ee008474e802312820cac00240198c1200340058017005209443ff803300ae002c754801880670064005807f27321824006800b002e00a412887ff006d00861ca88d480331824006800b002e00a4128807706960082005c019000e00cc00c803d0122085413b858d05f20584005403d806600de1ca8a0e8067037c00c402f840e4e6400f80e702120ef47c182bf07d5007e103813b03764e640388405245206040d283bd009e04ca00cc019001a182400f81d10175007e00c816300321824006801f0739009e98992fa803f007c6b780470686097c5d8401f8a32161488a874f02ca1dcc01180cd2495006600c801f22460e5c07a4021a2460e5c179401f85d6006600c8c41007e00e40068c3f0eae1de444c8869072e0b54309841925e9006600c9307003d00666208019003e00e43ba860925ea1a7c2bb804500c2023c21c808a8033007c00680390eea182409d8405004e0d74020824f18824bd43ab839705aa219c115801901161a6c22784391fbd00663b880210552438c00c4027803e003401c8c4125ea15dc3ab8779113221a430487750d3e0e5c16a861310ce104411593750d8a3d5c39f8027011500ae0319006803f024c00686090056163400f834b02822f0429b401f805600343ba86090062008c2c6804b0a6214dc28d812f04460894140816f059614c428d8747003e1d3c895802f0da900c6104813b014a0962015c2eb01390036032800d004a003406f80570e9e003401593991ede4582015c02b0e9e42ec011402b801a1824465813e803b48a48b980fd0971003600680390c1200dc03b803302ca00f42c492f500a630fc2be84191ab6420c015801d00b200c42238014805700ac0c3405383c20b9412f82f0807b00cc01b87751116314c3ba888b00ee1d3c28c82890b4e011c054403380ee00cc3668037001a0a42019cc410eae01dc01b800d00721dd402992f50aee1de444c884f00aa018461f886d0832145411585290b5a00f411a834f00660e5c50140618ee21634058831f271a097c1934055a5ea15dc3ab87750c1202a42d5807d187e08d40aa802280a71dd44458c530eea222c97c805300aa01ac33540538da61dd44458c41006e1dc40068039046a073c1158027804e069a01bc07b006e103401b8d6f00a500de03d800d00721dd403080370d9a3104045807906ba30fc97a810f10da10e41158d431e0101e60458c4100f600dc366800d00724bd40878577087242442c68052806f018403d80390c1200dc620808b25ea05542bb8c3f0ef2106406d403780c201ec006803918824bd42bb8779113221a401b808b0bde10e403c808f0b5a30fa047c58d01620952045c397011500de0118235006d01ee04e86d322560e7203cc397127500de3bc889910d23d5c03e8ba315c5003601b800d0eea182404b81fd0d3d00de01b80658eea000201bc00d0eea182401b913306421a7a01bc00d0eea31043ab8065187e027c03c92f510da08ac01b85ab0151019603b800d0c120b2c0bc4051910e0dfa006c00d22460142006c07901421b340068065013e0e741908eef255224ac1e2821106d60e7c06c406580f202843ba860901260c8403d8eef255224ac1e2821122c20364011808f00ca1a6a006c0790e9e3c4c0064065844a3a5411082c0801b1dd43048065001a02a2050c87500ed027e30480978eea1a6a047ceef042202aa03cc7750c121a7a036c3c904fa24b486c83ee80af0e5408d40558d2a0e4c507405384160e4c07a40218bfa299c37282a900420a84243825c8067027c362806b032201e47b881bd05460a9c9728111065e12d477384b8804301c404780328013001c004802100a63a74106805500ad014e0108009040e014c09d91152732445c04b8f9d01324aaa029c06d1866014c036c02100120156103806c80430024010806f00ad014e1c483c0804300843a7800903a60152010c02100a5026e9c48afc811f066c09581ba80a726742d2805280db1b4c71e83bb21761cec047809f1ee206f4088910100d9023e1e183d5066a4e7c0e3879280db0eec0368794806727fc80382ad006501c609b8a8e8043002430480210142023c2e285c71c32025410188de80433a7436291cf0e6a01c42e285c70042030c04a8503224e4c240cc8059091210ca010c2030042026a047ce9d041e45144df817d09f6028a038ce9d228a26fc27d82bc809f023c132400980e21dd4000804f071a0e245d685a30011013e03887750002013a038c38f00e20f9410a93210b1a)))) (q (q (ReplayFast.packedGroup 5 0xfe400a89ce80330f2458040158b4a26a2007c8c11329002e00a800b001e4a3c000400f8016003c00291230282054a00ac00b0002002c007876700661ffa007d121001700645ae813f001600542cf800e8017001400c8b5d027e0074005858d0482003c2d080a8803b00fc1764019804204fc445859d001d005661f8b10801f005496a400d80ae00d2005c01f02c604fc005801f001e003400c835d0125006609f800b001a01d2007c00b027e01040218c410eae00e43ba800f0aee4bc444e87a9001a0b9c27783110e2500561cb92b8801b001409f800b10ee00fa005c00b027e007c5ae800d00624b82006c01f16ba04fc022800b001a04ec2128dae801b2c442cf92d4801704fc022801f16ba114c016800d0b1207a40178c1d02ca1d34367840712f610a40058bb104be192c00a400d805a011401b813f003e2d74229802f027e007c0228b5d00460bbc01d8329005a17d422986cf001e003420389dd046a44ec00e8665008e139427d85030e26220c40385ad058e0b0c58880870526163425b80190055011e1fa80dc801b1094006402d827e007c0228b5d008e00b4229802f08a604742c6800c805b114c017869d0059011e022801f027e2d74965802305de00ec1948453001e1a7401680a7015202243448e6a805b114c016800c805700ac2494045803e04fc0028b5d05d9010e1cb807280830e5c026403f872e0e54560402d805a17ec1d740378ee22b743468c1d0762016c4e9402d82a204bc02f401f804200b41ca803f111600dc04d801f122500fe0168395072e167401b809b1226007c95c402d804200b4445801300424df400f9384805b0084009859d00424b1c9c28b05003e4daa011c02d14f5008609f802280171084214823c800b002c8918021000a06b4890800b804200140058911072225a439080050042002c488839112d2020406580c9018e01fc01f8207273207d460d403f93b616a4469400b80160084002803f00821824021815507a5010e02e83d28083002c01f80df00420014304804102aa2c4401080050085010601f80df00160084002805d008900fe0028021008200fc50940418042001409f8383000a008409f8040808b2c44021c59f26d501062d1936a805f16bc054400d8b5a2c42005c021000a002c020813f0019002e0058021005e222c00292e8805f002c006c02111160014006402d87222a22005c00b004200140218013040e3bbc017400b805a002c09f8045000a0084584855f10b22c4c584813b06921c4c2d3888315ca21a47b886a700d606d411540458042001400588b2801b16749b5400b8042002c4458005008e0084005888b005a) (ReplayFast.packedGroup 4 0x5c0048018801b003400cc015161100365078775000600649828b07001e0034037401b8006267200cc0030012056200bc003224a2c8c1c88aaa802b1d8488880138b1e003a008c3871609003e00a800f000e026c92480130712000c1e8400f9826003c52b86c50d961b3c00d8c5502420efc00b8311047219f4008400f8006005460981f9001e00640098009077d006601e81f8802b0054013401786360f6200ac00307160f42007c74d21750036024820700e204ec9cc81bb012a3e74955400b8006208a002c003000221aa001c003015e0034001912300160ce406580c9018e02f4042807f002e020c040800502e600043b690d7109a434c30a85c11dca1a3c1978705136e0dfc0b880f100ce233a006c0070007000c006800b223a003a006c00b000600345ae800e801b000c0058005002a0034772800e802b000c0058005001a003c947800b01960014001800d001e1d9c2e080c9018e05a2007c0770ae50036481839112b9000e012800b00fe02048e38015000608b4006800b001e0052001c00b0196032406380bd136e006400580150b82020495b807f002e020c014801d10ea3b94126806d1d3a2504001899b129624444f988d311c2022414b82371c99007600580150b82032c064870525190056005800512060e544f1876711f6)) (q (ReplayFast.packedGroup 3 0xe1c1c780090b46284a004c01700260e1c0568008802f005c0098003015a435c00880190b46289a00cc0ad00060e542d18a00802f004c86b80188027004c00b801b070e0066008859d0031006e00b8395070e0044001801a802f004400180090b1a00741c78016803b004400e800980221674004401d8b1a0d7a00dc58d0b3e2d3a00cc00300362da200bc59f1549004600c838f002e001c00780108033000c00b800f16c20e540038aa8802f005c0018b2107220004554401787160e1c0008abc802716440094011800600445b0400f9cbe0052000c0af002a0002006c00325450026001800f001a00240598b068013) (q (ReplayFast.packedGroup 1 0xc1c7838b001a00240078ac8800700040028003002e002a001c003001a397c5584005802a00140038016801b003c006834d0013004400990d7002e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33467 : (runProg 6 (evenMask 217) (s33467,get4 s33467 0) p33467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h100 h109 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33467 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7599,(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z4937,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),(R Z5687 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,Z7812,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z982 20),Z5215,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1894,Z5982,Z1894,Z1894⟩,⟨(R u20 Z2681 20),Z7026,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z369 71),Z4290,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5393 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z6382,Z2070,Z2070⟩,⟨(R u127 Z2868 127),Z7221,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4495 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),(R Z5543 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z6753,Z2269,Z2269⟩,⟨(R Z3121 u92 92),Z7397,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,Z7628,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R Z5729 u109 109),Z1744,Z1744⟩,⟨Z2605,Z6910,Z2605,Z2605⟩⟩,⟨⟨Z294,Z3866,Z7843,Z294⟩,⟨Z1051,(R Z5315 u100 100),Z1051,Z1051⟩,⟨Z1953,Z6054,Z1953,Z1953⟩,⟨Z2719,Z7062,Z2719,Z2719⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨Z1223,(R Z5435 u109 109),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z6474,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2916,Z7260,Z2916,Z2916⟩⟩,⟨⟨(R Z649 u109 109),(R Z4560 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1484,Z5601,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6799,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3321,Z7457,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7698,(R u1 Z41 1)⟩,⟨Z897,(R Z4995 u100 100),Z897,Z897⟩,⟨Z1790,Z5771,Z1790,Z1790⟩,⟨Z2644,Z6939,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5346,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6150,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2800 126),Z7119,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4372,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1274 121),Z5460,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6638,Z2204,Z2204⟩,⟨(R u121 Z2957 121),Z7282,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4614,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1582,(R Z5628 u109 109),Z1582,Z1582⟩,⟨Z2432,Z6818,Z2432,Z2432⟩,⟨Z3382,Z7489,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,Z7726,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5019,Z961,Z961⟩,⟨Z1825,(R Z5835 u109 109),Z1825,Z1825⟩,⟨Z2664,Z6984,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),Z5366,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z6238,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2849 u63 63),Z7173,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4451,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1346 28),(R Z5486 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2237,Z6710,Z2237,Z2237⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7326,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4684,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1612 28),(R Z5661 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2498,Z6862,Z2498,Z2498⟩,⟨Z3443,Z7552,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7607,(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z4942,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1701 65),(R Z5695 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3830,Z7823,Z267⟩,⟨(R u20 Z986 20),Z5245,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1903,Z6002,Z1903,Z1903⟩,⟨(R u20 Z2685 20),Z7032,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4302,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5401,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u100 100),Z6398,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2884,Z7231,Z2884,Z2884⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4504 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5579,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2275 76),Z6758,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3254 127),Z7428,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7637,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5748,Z1757,Z1757⟩,⟨Z2611,Z6916,Z2611,Z2611⟩⟩,⟨⟨Z298,Z3955,Z7851,Z298⟩,⟨Z1058,(R Z5319 u109 109),Z1058,Z1058⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R (R Z2744 u54 54) u61 61),Z7073,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z4344,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1230 u84 84),Z5441,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2160 u58 58),Z6530,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2925 u128 128),Z7265,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z653,Z4568,Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5609 u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6804,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3335,Z7464,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z7704,(R u65 Z62 65)⟩,⟨Z909,(R Z5000 u100 100),Z909,Z909⟩,⟨Z1808,Z5784,Z1808,Z1808⟩,⟨Z2648,Z6943,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6174,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z7124,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z486,Z4408,Z486,Z486⟩,⟨(R u121 Z1280 121),Z5466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6658,Z2216,Z2216⟩,⟨(R (R u121 Z2964 121) u125 125),Z7289,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4642 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),Z5634,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2444 127),Z6832,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3388,Z7496,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7777,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R Z5030 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z5854,Z1829,Z1829⟩,⟨Z2668,Z6988,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z4262,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5374 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨Z2854,Z7191,Z2854,Z2854⟩⟩,⟨⟨Z535,Z4464,Z535,Z535⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨Z2241,Z6718,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7336,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4699,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,(R Z5666 u100 100),Z1640,Z1640⟩,⟨(R Z2505 u128 128),Z6867,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3449,Z7559,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7615,(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z4946,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1712,(R Z5705 u100 100),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6897,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z272,Z3839,Z7828,Z272⟩,⟨(R u28 (R u20 Z990 20) 28),Z5270,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z1922 u109 109),Z6018,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2697,Z7045,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z4308,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),Z5413,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2082 u100 100),Z6426,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7241,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z620,Z4516,Z620,Z620⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z5589 u100 100),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u76 Z2287 76),Z6765,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7437,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7668,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4982,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z5759,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,Z6926,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,Z5325,Z1072,Z1072⟩,⟨(R Z1972 u110 110),Z6098,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2758,Z7077,Z2758,Z2758⟩⟩,⟨⟨Z472,Z4351,Z472,Z472⟩,⟨(R Z1234 u84 84),(R (R Z5446 u100 100) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2183 u110 110),Z6602,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2930 u128 128),Z7271,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z679,Z4580,Z679,Z679⟩,⟨Z1553,Z5614,Z1553,Z1553⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3355,Z7470,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7713,(R u65 Z66 65)⟩,⟨(R Z913 u84 84),Z5006,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u100 100),Z5805,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,Z6957,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4114,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5355 u100 100) u109 109),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6198,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2816 126),Z7151,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4430,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5473 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,Z6674,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7298,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),Z5641,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2461,Z6837,Z2461,Z2461⟩,⟨Z3415,Z7506,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3787,Z7793,(R Z163 u12 12)⟩,⟨(R u20 Z974 20),Z5045,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1833,Z5869,Z1833,Z1833⟩,⟨(R u20 Z2673 20),Z7009,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z361 71),Z4270,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5382 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z6342,Z2044,Z2044⟩,⟨Z2858,Z7197,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z576 76),(R Z4476 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨Z2245,Z6732,Z2245,Z2245⟩,⟨(R u121 Z3059 121),Z7364,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z772,Z4704,Z772,Z772⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5670 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6873,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,Z7580,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,Z7620,(R u65 Z21 65)⟩,⟨Z808,Z4955,Z808,Z808⟩,⟨Z1726,Z5714,Z1726,Z1726⟩,⟨Z2596,Z6901,Z2596,Z2596⟩⟩,⟨⟨Z290,Z3859,Z7836,Z290⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨Z1928,Z6038,Z1928,Z1928⟩,⟨(R (R Z2715 u84 84) u100 100),Z7052,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4324 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R Z5431 u100 100),Z1210,Z1210⟩,⟨(R u121 Z2112 121),Z6446,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2908,Z7247,Z2908,Z2908⟩⟩,⟨⟨Z628,Z4535,Z628,Z628⟩,⟨Z1447,(R Z5595 u100 100),Z1447,Z1447⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7453,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7676,(R u1 Z37 1)⟩,⟨(R u20 Z877 20),Z4989,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1773,(R Z5765 u109 109),Z1773,Z1773⟩,⟨Z2635,Z6934,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),(R Z4074 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,Z5342,Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z6118,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2767 u125 125),Z7101,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4358,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),Z5454,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4594,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1578 u63 63),Z5620,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2408,Z6814,Z2408,Z2408⟩,⟨Z3375,Z7479,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7719,(R u65 Z70 65)⟩,⟨Z917,Z5014,Z917,Z917⟩,⟨Z1821,(R Z5821 u109 109),Z1821,Z1821⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z333 71),Z4202,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),(R Z5360 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z6214,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z7158,Z2826,Z2826⟩⟩,⟨⟨Z519,Z4442,Z519,Z519⟩,⟨(R Z1339 u94 94),(R Z5481 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,Z6690,Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1598 127),(R Z5653 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2479 u64 64),Z6857,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3818,Z7802,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5200 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1837,Z5966,Z1837,Z1837⟩,⟨Z2677,Z7017,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),(R Z4282 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5387,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z6366,Z2055,Z2055⟩,⟨Z2863,Z7207,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z583 76),(R Z4488 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R Z5522 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,Z6742,Z2253,Z2253⟩,⟨(R (R Z3092 u58 58) u64 64),Z7379,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z784 u12 12),Z4921,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5678 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7601,(R u1 Z5 1)⟩,⟨Z794,Z4939,Z794,Z794⟩,⟨(R u65 Z1695 65),(R Z5689 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,Z7813,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z983 20),Z5220,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R u20 Z2682 20),Z7027,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4292,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5394 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z6386,Z2071,Z2071⟩,⟨(R u127 Z2869 127),Z7223,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4496 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z5544,Z1393,Z1393⟩,⟨Z2271,Z6755,Z2271,Z2271⟩,⟨(R (R Z3123 u92 92) u128 128),Z7405,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,Z7634,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z5730 u109 109),Z1746,Z1746⟩,⟨Z2607,Z6911,Z2607,Z2607⟩⟩,⟨⟨Z295,Z3868,Z7844,Z295⟩,⟨Z1053,Z5316,Z1053,Z1053⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨Z2735,Z7064,Z2735,Z2735⟩⟩,⟨⟨Z440,(R Z4338 u109 109),Z440,Z440⟩,⟨Z1224,Z5436,Z1224,Z1224⟩,⟨(R Z2131 u109 109),Z6486,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2917,Z7261,Z2917,Z2917⟩⟩,⟨⟨(R Z650 u109 109),Z4562,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1485,Z5603,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6800,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3322,Z7460,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z7699,(R u1 Z42 1)⟩,⟨Z899,(R Z4996 u100 100),Z899,Z899⟩,⟨Z1791,Z5772,Z1791,Z1791⟩,⟨Z2645,Z6940,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5347,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6154,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z7120,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z483,(R Z4392 u109 109),Z483,Z483⟩,⟨(R u121 Z1276 121),Z5462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6646,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7283,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,(R Z4624 u109 109),Z705,Z705⟩,⟨(R u127 Z1583 127),(R Z5630 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2433 127),Z6821,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7728,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),Z5022,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1826,Z5841,Z1826,Z1826⟩,⟨Z2665,Z6985,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z4254,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z5368,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6266,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),Z7176,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4458,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1347 28),Z5488,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,⟨(R u121 Z3046 121),Z7329,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5663 u100 100),Z1614,Z1614⟩,⟨(R (R Z2501 u110 110) u128 128),Z6863,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3445,Z7554,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7612,(R u1 Z13 1)⟩,⟨Z798,Z4943,Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6894,Z2576,Z2576⟩⟩,⟨⟨Z268,Z3833,Z7824,Z268⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5248 u100 100),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z1919 u109 109),Z6006,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u20 Z2686 20),Z7033,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5403,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u100 100),Z6414,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2888,Z7237,Z2888,Z2888⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4506 u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5584,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u76 Z2278 76),Z6761,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3255 127),Z7433,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7638,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4979 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5750,Z1758,Z1758⟩,⟨Z2612,Z6919,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z302 7),Z4058,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,Z5320,Z1064,Z1064⟩,⟨Z1966,Z6086,Z1966,Z1966⟩,⟨Z2746,Z7074,Z2746,Z2746⟩⟩,⟨⟨(R u76 Z467 76),Z4346,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1231 u84 84),(R Z5443 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2166,Z6574,Z2166,Z2166⟩,⟨(R Z2926 u128 128),Z7266,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z5610,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6805,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3351,Z7465,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7705,(R u65 Z63 65)⟩,⟨Z910,Z5002,Z910,Z910⟩,⟨(R Z1813 u100 100),Z5786,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2649,Z6945,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5352 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6178,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z7127,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z491,Z4416,Z491,Z491⟩,⟨Z1282,Z5467,Z1282,Z1282⟩,⟨Z2217,Z6662,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7291,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4644 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1588 127),Z5635,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2449 u109 109),Z6833,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,Z7778,(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5034 u109 109),Z969,Z969⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,⟨Z2669,Z6990,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z342 7),Z4264,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5375,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z6330,Z2035,Z2035⟩,⟨Z2855,Z7194,Z2855,Z2855⟩⟩,⟨⟨Z545,(R Z4469 u100 100),Z545,Z545⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨Z2242,Z6723,Z2242,Z2242⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7341,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4700,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5667 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6869,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3469,Z7562,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7616,(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z4950,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1717,(R Z5709 u109 109),Z1717,Z1717⟩,⟨(R (R Z2586 u54 54) u58 58),Z6898,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3840,Z7829,Z287⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R Z1923 u109 109),Z6022,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2703,Z7046,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5415,Z1197,Z1197⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,⟨(R (R Z2904 u54 54) u64 64),Z7242,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z621,Z4520,Z621,Z621⟩,⟨(R u28 Z1407 28),(R (R Z5590 u100 100) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2289 u100 100),Z6766,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7438,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7669,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4983 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),(R Z5761 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z6927,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z4068,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z5336,Z1073,Z1073⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨Z2761,Z7081,Z2761,Z2761⟩⟩,⟨⟨Z473,Z4352,Z473,Z473⟩,⟨Z1235,(R Z5447 u100 100),Z1235,Z1235⟩,⟨(R Z2185 u110 110),Z6606,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7272,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨Z1564,Z5615,Z1564,Z1564⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,⟨Z3359,Z7471,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7714,(R u65 Z67 65)⟩,⟨(R Z914 u84 84),Z5008,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1817,(R Z5817 u109 109),Z1817,Z1817⟩,⟨Z2657,Z6965,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z4116,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,(R Z5356 u100 100),Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z6202,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2818 126),Z7153,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4434,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨Z2223,Z6678,Z2223,Z2223⟩,⟨Z3018,Z7299,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),Z4655,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),Z5645,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,Z6838,Z2463,Z2463⟩,⟨Z3422,Z7510,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3803,Z7798,(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5052,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨Z2674,Z7011,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z4274,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨(R u127 Z2859 127),Z7198,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4478 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1385,Z5504,Z1385,Z1385⟩,⟨Z2247,Z6733,Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z7373,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4716,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5673 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6874,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3473,Z7581,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,Z7621,(R u65 Z22 65)⟩,⟨Z811,Z4956,Z811,Z811⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨Z2598,Z6902,Z2598,Z2598⟩⟩,⟨⟨Z291,Z3861,Z7838,Z291⟩,⟨Z1046,Z5308,Z1046,Z1046⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R (R Z2716 u84 84) u100 100),Z7055,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z428 65),Z4326,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5432,Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2910,Z7257,Z2910,Z2910⟩⟩,⟨⟨Z631,Z4548,Z631,Z631⟩,⟨Z1461,(R Z5596 u100 100),Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z6793,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3318,Z7454,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7681,(R u1 Z38 1)⟩,⟨(R u20 Z879 20),(R Z4991 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1777,(R Z5766 u109 109),Z1777,Z1777⟩,⟨Z2640,Z6935,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),(R Z4076 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5343,Z1077,Z1077⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z7107,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4360,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),(R Z5456 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6626,Z2194,Z2194⟩,⟨(R u121 Z2953 121),Z7277,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4595,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1579 u63 63),Z5623,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z6815,Z2423,Z2423⟩,⟨Z3376,Z7480,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,Z7720,(R u65 Z71 65)⟩,⟨(R u20 Z926 20),Z5015,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1822,(R Z5826 u109 109),Z1822,Z1822⟩,⟨Z2661,Z6980,Z2661,Z2661⟩⟩,⟨⟨Z334,Z4214,Z334,Z334⟩,⟨(R Z1124 u94 94),(R Z5361 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2829,Z7165,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z520 76),Z4446,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5482 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2232,Z6694,Z2232,Z2232⟩,⟨(R u57 Z3032 57),Z7303,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4668,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,(R (R Z5655 u100 100) u109 109),Z1600,Z1600⟩,⟨Z2485,Z6858,Z2485,Z2485⟩,⟨Z3428,Z7539,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3821,Z7808,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5206,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1838,Z5970,Z1838,Z1838⟩,⟨Z2678,Z7018,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5388,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z6370,Z2058,Z2058⟩,⟨Z2864,Z7209,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z585 76),(R Z4490 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),Z5532,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z6750,Z2254,Z2254⟩,⟨Z3105,Z7382,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z785 76),Z4926,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),(R (R Z5680 u100 100) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7605,(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R Z4940 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1698 65),(R Z5691 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6890,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,Z7814,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5237,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1898,Z5994,Z1898,Z1898⟩,⟨Z2683,Z7028,Z2683,Z2683⟩⟩,⟨⟨Z386,Z4294,Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5395 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z6390,Z2072,Z2072⟩,⟨Z2874,Z7226,Z2874,Z2874⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4500 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R Z5559 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u76 Z2272 76),Z6756,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3204 126),Z7417,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7635,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4962,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨Z2608,Z6912,Z2608,Z2608⟩⟩,⟨⟨Z296,Z3875,Z7845,Z296⟩,⟨Z1054,Z5317,Z1054,Z1054⟩,⟨Z1957,Z6074,Z1957,Z1957⟩,⟨(R (R Z2741 u54 54) u61 61),Z7069,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4340 u109 109),Z459,Z459⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨Z2920,Z7262,Z2920,Z2920⟩⟩,⟨⟨(R Z651 u109 109),Z4564,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1487,Z5606,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6801,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3326,Z7461,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7700,(R u1 Z43 1)⟩,⟨Z907,(R Z4997 u100 100),Z907,Z907⟩,⟨Z1803,Z5777,Z1803,Z1803⟩,⟨Z2646,Z6941,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),Z4088,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5348,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6162,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z7121,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z484,Z4396,Z484,Z484⟩,⟨(R u121 Z1277 121),Z5464,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6650,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7284,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4628 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z5632,Z1584,Z1584⟩,⟨(R u127 Z2435 127),Z6823,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7729,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z5027,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,Z5848,Z1827,Z1827⟩,⟨Z2666,Z6986,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z339 7),Z4256,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5371,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨Z2852,Z7182,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z529 76),Z4460,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1349 28),Z5490,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2239,Z6715,Z2239,Z2239⟩,⟨(R u121 Z3047 121),Z7330,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4695,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1623 28),(R (R Z5664 u100 100) u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6864,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3446,Z7555,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z7613,(R u1 Z14 1)⟩,⟨Z799,(R Z4944 u109 109),Z799,Z799⟩,⟨(R u65 Z1704 65),(R Z5699 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6895,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3835,Z7825,Z269⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5260 u109 109),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1920,Z6010,Z1920,Z1920⟩,⟨Z2693,Z7037,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z6418,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2897,Z7239,Z2897,Z2897⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨(R u28 Z1401 28),(R Z5587 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2281 76),Z6763,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3256 127),Z7435,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7639,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4980,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),Z5754,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z4060,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,Z5321,Z1067,Z1067⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨Z2755,Z7075,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z469 76),Z4348,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1232,(R Z5444 u100 100),Z1232,Z1232⟩,⟨Z2171,Z6586,Z2171,Z2171⟩,⟨(R Z2928 u128 128),Z7267,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5612,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6806,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3352,Z7467,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7707,(R u65 Z64 65)⟩,⟨(R Z911 u84 84),(R Z5004 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5794 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z6947,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1106,(R Z5353 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6182,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),Z7139,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z493,(R Z4422 u100 100),Z493,Z493⟩,⟨Z1288,Z5469,Z1288,Z1288⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7294,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1589 127),Z5636,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,⟨Z3412,Z7499,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z7782,Z141⟩,⟨(R u28 (R u20 Z972 20) 28),Z5038,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1831,Z5858,Z1831,Z1831⟩,⟨(R u20 Z2670 20),Z6991,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4266 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5376,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z6334,Z2041,Z2041⟩,⟨(R u127 Z2856 127),Z7195,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4472 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1379,Z5496,Z1379,Z1379⟩,⟨Z2243,Z6725,Z2243,Z2243⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7346,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z754,Z4702,Z754,Z754⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5668 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,⟨Z3470,Z7567,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7618,(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z4953,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨Z2587,Z6899,Z2587,Z2587⟩⟩,⟨⟨Z288,Z3854,Z7831,Z288⟩,⟨Z1025,(R Z5285 u109 109),Z1025,Z1025⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R Z2713 u100 100),Z7047,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1200 20),Z5427,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2086 57),Z6434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2905,Z7243,Z2905,Z2905⟩⟩,⟨⟨Z623,(R Z4524 u109 109),Z623,Z623⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5591 u100 100),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u46 Z2297 46),Z6773,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7440,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7672,Z35⟩,⟨Z864,Z4984,Z864,Z864⟩,⟨Z1763,(R Z5762 u109 109),Z1763,Z1763⟩,⟨Z2629,Z6928,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z312 7),Z4070,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1074,(R Z5340 u100 100),Z1074,Z1074⟩,⟨(R Z1974 u110 110),Z6110,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2764,Z7089,Z2764,Z2764⟩⟩,⟨⟨Z476,Z4354,Z476,Z476⟩,⟨(R u57 Z1239 57),(R Z5451 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),Z6610,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2949 121),Z7273,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z683,Z4584,Z683,Z683⟩,⟨Z1574,(R Z5617 u109 109),Z1574,Z1574⟩,⟨Z2403,Z6812,Z2403,Z2403⟩,⟨Z3372,Z7473,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7717,(R u65 Z68 65)⟩,⟨Z915,Z5010,Z915,Z915⟩,⟨Z1819,(R Z5819 u109 109),Z1819,Z1819⟩,⟨Z2658,Z6971,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z4192,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R Z5357 u100 100),Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z6206,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2821,Z7154,Z2821,Z2821⟩⟩,⟨⟨(R Z517 u12 12),(R Z4438 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5476,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z7300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4658,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z5648,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u46 Z2469 46),Z6850,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3424,Z7516,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3806,Z7799,Z194⟩,⟨(R u20 Z976 20),Z5054,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨(R u20 Z2675 20),Z7012,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5384,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,⟨(R u127 Z2860 127),Z7201,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4484 u100 100) u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1386,Z5506,Z1386,Z1386⟩,⟨Z2248,Z6740,Z2248,Z2248⟩,⟨Z3071,Z7377,Z3071,Z3071⟩⟩,⟨⟨(R Z780 u12 12),Z4723,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,(R Z5674 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6876,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,Z7622,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4957,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5725 u109 109),Z1735,Z1735⟩,⟨Z2599,Z6906,Z2599,Z2599⟩⟩,⟨⟨Z292,Z3862,Z7839,Z292⟩,⟨Z1047,Z5310,Z1047,Z1047⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R (R Z2717 u84 84) u100 100),Z7056,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z430 65),Z4330,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z5433,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z6466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2911,Z7258,Z2911,Z2911⟩⟩,⟨⟨Z646,Z4554,Z646,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),Z5598,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6794,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3319,Z7455,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7683,(R u1 Z39 1)⟩,⟨Z882,(R Z4992 u100 100),Z882,Z882⟩,⟨Z1787,Z5768,Z1787,Z1787⟩,⟨Z2642,Z6937,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),Z4080,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5344 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6142,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z7111,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z480 76),Z4362,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),Z5457,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z6630,Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4603,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1580,(R Z5625 u109 109),Z1580,Z1580⟩,⟨(R Z2425 u63 63),Z6816,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3378,Z7482,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,Z7722,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5017,Z943,Z943⟩,⟨Z1823,(R Z5830 u109 109),Z1823,Z1823⟩,⟨Z2662,Z6981,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z335 7),Z4220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z5363,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z6226,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2846 u63 63),Z7166,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4448,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5484 u109 109),Z1341,Z1341⟩,⟨Z2233,Z6698,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z7314,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z5656 u100 100),Z1606,Z1606⟩,⟨Z2487,Z6859,Z2487,Z2487⟩,⟨Z3430,Z7547,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,Z7810,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z980 20),Z5211,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u20 Z2679 20),Z7021,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z367 71),Z4286,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5390 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z6374,Z2059,Z2059⟩,⟨(R u127 Z2865 127),Z7210,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4492 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),Z5538,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2256,Z6751,Z2256,Z2256⟩,⟨(R (R Z3119 u92 92) u128 128),Z7383,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z788,(R Z4929 u109 109),Z788,Z788⟩,⟨(R u65 Z1689 65),(R (R Z5681 u100 100) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6886,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z7587,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7606,(R u1 Z7 1)⟩,⟨(R u76 Z796 76),Z4941,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),(R Z5693 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6892,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3829,Z7818,Z247⟩,⟨(R u28 (R u20 Z985 20) 28),Z5240,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1900,Z5998,Z1900,Z1900⟩,⟨(R u20 Z2684 20),Z7030,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z387,Z4295,Z387,Z387⟩,⟨(R u71 Z1172 71),Z5397,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,Z6394,Z2076,Z2076⟩,⟨Z2878,Z7227,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4501 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5562 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2274,Z6757,Z2274,Z2274⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7423,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7636,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨Z2610,Z6913,Z2610,Z2610⟩⟩,⟨⟨Z297,Z3881,Z7847,Z297⟩,⟨Z1056,Z5318,Z1056,Z1056⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R (R Z2743 u54 54) u61 61),Z7070,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),Z4342,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1229 u84 84),Z5439,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u46 Z2154 46),Z6526,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2923,Z7264,Z2923,Z2923⟩⟩,⟨⟨Z652,Z4566,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z5608,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6803,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3328,Z7463,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,Z7701,(R u1 Z45 1)⟩,⟨Z908,(R Z4998 u100 100),Z908,Z908⟩,⟨Z1805,Z5781,Z1805,Z1805⟩,⟨Z2647,Z6942,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z324 71),(R Z4092 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5349,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6170,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z7123,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z485,Z4403,Z485,Z485⟩,⟨(R u121 Z1279 121),(R Z5465 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6654,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7286,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4631 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z5633,Z1585,Z1585⟩,⟨(R u127 Z2437 127),Z6831,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3386,Z7495,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R Z5029 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1828,Z5850,Z1828,Z1828⟩,⟨Z2667,Z6987,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z4260,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5373,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z6318,Z2031,Z2031⟩,⟨(R u127 Z2853 127),Z7185,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z531,Z4462,Z531,Z531⟩,⟨Z1355,Z5491,Z1355,Z1355⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨(R u121 Z3048 121),Z7332,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4698,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5665 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6865,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3447,Z7556,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7614,(R u1 Z15 1)⟩,⟨Z800,Z4945,Z800,Z800⟩,⟨Z1706,(R Z5700 u100 100),Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),Z6896,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3837,Z7826,Z270⟩,⟨(R u20 Z989 20),(R Z5269 u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1921 u109 109),Z6014,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2694,Z7042,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),Z5406,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2081 u100 100),Z6422,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7240,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z609,Z4514,Z609,Z609⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5588 u100 100),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u76 Z2284 76),Z6764,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 Z3257 127),Z7436,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7641,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4981,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),Z5755,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,Z6923,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),Z4062,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,Z5324,Z1070,Z1070⟩,⟨(R Z1971 u110 110),Z6094,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2757,Z7076,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z470 76),Z4350,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1233 u84 84),(R Z5445 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨(R Z2929 u128 128),Z7268,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z663,Z4578,Z663,Z663⟩,⟨(R Z1499 u125 125),Z5613,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6807,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3353,Z7469,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7708,(R u65 Z65 65)⟩,⟨(R Z912 u84 84),Z5005,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1815 u100 100),Z5800,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z6953,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4108,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1109,(R Z5354 u100 100),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6190,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),Z7145,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z506,(R Z4424 u100 100),Z506,Z506⟩,⟨(R u28 Z1302 28),Z5471,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z6670,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7295,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4652,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5640,Z1591,Z1591⟩,⟨Z2459,Z6835,Z2459,Z2459⟩,⟨Z3413,Z7500,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3783,Z7790,(R u20 Z160 20)⟩,⟨(R u20 Z973 20),Z5040,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1832,Z5860,Z1832,Z1832⟩,⟨Z2671,Z7003,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),(R Z4268 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,Z6338,Z2042,Z2042⟩,⟨Z2857,Z7196,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z574 76),(R Z4474 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1381,Z5497,Z1381,Z1381⟩,⟨Z2244,Z6726,Z2244,Z2244⟩,⟨(R u121 Z3058 121),Z7347,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5669 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6872,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,Z7572,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,Z7619,(R u65 Z20 65)⟩,⟨Z804,(R Z4954 u100 100),Z804,Z804⟩,⟨Z1724,Z5713,Z1724,Z1724⟩,⟨Z2590,Z6900,Z2590,Z2590⟩⟩,⟨⟨Z289,Z3858,Z7833,Z289⟩,⟨Z1032,(R Z5290 u109 109),Z1032,Z1032⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨(R Z2714 u84 84),Z7048,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z5429,Z1206,Z1206⟩,⟨(R u57 Z2095 57),Z6442,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,Z7244,Z2907,Z2907⟩⟩,⟨⟨Z625,Z4528,Z625,Z625⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5592 u100 100),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u46 Z2304 46),Z6780,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7443,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7673,(R u1 Z36 1)⟩,⟨(R u20 Z875 20),Z4988,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1764 u100 100),(R Z5764 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,Z6933,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,Z5341,Z1075,Z1075⟩,⟨(R Z1975 u110 110),Z6114,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2766 u125 125),Z7100,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4356,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R Z5452 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z6614,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2951 121),Z7274,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z689,(R Z4592 u109 109),Z689,Z689⟩,⟨(R Z1577 u63 63),Z5618,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,Z6813,Z2406,Z2406⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7718,(R u65 Z69 65)⟩,⟨(R Z916 u84 84),(R Z5013 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1820,(R Z5820 u109 109),Z1820,Z1820⟩,⟨Z2659,Z6975,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),Z4194,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z5358 u100 100),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6210,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,Z7157,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u12 12),Z4441,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5479,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2226,Z6686,Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z7301,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4662,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),Z5650,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,⟨Z3425,Z7520,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,Z7801,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z977 20),Z5195,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1836,Z5962,Z1836,Z1836⟩,⟨(R u20 Z2676 20),Z7015,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z364 71),Z4280,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5385,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z6358,Z2053,Z2053⟩,⟨(R u127 Z2862 127),Z7202,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4486 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1387,Z5519,Z1387,Z1387⟩,⟨Z2250,Z6741,Z2250,Z2250⟩,⟨(R u28 Z3091 28),Z7378,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z783 u12 12),Z4724,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5675 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6879,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3611,Z7624,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4958 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5726 u109 109),Z1743,Z1743⟩,⟨Z2602,Z6909,Z2602,Z2602⟩⟩,⟨⟨Z293,Z3863,Z7842,Z293⟩,⟨Z1049,Z5314,Z1049,Z1049⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R (R Z2718 u84 84) u100 100),Z7059,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5434,Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z6470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2914,Z7259,Z2914,Z2914⟩⟩,⟨⟨(R Z647 u109 109),(R Z4558 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5600 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6795,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3320,Z7456,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7684,(R u1 Z40 1)⟩,⟨Z895,(R (R Z4994 u100 100) u109 109),Z895,Z895⟩,⟨Z1788,Z5770,Z1788,Z1788⟩,⟨Z2643,Z6938,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5345,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6146,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z7117,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4364,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),Z5458,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6634,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z7280,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4608,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1581,(R Z5626 u109 109),Z1581,Z1581⟩,⟨(R Z2426 u63 63),Z6817,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3380,Z7485,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z7723,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5018,Z958,Z958⟩,⟨Z1824,(R Z5833 u109 109),Z1824,Z1824⟩,⟨Z2663,Z6983,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),(R Z5365 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),Z6234,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z7169,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z523 76),Z4450,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1343 28),(R Z5485 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2236,Z6702,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z7320,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4682,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1611 28),(R Z5660 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2489,Z6861,Z2489,Z2489⟩,⟨Z3441,Z7550,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,Z7811,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5214 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨Z2680,Z7022,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z4288,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5391 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z6378,Z2064,Z2064⟩,⟨(R u127 Z2866 127),Z7220,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4494 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),Z5540,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2259,Z6752,Z2259,Z2259⟩,⟨(R (R Z3120 u92 92) u128 128),Z7388,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z790 76),Z4931,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),(R (R Z5685 u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7598,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33467 ok33467)
