import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 85835946946058649289785356) (lf 98966515908636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 747680009770287126) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 8781388854094412939290) (lf 6510321741) (lf 6510321741))) (node (node (lf 106507) (lf 3342681) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 1008918473160097832) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 6494001586253917896712) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 7969786164642314584102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 10200743947) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 12080431156) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 8781650096957661364312) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 100615985504407) (lf 117655261069323) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 15033221216) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7010528441314304147476) (lf 1761367) (lf 1761367)) (lf 1153061708850118846))) (node (node (node (lf 1138823) (lf 3522869) (lf 1138823) (lf 1138823)) (node (lf 4228128799) (lf 954848889755303964) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 999907976779907142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 8781415875692177211418) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293049477) (lf 3539301) (lf 95118293049477) (lf 95118293049477)) (node (lf 98967590576290) (lf 128649974825000) (lf 98967590576290) (lf 98967590576290)) (node (lf 1777863) (lf 7305703361494888349704) (lf 1777863) (lf 1777863)) (node (lf 131407411962059) (lf 7969903258232626429990) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013707411) (lf 9328951336) (lf 12013707411) (lf 12013707411)) (node (lf 130303739125925) (lf 102266795671606) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 7010528436916257636364) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 48930482233367) (lf 1143997876691861528) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557072917) (lf 9371900864724097204300) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 7231844335302459260950) (lf 119311441649815) (lf 119311441649815)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 14966579351) (lf 1053936877918584872) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 7010510433512864399392) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (node (lf 95668720124038) (lf 11543543852) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893214411) (lf 8781650052977196253192) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 8781559999676346351658) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 100063075139638) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 7453376395475658784780) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730988573316399126) (lf 116555078467668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 7231889371298733047830) (lf 48934106603545) (lf 48934106603545)) (lf 3326229))) (node (node (node (lf 319495) (lf 3539277) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 918836583665713192) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8191029983444245594120) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 6494001601647080685604) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 1053936877919043628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 5682272791614206427148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324303) (lf 8781541996272953114686) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822122132367603810436) (lf 917511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 13691125836) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 7010438369321756573716) (lf 1728659) (lf 1728659)) (lf 761917)) (node (node (lf 10404098780955983101962) (lf 1053925883205468184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 171527438237720) (lf 1053965465221382240) (lf 171527438237720) (lf 171527438237720)) (node (lf 14564368537) (lf 7674737329858134196246) (lf 14564368537) (lf 14564368537)) (lf 3440925)))) (node (node (node (node (lf 155659) (lf 3375405) (lf 155659) (lf 155659)) (node (lf 88521223397525) (lf 112160655638556) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816283967642) (lf 936833392740794394) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241755165) (lf 7453232287984164061210) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 15235113123) (lf 963886874261880872) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 7453232278088559411208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 7305766428382346068006) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 918820090991050763) (lf 11879587985) (lf 11879587985)) (node (lf 33538124898341) (lf 7822338320538517733428) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 6125039685380314759180) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 118209782210711) (lf 1053965465221333003) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 835684) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 7969930269934786052116) (lf 48934106488855) (lf 48934106488855)) (lf 2105569))) (node (node (node (lf 1335435) (lf 3277113) (lf 1335435) (lf 1335435)) (node (lf 6375596059) (lf 1008892085149630492) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 999913474338046032) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 7674701303260138422298) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1368103) (lf 1144042956669141032) (lf 1368103) (lf 1368103)) (node (lf 1712325) (lf 8191147077034557440008) (lf 1712325) (lf 1712325)) (node (lf 1071986469458690250) (lf 8191327237512327004198) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161207443) (lf 9060614184) (lf 14161207443) (lf 14161207443)) (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 7969759128750899150860) (lf 16040845519) (lf 16040845519)) (lf 958549)) (node (node (lf 18143619751945) (lf 98966247473176) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148162708) (lf 1008918474234003532) (lf 12148162708) (lf 12148162708)) (node (lf 135804653068487) (lf 8191075027137100775446) (lf 135804653068487) (lf 135804653068487)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 53328528793625) (lf 1008905279020367912) (lf 53328528793625) (lf 53328528793625)) (node (lf 5570617411) (lf 5682272789415183171592) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 7453250305681208459296) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187975) (lf 3539313) (lf 1187975) (lf 1187975)) (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 6051198665889813790732) (lf 13893198019) (lf 13893198019)) (node (lf 15906726093) (lf 7969849220534656024624) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283283) (lf 1053944574500093963) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8781541968785162420236) (lf 1728595) (lf 1728595)) (lf 17249001689)) (node (node (lf 119307280507017) (lf 128653061865496) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 116555749572692) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054346960920) (lf 7231916392896497319958) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505688) (lf 1144016568389681192) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11953940565911115702338) (lf 7453178234893030866952) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913040483) (lf 7674638258362913259556) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 9371999926323713490988) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871749) (lf 7231799293808627335180) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 8191291221909447508030) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230220957885309060) (lf 17046757502) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 14227898452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51133264076821) (lf 7969669061156398088212) (lf 51133264076821) (lf 51133264076821)) (lf 2089087)) (node (node (lf 10671595675) (lf 10469310492) (lf 10671595675) (lf 10671595675)) (node (lf 1531963) (lf 9371999954911015813216) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 8781559988681230073878) (lf 15101272217) (lf 15101272217)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 720662262378037388) (lf 10469802012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 792724802137096230) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701903) (lf 8781397861293667696666) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 1144030862041055272) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430101703) (lf 8781397851398063046664) (lf 14430101703) (lf 14430101703)) (node (lf 109412288176133265261609034) (lf 7305793449980110340134) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1204243) (lf 327691) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 954862084565925940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 8781370831999322030092) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 7896026205551489900678) (lf 1144042956669141003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 15704342630) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 6272586621870053474326) (lf 52232641372183) (lf 52232641372183)) (lf 3252619))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 10805829787) (lf 9371954881531346681884) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 5460866824533992112136) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587343) (lf 7674737332057157451802) (lf 17114587343) (lf 17114587343))) (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 7896017206044386557996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777873) (lf 8781505937789120135176) (lf 1777873) (lf 1777873)) (node (lf 1071985919098699946) (lf 7969849217236121141290) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1220629) (lf 918828887084204043) (lf 1220629) (lf 1220629)) (node (lf 1062944631225090188) (lf 12214730806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 8191147079233580695564) (lf 62128917192721) (lf 62128917192721)) (lf 8523800663)) (node (node (lf 48929945329673) (lf 8264961083723387158552) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691405351) (lf 112157703045196) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061571270) (lf 7010510428015306260502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 87046200935750735069642768) (lf 1144013269854748712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 6272568599774962565128) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 7969849211738563002400) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 26940786663433) (lf 7896161321232462676012) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 7010429357724455305228) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8781560002974881234992) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 15033171979) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040468655) (lf 12483084346) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8781559983183671934988) (lf 14430150867) (lf 14430150867)) (lf 1040507)) (node (node (lf 720660063086346376) (lf 918817893713018904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 1144030862041284692) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 8191147084731138834454) (lf 15101272279) (lf 15101272279)) (lf 3522841))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 7674566185375712411656) (lf 14295802051) (lf 14295802051)) (node (lf 15772442787) (lf 7969930278730879074340) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 102816082649251) (lf 819754095744565300) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 8781325796003048243212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696787118) (lf 7674737355146901635140) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84022336846697872777953286) (lf 963882476215304203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 139652204838996) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632852) (lf 7010456383720266088468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902398014)) (node (node (lf 12550660251) (lf 85768618180636) (lf 12550660251) (lf 12550660251)) (node (lf 34638576050203) (lf 1144042956669141092) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966939803) (lf 8191327228716233981974) (lf 14966939803) (lf 14966939803)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 1138821) (lf 1138821)) (node (lf 87971467526284) (lf 139648446742556) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 972881980969123902) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 7453250302382673575962) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88255274414891845003001860) (lf 123152013983784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277897) (lf 7969759126551875895304) (lf 13356277897) (lf 13356277897)) (node (lf 131407546245347) (lf 8781532975879558823974) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5570224147) (lf 116557292929064) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292645) (lf 1053941275965554740) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 7231871351402665394188) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 1677910037) (lf 837753097467265048) (lf 1677910037) (lf 1677910037)) (node (lf 3557187621) (lf 139653681234026) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 7674539171474529533974) (lf 119311441748167) (lf 119311441748167)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196298398) (lf 7453115184498247565320) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 8191291202118238208026) (lf 1843297) (lf 1843297))) (node (node (lf 385035) (lf 3285391) (lf 385035) (lf 385035)) (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 7969930263337716285448) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 7453367404769078444074) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801187861) (lf 12080701492) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 954863184077553718) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 7969849200743446724620) (lf 14027448525) (lf 14027448525)) (lf 7986667575)) (node (node (lf 5972959257) (lf 819738702581776408) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 1008922871475208276) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 7674593214670058078230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954589) (lf 1008906378532012072) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 7305586267904576503816) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 7969885240535582031904) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 2751766537) (lf 1008900881242652716) (lf 2751766537) (lf 2751766537)) (node (lf 51132727140421) (lf 7674512144379207122956) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856897071) (lf 7969876249829001691198) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 1106022) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226791) (lf 116561923440716) (lf 12819226791) (lf 12819226791)) (node (lf 1761491) (lf 8781623033578455236620) (lf 1761491) (lf 1761491)) (lf 1007677)) (node (node (lf 972865490711134344) (lf 954846691403137048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691421721) (lf 1053959968065929302) (lf 3691421721) (lf 3691421721)) (node (lf 15101272277) (lf 8191210135125922136086) (lf 15101272277) (lf 15101272277)) (lf 3277083))) (node (node (node (lf 9740061028098951421958) (lf 3408215) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11208532131) (lf 917544) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 6493992579054663139336) (lf 14295801989) (lf 14295801989)) (node (lf 13134604253569890156580) (lf 7010555472807673069606) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5436219409) (lf 9060024331) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 116560312827956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936861435992506508) (lf 6493947545257412608012) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722499121) (lf 8191327255104513048646) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546408279781031942) (lf 117654455762955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 128657222615126) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708308) (lf 7010483405318030360596) (lf 118761551708308) (lf 118761551708308)) (lf 140204310388959)) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 666609718516678668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14899822746) (lf 6125039693076896153626) (lf 14899822746) (lf 14899822746)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 85837127663781805736280084) (lf 810733701544968220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466155454634) (lf 855766400424722454) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321693) (lf 6272640667264605274138) (lf 6510321693) (lf 6510321693))) (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 12013854883) (lf 112156897542184) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 7010510420318724866056) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427854647335) (lf 8191147093527231856678) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715081) (lf 954846689523597323) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 128654940913716) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7969687071156861091852) (lf 5436465227) (lf 5436465227)) (lf 958563)) (node (node (lf 118208171548823) (lf 1144031962157006934) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 128657893703776) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 7453250299084138692628) (lf 48934106587207) (lf 48934106587207)) (lf 1153061708849987774))) (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 6375612447) (lf 954848890426392604) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070832541742) (lf 1071965570817966150) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114603743) (lf 7453277323980437848090) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093893) (lf 3359079) (lf 112710479093893) (lf 112710479093893)) (node (lf 94569074278532) (lf 7517028392) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564253833) (lf 7453277314084833198088) (lf 14564253833) (lf 14564253833)) (node (lf 131407411962027) (lf 8781559997477323096102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161191059) (lf 9060532264) (lf 14161191059) (lf 14161191059)) (node (lf 130303739125901) (lf 8633913996089433210934) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 7231889365801174908940) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 1677910025) (lf 6715389545532692463640) (lf 1677910025) (lf 1677910025)) (node (lf 93091568025196665124454420) (lf 1008918473428697164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631495) (lf 7305631311597431685142) (lf 122609976631495) (lf 122609976631495)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 14966841503) (lf 819754091852234792) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 7010429355525432049672) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 7674593220167616217120) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (node (lf 100066766635142) (lf 11543560236) (lf 100066766635142) (lf 100066766635142)) (node (lf 13758980291) (lf 5534689831825006821388) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 8781587021274110623786) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108257235091) (lf 12214255627) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 100063075156022) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 7674737324360576057356) (lf 123709085556881) (lf 123709085556881)) (lf 17114783927)) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841255) (lf 1053958868151599188) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 7305676347593705472022) (lf 53332287348761) (lf 53332287348761)) (lf 3162391))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 123705863905425) (lf 954865381221548072) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042021443) (lf 8781325793804024987656) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564843680) (lf 7674593222366639472676) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7600842271574581133446) (lf 3441021) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 94565517000748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 6124994649384040972300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291535) (lf 7969903271426765963326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957885309074) (lf 1106032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672361) (lf 139651667968076) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 7231799298206673846292) (lf 1744981) (lf 1744981)) (lf 14020074998952721350716)) (node (node (lf 10404224882845128286218) (lf 1143997876692451352) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1405152774043533336) (lf 123152819339360) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14564368537) (lf 7969885235038023893014) (lf 14564368537) (lf 14564368537)) (lf 3473693)))) (node (node (node (node (lf 286731) (lf 3440941) (lf 286731) (lf 286731)) (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 936836691275677728) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 7674593216869081333786) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 8338730055520019054755) (lf 1008922871206674472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 7674593206973476683784) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930564976683) (lf 7969849215037097885734) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027071633) (lf 1053928081825431563) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 954862083760619572) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7010483400919983849484) (lf 5302214727) (lf 5302214727)) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 128649974808587) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 15704342628) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 8191327227616722354196) (lf 52232641470535) (lf 52232641470535)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 4228112407) (lf 1008892085283848220) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1071971068376105040) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967038159) (lf 7969849208440028119066) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3359083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56627600613411) (lf 139646433361960) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027366537) (lf 8781442887394336833544) (lf 14027366537) (lf 14027366537)) (node (lf 1071986469458690218) (lf 8781623047872106397734) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013756563) (lf 139647037456424) (lf 12013756563) (lf 12013756563)) (node (lf 792728653582860428) (lf 123157516910646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8191120057635816423436) (lf 1712209) (lf 1712209)) (lf 958517)) (node (node (lf 2214797333) (lf 100065759117336) (lf 2214797333) (lf 2214797333)) (node (lf 99517749035156) (lf 9371954907919625748556) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976533143) (lf 6125057705276382412822) (lf 122609976533143) (lf 122609976533143)) (lf 3260685))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777241) (lf 98962757812264) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644359235) (lf 5903633718300100444168) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 7010555469509138186272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (node (lf 2751782949) (lf 918828888695078956) (lf 2751782949) (lf 2751782949)) (node (lf 15772278987) (lf 6124985642184786214924) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 8191237171017337569328) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657349) (lf 13690830859) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702699) (lf 117660227125306) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7674755338759085572108) (lf 5839167571) (lf 5839167571)) (lf 2023641)) (node (node (lf 88520954912905) (lf 10201464856) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968320663) (lf 1144030862041202772) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 7305703369191469744150) (lf 14564384981) (lf 14564384981)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 1008894837821505680) (lf 13690830888) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953868503918561476612) (lf 7969687068957837836296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 7969786163542802956324) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7305586270103599759372) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663182) (lf 8191327250706466537534) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1237015) (lf 17046683659) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795094032) (lf 14227914836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 6051225691885624573972) (lf 48933972254741) (lf 48933972254741)) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 918820090991149084) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064422427) (lf 1144037459111051360) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777817) (lf 7969930271034297679894) (lf 1777817) (lf 1777817)) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 87971467575444) (lf 10469818396) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094074925) (lf 882796794684669990) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701855) (lf 6494019610548032061466) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 42333143932933) (lf 3514795) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528894308389) (lf 117654455762984) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 6494019600652427411464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 109412288176133265261609002) (lf 7674728331454972461094) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1543675923) (lf 1138728) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651596) (lf 9371900851529957670964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 7453223273088327909388) (lf 7449731143) (lf 7449731143)) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 139646433361931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6863008549520194945170) (lf 917606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 7010456384819777716246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829783) (lf 1053928082228723740) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 5682227753418909384712) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 8191246166121964421146) (lf 17114587295) (lf 17114587295))) (node (node (lf 385041) (lf 3506539) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 8264952087519248678956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712265) (lf 7674737322161552801800) (lf 1712265) (lf 1712265)) (node (lf 1941613) (lf 8191210146121038413866) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 1008900880973791243) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693858444) (lf 139650191573046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 7305766414088694906892) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8523800631)) (node (node (lf 5972893717) (lf 819738701776470040) (lf 5972893717) (lf 5972893717)) (node (lf 3691405335) (lf 1053954470507790412) (lf 3691405335) (lf 3691405335)) (node (lf 8191327264458147414166) (lf 7231871356900223533078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 10625756950164884652048) (lf 12214255656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 6493929528659879837704) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 8191210140623480274976) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433739) (lf 3539315) (lf 1433739) (lf 1433739)) (node (lf 2751782921) (lf 8265096202707324796972) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 7231790286609372577804) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 7969930285327948841008) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235077) (lf 1106020) (lf 117108257235077) (lf 117108257235077)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 7969930265536739541004) (lf 1745107) (lf 1745107)) (lf 1007723)) (node (node (lf 7969714099905612644488) (lf 8633995044390051610648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107986125593821334) (lf 117654590095446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777879) (lf 7231979443291280621590) (lf 1777879) (lf 1777879)) (lf 3162395))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 819240) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 7969714090555602108424) (lf 117111747289283) (lf 117111747289283)) (node (lf 128658095751330) (lf 8781623046772594769956) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 129204361715875) (lf 9371765743541136310324) (lf 129204361715875) (lf 129204361715875)) (node (lf 130306155323533) (lf 6051225687487578062860) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017433774) (lf 7969930296323065118788) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 84023517438318590189256710) (lf 1008922871206674443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879694480) (lf 123159664394326) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726246480931749908) (lf 7453178241490100633620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 1053928081825529884) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 139646433362020) (lf 32439015923739) (lf 32439015923739)) (node (lf 14161633435) (lf 8781623039076013375510) (lf 14161633435) (lf 14161633435)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 918820092602056732) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1071961172771455038) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 7674611231267590848538) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517413499043) (lf 6845923368) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335815) (lf 8191120055436793167880) (lf 14564335815) (lf 14564335815)) (node (lf 131407546245323) (lf 7674737338654227218470) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 82814444134824463330082835) (lf 117656804573224) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390292621) (lf 98963563511860) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 7453232280287582666764) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 48929945346069) (lf 10200875032) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187605) (lf 17046683760) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 8191048005539336503318) (lf 122610110881991) (lf 122610110881991)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 12819095707) (lf 963864884028997672) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196232862) (lf 8781280757807751200776) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690051161) (lf 8781650062872800903194) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 647179) (lf 3309935) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 8191291192222633558024) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315742765) (lf 8191237167718802685994) (lf 7315742765) (lf 7315742765))) (node (node (lf 83417800140907063963435012) (lf 12080021515) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 1008906378800791606) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 8781505939988143390732) (lf 123709085573325) (lf 123709085573325)) (lf 2089207)) (node (node (lf 5972893705) (lf 102264782405656) (lf 5972893705) (lf 5972893705)) (node (lf 7986405415) (lf 1008922871609426004) (lf 7986405415) (lf 7986405415)) (node (lf 9076798001593970114710) (lf 7969741119849947774998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424531))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863954585) (lf 100062403674152) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 7453160220494521352200) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 7969930276531855818784) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 3288670217) (lf 1008900881376870444) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 7969660049559096819724) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 8781532989073698357310) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 835595) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 123158993305676) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8781650055176219508748) (lf 14430134467) (lf 14430134467)) (lf 958525)) (node (node (lf 972865490711117960) (lf 83570400722968) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691323417) (lf 123152148234336) (lf 3691323417) (lf 3691323417)) (node (lf 15101272277) (lf 8781505945485701529622) (lf 15101272277) (lf 15101272277)) (lf 3293467))) (node (node (node (lf 10268844169) (lf 3424599) (lf 10268844169) (lf 10268844169)) (node (lf 11476967587) (lf 17046683688) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 7674584199774221926408) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 7231916401692590342182) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731940489) (lf 83565568262155) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 117659824472116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062963875027697804) (lf 7010456379322219577356) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657386792662171728) (lf 8781650087062056714310) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 87421443301523) (lf 117656804704342) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959873587) (lf 14362214486) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 7674566191972782178324) (lf 972894631594852500) (lf 972894631594852500)) (lf 140204310388927)) (node (node (lf 18143888236557) (lf 8264916049926136627228) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 666609718919331852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14094516378) (lf 6272613645666841002010) (lf 14094516378) (lf 14094516378)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466155454618) (lf 855766400827375638) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820749) (lf 6494001596149522546714) (lf 6241820749) (lf 6241820749))) (node (node (lf 352267) (lf 3277151) (lf 352267) (lf 352267)) (node (lf 15235080355) (lf 1053954470104891432) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 7231871349203642138632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400242012121219142) (lf 8781442903887011250214) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879456905) (lf 774704900767711243) (lf 11879456905) (lf 11879456905)) (node (lf 33538393350187) (lf 12080513076) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (lf 958515)) (node (node (lf 118209782161559) (lf 1144031961552699403) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 15033303136) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 7969849205141493235732) (lf 52232775721031) (lf 52232775721031)) (lf 2105599))) (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 9371900838335818137628) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070832541726) (lf 936859781019861066) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101321375) (lf 8781442897289941483546) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3408231) (lf 112711552835717) (lf 112711552835717)) (node (lf 98967120789636) (lf 139646433280040) (lf 98967120789636) (lf 98967120789636)) (node (lf 1630345) (lf 7674638242969750470664) (lf 1630345) (lf 1630345)) (node (lf 131407411765419) (lf 7969930279830390702118) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 9328967720) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 112162400469046) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7305676342096147333132) (lf 14966972615) (lf 14966972615)) (lf 135255098540210)) (node (node (lf 48929945346057) (lf 94568200896536) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517816152213) (lf 1008918473562914892) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 7674566193072293806102) (lf 122609976631447) (lf 122609976631447)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 1318945) (lf 12080021544) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 7674512142180183867400) (lf 5033730115) (lf 5033730115)) (node (lf 53332555800609) (lf 7969741125347505913888) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100067236438150) (lf 128654404042796) (lf 100067236438150) (lf 100067236438150)) (node (lf 129206375243971) (lf 5682263784414951669772) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693613) (lf 8781623050071129653290) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516339626131) (lf 963870384875814966) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 9371999931821271629878) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 7969885229540465754124) (lf 15101206673) (lf 15101206673)) (lf 16577650871)) (node (node (lf 88520954929289) (lf 10201366552) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 1144030862041186388) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 7453250300183650320406) (lf 53332287332377) (lf 53332287332377)) (lf 3211543))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 725166411895472272) (lf 963872580610506792) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042086981) (lf 5903651732698609958920) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 7969741127546529169444) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 1053936877919060012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 6272568601973985820684) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291503) (lf 8781560010671462629438) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 917515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 117661971955796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 7305586274501646270484) (lf 48933972369477) (lf 48933972369477)) (lf 2105581)) (node (node (lf 10404224882845061103626) (lf 774704900767809564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 171527438139416) (lf 1144037459110969440) (lf 171527438139416) (lf 171527438139416)) (node (lf 1843417) (lf 8191246163922941165590) (lf 1843417) (lf 1843417)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3457325) (lf 548875) (lf 548875)) (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 999887086058979360) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 7969741122048971030554) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 1351717) (lf 116554944118824) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 7969741112153366380552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 8191210143922015158310) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 327687) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350181) (lf 954862083894837300) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989323) (lf 7453205258689818394636) (lf 6375989323) (lf 6375989323)) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 139646433263627) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 917604) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8781623037976501747732) (lf 47834326425623) (lf 47834326425623)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 6375596055) (lf 8634085118581622439964) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1071975466422616152) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587351) (lf 8191210137324945391642) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628003282983) (lf 98967589650476) (lf 56628003282983) (lf 56628003282983)) (node (lf 1777861) (lf 7674701293364533772296) (lf 1777861) (lf 1777861)) (node (lf 1071986469458493610) (lf 8781650069469870669862) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161240211) (lf 139646432772107) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693907620) (lf 12214632502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 7453277316283856453644) (lf 62128917192783) (lf 62128917192783)) (lf 2023543)) (node (node (lf 48930482233365) (lf 7527091320773662916632) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148048020) (lf 112157031956556) (lf 12148048020) (lf 12148048020)) (node (lf 135804653068439) (lf 6272640665065582018582) (lf 135804653068439) (lf 135804653068439)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777233) (lf 98962892029992) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 6051207670890045292552) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 7969786161343779700768) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 8633995055385167888428) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246211) (lf 6272559594774731063308) (lf 15772246211) (lf 15772246211)) (node (lf 15906480301) (lf 7969885249331675054128) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339658901) (lf 14227767307) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 7969903243938975268876) (lf 5704933395) (lf 5704933395)) (lf 2105561)) (node (node (lf 119307817394325) (lf 139648178307096) (lf 119307817394325) (lf 119307817394325)) (node (lf 855784546461073558) (lf 1053958868554301524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 7674638250666331865110) (lf 14564384981) (lf 14564384981)) (lf 3326231))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 1008894837821472912) (lf 14227767336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940561512599404548) (lf 8191047997842755108872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181492323) (lf 8191147092427720228900) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 129204227498147) (lf 819754094939258932) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 7453160222693544607756) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 8781623061066245931070) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 30238650343447) (lf 17046790270) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318457409680) (lf 128657088397396) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995510293) (lf 6125012668180596998164) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544902529118)) (node (node (lf 10537361555) (lf 954848888546983964) (lf 10537361555) (lf 10537361555)) (node (lf 34638576115755) (lf 128649974825060) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967005387) (lf 8191291199919214952470) (lf 14967005387) (lf 14967005387)) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467575436) (lf 128653330300956) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074909) (lf 999895882152001584) (lf 4094074909) (lf 4094074909)) (node (lf 12913288357932668993614) (lf 7231889373497756303386) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 117654589980712) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 7231889363602151653384) (lf 14564253893) (lf 14564253893)) (node (lf 109412288176133265261412394) (lf 7969876236634862157862) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812127763) (lf 112159246352424) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238057828838834188) (lf 963869283820683316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449862223) (lf 7969732107153134878732) (lf 7449862223) (lf 7449862223)) (lf 679987)) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 17046683750) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7231817313704694988822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163))) (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 12819112095) (lf 9371999917527620468764) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 5903588682303826657288) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202699579599) (lf 7674755346455666966554) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 88859811084653856798556166) (lf 8633886968994110799916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777801) (lf 7969885227341442498568) (lf 1777801) (lf 1777801)) (node (lf 7584194667) (lf 8781505956480817807402) (lf 7584194667) (lf 7584194667))) (node (node (lf 46731190542357) (lf 1053936877918584843) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 954863183272247350) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 7453340366678639755276) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986798679)) (node (node (lf 2214797321) (lf 819738701910687768) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 9371999943915899535436) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571222) (lf 7305658333195195957270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 10625756950164884619280) (lf 954863182198259752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 7010438362724686807048) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 8781505950983259668512) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695883) (lf 3252619) (lf 1695883) (lf 1695883)) (node (lf 3288670245) (lf 954857685714108460) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 7305577262904345001996) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 8781587024572645507120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136316053) (lf 819211) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 12483166266) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8191291194421656813580) (lf 14295916739) (lf 14295916739)) (lf 1007675)) (node (node (lf 972865490711134356) (lf 918817894384107544) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220062870) (lf 117655261184086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384921) (lf 7305766419586253045782) (lf 14564384921) (lf 14564384921)) (lf 3195163))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2885984291) (lf 835624) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 8191075019440519381000) (lf 14295867589) (lf 14295867589)) (node (lf 13134604257418382426180) (lf 6494019617145101828134) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 6125012663782550487052) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696787118) (lf 7674755370644922777670) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84023517546404981246148614) (lf 1008923970718318603) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879678096) (lf 14362116182) (lf 11879678096) (lf 11879678096)) (node (lf 102762974726248130400518164) (lf 6051252713483388846100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141304358887647)) (node (node (lf 6862900449933387776138) (lf 6641602571436743295004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665770) (lf 747672313188892680) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14899888330) (lf 8781650060673777647638) (lf 14899888330) (lf 14899888330)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705583) (lf 1071964471306338372) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 7969759136447480545306) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499013) (lf 128649974808616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712327) (lf 7010555456314998652936) (lf 1712327) (lf 1712327)) (node (lf 131407546245291) (lf 7969885243834116915238) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10134659219) (lf 123154362794024) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577771) (lf 98963563528244) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 7969741114352389636108) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 18143619768329) (lf 83569729142808) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074917) (lf 954875278034370636) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 6125039690877872898070) (lf 122610110881943) (lf 122610110881943)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 1144019320927797406) (lf 5534689829625983565832) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018385) (lf 6493992592248802672672) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385031) (lf 3375473) (lf 385031) (lf 385031)) (node (lf 100617059360931) (lf 117659287601196) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 8191327221019652587528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194661) (lf 7674755355251759988778) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980732527781374738436) (lf 1144013269854748683) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 8634085132875273601078) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 7453367388276404027404) (lf 15101206735) (lf 15101206735)) (lf 2023639)) (node (node (lf 84628054144109948558278664) (lf 112160387203096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7986405399) (lf 1008922872280514644) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 8191102048734865047574) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 88521223381137) (lf 1144014369366392872) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 7674521149379438624776) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909264) (lf 8781587015776552484896) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 8634085127377715462188) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8191020978444014092300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 7969885257028256448574) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 1138790) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040583343) (lf 13691027532) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 5903633724897170210836) (lf 14430134419) (lf 14430134419)) (lf 893021)) (node (node (lf 1269787) (lf 1053925882802782232) (lf 1269787) (lf 1269787)) (node (lf 3557105689) (lf 123152819322976) (lf 3557105689) (lf 3557105689)) (node (lf 123709622493337) (lf 7305793441184017317910) (lf 123709622493337) (lf 123709622493337)) (lf 3326235))) (node (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 7969732104954111623176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604257418382180388) (lf 7453277330577507614758) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10805715085) (lf 819738698689216523) (lf 10805715085) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 123157382692916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062962225558880396) (lf 7231817308207136849932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171696) (lf 8191327257303536304202) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 100615582834835) (lf 1053959967663112203) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 139652339056726) (lf 3959840803) (lf 3959840803)) (node (lf 117112082825364) (lf 7969714097152671875092) (lf 117112082825364) (lf 117112082825364)) (lf 140203773386943)) (node (node (lf 15944730714125) (lf 774704904525938716) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 747674512212148236) (lf 105015911276715) (lf 105015911276715)) (node (lf 122059885199514) (lf 7010483408616565243930) (lf 122059885199514) (lf 122059885199514)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 85837127663780156267462668) (lf 102265050841116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155389082) (lf 936831193717538838) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 7010510430214329516058) (lf 6241820701) (lf 6241820701))) (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 12013887651) (lf 112157702848552) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 7305658325498614562824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 7231979452087373643814) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14026940553) (lf 10469212171) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131661) (lf 139650057355316) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 6051252709085342334988) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 118209782145171) (lf 123152013983755) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 7674755343157132083220) (lf 52232775720983) (lf 52232775720983)) (lf 17249067233))) (node (node (node (lf 1204363) (lf 3227961) (lf 1204363) (lf 1204363)) (node (lf 4228112411) (lf 8634040082585348653084) (lf 4228112411) (lf 4228112411)) (node (lf 11732696719070564040734) (lf 999910175803162698) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162959) (lf 7305766421785276301338) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552966797) (lf 3424615) (lf 112711552966797) (lf 112711552966797)) (node (lf 98967590576260) (lf 128650377510952) (lf 98967590576260) (lf 98967590576260)) (node (lf 14564335813) (lf 7969786148149640167432) (lf 14564335813) (lf 14564335813)) (node (lf 129207851638955) (lf 8781587019075087368230) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013723795) (lf 128649974317067) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577765) (lf 116560447045686) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7453250294686092181516) (lf 16040714439) (lf 16040714439)) (lf 958565)) (node (node (lf 5972893719) (lf 8633850929201975492632) (lf 5972893719) (lf 5972893719)) (node (lf 12148162724) (lf 8634085144969901506636) (lf 12148162724) (lf 12148162724)) (node (lf 118211661586583) (lf 7969714098252183502870) (lf 118211661586583) (lf 118211661586583)) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793629) (lf 954862082686615592) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 7969660047360073564168) (lf 5033746499) (lf 5033746499)) (node (lf 53332555735073) (lf 7010528447911373914144) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1187979) (lf 3506545) (lf 1187979) (lf 1187979)) (node (lf 819750800901554310) (lf 11543642156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 5903624713299868942348) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 7305766433879904206896) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 12482723851) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 112162668904506) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 8191246158425383026700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105591)) (node (node (lf 119307817394327) (lf 10201382936) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 1053958868151615572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346977304) (lf 7010555464011580047382) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 1053944574500093992) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042021381) (lf 6272586614173472079880) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 7969759141945038684196) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 1053936878321745964) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 7010438364923710062604) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361574202983892762670) (lf 7969930293024530235454) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957683957892) (lf 1138800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 7674521155976508391444) (lf 46734814781461) (lf 46734814781461)) (lf 2097388)) (node (node (lf 102815008792731) (lf 810733698323644444) (lf 102815008792731) (lf 102815008792731)) (node (lf 171527303921688) (lf 1053965465624068192) (lf 171527303921688) (lf 171527303921688)) (node (lf 15101272217) (lf 7674755344256643710998) (lf 15101272217) (lf 15101272217)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3506477) (lf 286739) (lf 286739)) (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 792723702625468452) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001951) (lf 8191102050933888303130) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1663115) (lf 3473761) (lf 1663115) (lf 1663115)) (node (lf 29140078370853) (lf 116555078336552) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036163) (lf 8191102041038283653128) (lf 14430036163) (lf 14430036163)) (node (lf 58830516477995) (lf 8781505954281794551846) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7674638256168252833928) (lf 1105960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 8634031088580233429044) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 7969714092754625363980) (lf 7449731147) (lf 7449731147)) (lf 1007667)) (node (node (lf 7896026202252887867526) (lf 128650377510923) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 17046683748) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 6125012669280108625942) (lf 65427317907527) (lf 65427317907527)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 6375858207) (lf 1008892085954936860) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 1071978764957499486) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967038111) (lf 7453367395972985421850) (lf 14967038111) (lf 14967038111))) (node (node (lf 139275) (lf 3441003) (lf 139275) (lf 139275)) (node (lf 56628540153895) (lf 7822230229749414133804) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613961) (lf 7969849198544423469064) (lf 1613961) (lf 1613961)) (node (lf 1062978719843958954) (lf 7969786166841337839658) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7748434236364146507923) (lf 11543085067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062946280693907596) (lf 12214648886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 7969786150348663422988) (lf 62128917192781) (lf 62128917192781)) (lf 8523800679)) (node (node (lf 1677893641) (lf 7896026202248525037592) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 1053954470105088076) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 6494001593950499291158) (lf 135804116066455) (lf 135804116066455)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 10625473221738958618640) (lf 98963563118632) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 6124994647185017716744) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 7674701306558673305632) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (node (lf 3288670247) (lf 918828889500385324) (lf 3288670247) (lf 3288670247)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307833036972) (lf 8191246178216592326704) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108525703317) (lf 14362001419) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 12483067962) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 8191264172823892541452) (lf 5839151123) (lf 5839151123)) (lf 17181884632)) (node (node (lf 119307817394313) (lf 7822338305145354944536) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 9371999948313946046548) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 7969786155846221561878) (lf 119311441764505) (lf 119311441764505)) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3424597) (lf 22541666164741) (lf 22541666164741)) (node (lf 1008894837687255184) (lf 14362001448) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758931139) (lf 7010483398720960593928) (lf 13758931139) (lf 13758931139)) (node (lf 15772442819) (lf 7969849213937586257956) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 129205167038635) (lf 819754095073476660) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 7674521151578461880332) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344681134) (lf 8781650082664010203198) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 47832447000599) (lf 954875276826345483) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879694508) (lf 14227996756) (lf 11879694508) (lf 11879694508)) (node (lf 102762974726248130400632900) (lf 6272586620770541846548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529086)) (node (node (lf 12550643867) (lf 1008892084880736284) (lf 12550643867) (lf 12550643867)) (node (lf 34638576115739) (lf 128650377511012) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967005339) (lf 8781587010278994346006) (lf 14967005339) (lf 14967005339)) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 86321998758028) (lf 10469900316) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094009373) (lf 936853183950094398) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393488019486) (lf 7305676349792728727578) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88253503491431971867082756) (lf 1144031961552699432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630405) (lf 7453250292487068925960) (lf 1630405) (lf 1630405)) (node (lf 109412288167125515646877738) (lf 8191237165519779430438) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3422740499) (lf 112155286634507) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307602444) (lf 1008905279289163828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 7010510422517748121612) (lf 14027448523) (lf 14027448523)) (lf 111830139851395718072385586)) (node (node (lf 18143619768341) (lf 819738698689347608) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074931) (lf 15704391786) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038389123694614) (lf 7305604289999667413014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3482023))) (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (node (lf 14966595743) (lf 11543085096) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196298414) (lf 7231754255613330292744) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9371954918370892693662) (lf 7969903251635556663322) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 253963) (lf 3260783) (lf 253963) (lf 253963)) (node (lf 88859811120682653817520134) (lf 100067101294636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972891882010476680) (lf 8191246156226359771144) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315742821) (lf 7305793452179133595690) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801155093) (lf 1144008871808172043) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 8634031089679745056822) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 7674701295563557027852) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986798647)) (node (node (lf 48930482233353) (lf 8633895965198249279512) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 963886875201421396) (lf 4228309015) (lf 4228309015)) (node (lf 9076770979996205891734) (lf 7453232285785140805654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 88521357631641) (lf 963870381587218472) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161600707) (lf 7231799291609604079624) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 7969876233336327274528) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 9371900847131911159852) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 7453151215494289850380) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 8781623053369664536624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626117) (lf 1138788) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8781587004781436207116) (lf 14295916691) (lf 14295916691)) (lf 1007709)) (node (node (lf 972861642219094152) (lf 954846690597830680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421737) (lf 1144031961552814166) (lf 3691421737) (lf 3691421737)) (node (lf 14564384921) (lf 7969849206241004863510) (lf 14564384921) (lf 14564384921)) (lf 3244315))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2886000675) (lf 15704342568) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 6125057697579801018376) (lf 13758931077) (lf 13758931077)) (node (lf 13134604257418382426148) (lf 7674611237864660615206) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 112162266251316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027697860) (lf 6272586616372495335436) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856716849) (lf 7969930297422576746566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279848181766) (lf 117656804687958) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 14362132566) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708356) (lf 6125039689778361270292) (lf 118761551708356) (lf 118761551708356)) (lf 141304358887615)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 999873891919446024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14899888282) (lf 6051252716781923729434) (lf 14899888282) (lf 14899888282)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 2214846487) (lf 954848889621086236) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 936857581996605510) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321431) (lf 8191120065332397817882) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (node (lf 810742502000967812) (lf 7517012008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027382921) (lf 7231916385199915925512) (lf 14027382921) (lf 14027382921)) (node (lf 130307900137643) (lf 8191246172719034187814) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10403094675) (lf 9060515880) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 1053941276368257076) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 8191102043237306908684) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 2214797335) (lf 83570400231448) (lf 2214797335) (lf 2214797335)) (node (lf 4094074901) (lf 954875278705459276) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 7010483406417541988374) (lf 135804250415303) (lf 135804250415303)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 12819095703) (lf 94564711235624) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 5682263782215928414216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018337) (lf 7969732118148251156512) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (node (lf 819750800901554310) (lf 123156845821996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 8781623031379431981064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194637) (lf 7969903260431649685546) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840616371656237060) (lf 12214255623) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3154468903) (lf 1008906379606097974) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 8191237151226128269324) (lf 15101206733) (lf 15101206733)) (lf 2023607)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 9371954912317672259668) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 8781397859094644441110) (lf 53332287348821) (lf 53332287348821)) (lf 3227925))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 12482723880) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 7969669054559328321544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 8781623044573571514400) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 9371954890327439704108) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 8781316788803793485836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324327) (lf 8191246185913173721150) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6641530511650192507012) (lf 15704342539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 13691043916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 6124994653782087483412) (lf 1728707) (lf 1728707)) (lf 892989)) (node (node (lf 85231410240267290920763402) (lf 83570400739352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405152774043533336) (lf 1144037459110953056) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1777877) (lf 8191237156723686408214) (lf 1777877) (lf 1777877)) (lf 3375389))) (node (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 15235063971) (lf 963882476215304232) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 6272640657369000624136) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7674638259462424887334) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456909) (lf 10201653272) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 12080414772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062963875027648652) (lf 7305604284502109274124) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792661942320) (lf 8781623070961850581072) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118207768879251) (lf 117656804786262) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 15033204832) (lf 3959840787) (lf 3959840787)) (node (lf 118761551593620) (lf 7010510426915794632724) (lf 118761551593620) (lf 118761551593620)) (lf 1153061708850118878)) (node (node (lf 18143888187405) (lf 8633850931400998748188) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 999876090942701580) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7453223280784909303834) (lf 6510321749) (lf 6510321749)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p30506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee41678a528ffb12d40ea4793802a1e4c3fe505b8226065c0b85059811608f4825505780d20d6c16250558466038a829c279054541460829035869a0dca7f6cfed05c93c5e0468f16908f40d413647b580c2211a062c7b50189413e2f38664a09b043428c80e2a0970434824c51b01c501f60e0807ca08f0d441b950458dee14d2821c8430f313fd67fa8254a083111c810503f80ba06d41698071000a0aca7dacfb5018940f619f8f88a077182478d5039821a2aaa7ddc84510a3236c4284aab811a0d2c0714847876a0aea3d7c2d300ba03143d788d90f3201d400290188c3b1dac30e47b3818a3eec0b94073818a1ebc3d988d911aa1e644238073000e1212551caa3154e1b7c555503780d20d340715031844e020c81850358c7214da819c3bf1f3540c608a902f877e3f82816c54101c540ae0678372a05300dc04d4fcd8a0601747e65027818a1ebc46c88630a693e467c880c4a04b017400380728f731ee4062502380ba06740b950218d1a12fa80fc79d10cd3fde0ce8ff6a03b1ebc062407980ba01e280dc0c50f5e23643cc8074a0333e2c15a501783463e6a466c8e1119a1c5a80ac05d059a00ec038501387e21082808c79d102d403e7c28078a01b067407782d106723e6a805c05d00e5402602e803d00e5401e32085369f3701747e388870ffa0acc00780051f353f1e02e87a10f963f1a7dacfb5057120de45c8836a00b0c041b64fa3802a03147d1878c900f221c4034fa5811a3e92801c067048216740c6484191aa2102800c27b065d213641d884c8f631ec4062413b8f7a04ea7ffcfe5049d3ff6065836c8f531e743d442e187e20b8215fc069057d3fee04282e09ff323bc416c8e110593fde02e80ef043e093c0b88ff59f7a1fb27e7c53d0cc91eb640388870f590c9604480ff064a3f3a3c9c8870f253f0e06580d71f850afe1a682be8f6f1edc062486d90fa224c47a481391c221b2400c81310011dc6398860d0ee10fde1bd841b07ed3ece07e8fb28f7b1ef446d879a9fe7040c0e2807c9fe31474071479581f61e527c1c0cb01a23e0a7f7c2e31fdb03147d188029fd723644004fe984ee1a0415d4fe791aa1fe27f2c7ed0f3b23543ce4fe3833a093a7f0c05f018a3eec0bc482b91da20aa7efc0df087d1e9e46d87a69e371c5c3b18f1b11953f763b888eb8ec63c6c4754fdb9e12225a7ecc6771f2b1c5c7ca88969f9f01440544fb991b6200a7dacfb90ff11fd60308fce8f2b022402380a88f171fd43fe878b0f2a1e644258fb49faf1ecc0624fb59f6a01d27eac0c5090e1ecc7e9c8d5108d3f463fe888710953f3e13b82b49f9b111c2434fcb888e164424649e393be278c36f89e09f93068c7d847c7822a3eda3c8c05f01e20b6c0d180c50f5e1ecc3c587910f321f1c7e3c071000605c21b4c3690189205646d88149f8b08d421d4fc3809201f27e0c08f1f7f145c0714fb79f6e03127dec8d50f8d3eee3e38fb991aa1eca7dbc7b51e6a05c21b4c7b706d2206e3ca881a9f6b001c2434fb38112083c7c147c391b21f0a7d8c0711f0b03147c287988fb322e43ec4faf847610ea7d6c35508753e5e7cb87f49f5708940b84fa991b21fd27d3c06500f91f5646d87d48873032c21c4fa584f60bfa421c8d910853e8e46d87b09f430d3c21d4f919f221eda7cfc24f018a3e143f44f9d823a062a3e4c7c911721fea7cdc17100e23e663e18f9791b21e623f5c7eb11b61ef27cac8ed11950a9e04682a69f271cbc7a04f9185663e3e3ca87fc9f1b23bc456c8e111593e2e3fe80c50f2a1eda153c35505f50a86150801d054d3e2613b82b290271e2c40983649f0f0d9406288131f0b23643d74f83809e02a27c0c0cb019a10fa7bfc06906b20afe13c82be9efb01a41ac827905813dee47988c38dfa1e5e3cb88c28873033421d44378872037421b4f7988ea15da7bbc5cd0e9d3dd614182850e493dce301824b0c993dc60c283d29edf027c27f481d91c220727b6c14d1ed70e041d44f5b81c218da327c7630c9e3d6c46f4f698e7e1d3a7b3cf2900653d9632687290a96223443785709ec701441514f618e661dc27afc14d1ebb0e0c1d44f5b91c2222a7acc5510b9e3d5e0a785789e571d443b8481f8ec63cac40f4f55870605541d4486f91ae21ba7a9c73b0f013d4602a82a290ef23b443b4f4f880a101c1c782f89e9b235c40f4673805a00bc3394f4b813e098410a4f4985120d5c17c47398e72170c0b785949e8f0d5417b4f4586a60be27a1c6c9098e13da7a0c7510eda1bec47588ed11793cfe13e827b08113cf62028409011a09ec1aa82f89e7716ac2d1812e9e730194082807c906723644194267819e037c1334f3790923cd645c87c89e670e0c1d34f3181aa036c0194f2f8e4e19f4796c76311363cae46b88e29e5309f413f87249e4f14a40714f25805e11442298167074a1c92441c8d9110509be08e816084d309bc06582689e471cec3a74f2186e63c7e06e826a9e3b050414d80328b730d4437945b38b721c6c2d946578cae1d9a78dc8ed11b93c6634e8f1786ae0bea78ac28105ed226647088989e270c44788c763101a23144724f0f8d9a1d9a786c123025a084a785c53d0a8a038a784c8ed11d53c1e50b841116a93c1620b8ac68aab15542ab80329ddf3bbc76f86811d193c0e1408353058d137635f860109b9) (ReplayFast.packedGroup 6 0xbbc20150ff810e020487f5101810e021487e50ff8a5e137a87ec66b0d2d0fee1bd841b07f543ee030884b1fa63e3c7eb800b056943e604480fd01c543de34388a90f7543d602980aa9c5b0fc42144d9b9b36089487a4d9b9b36364c1168e2c9b3708ac113822f1b3543d611482271bb143ce2439043a08601d2878c2370216412246ec05f0b22237479b8178a1df0cec21050ed86761edc41c8420a1d700f424390e9a086402a873cd510d023502872c0470155438e092906aa1c315642fa50df847204940fa50dd8d9a13f286dc3b702e143662f3865ea1af08ac1df8170a1ab156430f85f4a1a7062c0c9859d03b5434608f8231041207d2867c2a105460e141d4412d83ea04b42fa4f91810601841a282271f2141be338906ea19b0efc83a50cb88b2115c39250c9909a12127f6c08506820fc47f650c785a640f27cbc273202a3e5c15950c587020e9a861c10d06e50b9619f82e4a1831494249481f903e0e8a85fc067047e038a85ec7a310d214da85dc241031542e636486aea16f006c7d350b5876a40f282ac06720a9093e12787ed0f3a402a859c0e7006e402a858c3431fad42be1218434a15b0fc411381dea1570e2420447ab812e1eac3f7824ea1530d3c121904a9e4f090c79350a78b9615447bc50a58c9214ca851c4430909428608e8192a13f004c243509d8a52425a793c35d1e4d426e80f8532a1333f9412850978efa422a84ac3b91f550ca61948766a12720ac469508f909e1ee43cc884d211d424679482a2a11f01d40038484a11b16440bc508b86ba1bca844c56b0279421e1d78434a103420421a505b889a124a172c2771f523fac159905b05c942162c08492a1073e3c3d08078a01b4034402508186ba1dfa83fc443090d41f611f907b823a062a83cc6bd112541de3648766a0db1df41ae843ca0b70ebc826c3e9086941063ce807889e3040427880ac900302141818275100140fe22984510e4940c6114884ea05301c47cc8faaa0470d743bb843c9e471e1479150218206072c0248fa6a03b237c448864aa033217c46f500d9fce40f2803c19d1f553fa6107906c9fbb065403c43d5831a1d141e743cd879a1c741ea4fd19fa2121a7e5c79d00e9200619b88009f6b018480c4f6180c23ed2792c7511fb93c8602b8f249e3b03bc81f478b80c61e2a782c1511e390b8604282e091db03cc29948e98a0e401a473c0872041239604390408c3b145430e48e3868a40c2470c0631fd123762868fca91b7042479048d9843e416a46bc06b2099235610f9022918b087c80648bb810240a21fbc75507ed22e63a88f6080eb017403a407180ba01c203bc05d00ed1a563a986948d2f1d4c34b46938ea61a4a348c7530d2119e639386788cf71c9c33d41df8106077a159c0610565026e040809a85c7021417141e1810607820f2c08303c912260318488890f018c24340978102025a25ec087097912160318484891b018c246448b80c6122a0f1c08303c50ade03082b68577018415d42b580c20ad215cc061057105e602f817882e7017c0b9417580be05d20bbc05f02ed05c602f81708977021c25d40998102026226ec52f09b90e8e39583a28aeb1ca42ba45738e5215ca2b8c7290ae10b9604282e4897f021c25f476d8ea21db21fac75507e90fee3aa83fa87f31d541fc456f8e5215ba3b7c7510edd1dce3a8877291633c1450b467d8e4e19f233ac7270ce919de393867680fb019c03e411b91ae046a453c8d7114d21ee46b887a9047235c411489b91ae226a449c8e111b9005646a8014904f235441347bf91aa1efa427c8d9203920f646c884e906320f44184821907a2082408c83d10211f9e41e87e68fa320f43e848919126224243ec89310f921ce449887290bf224c42f47e591261f92455c8c5116122a646288a890bb231442e489d918a22723c7c8ed0f1d228e47688aa911323b4451483b90762222440c83b110121a641d8868910f221c45d47f3910e1fca442c8b9110921fe45c887e905322e441447ef91721fba3c6c8db0f1920fe46d883e8fe3236c3f8476391d21d8a46fc8e70ec5237646f876291a723743b148d191ca1d8a467c8e30ec51c5e46987169197234438b47bb919e1c5a3c7c8cb0e2d046e3dd811a802b1e3c00a478d8f1a00527ffc0ef00ba3ffa83ac3f1044e0d04210503d80c240f27d5c11500be3eaa839c0fb008e3e9a3b8c7510ee13fce0328ff29eef1cf47bb4f49811a3d227a2c08d1e893d1e0468f46815b022405644cf811e133a163c069058d0b0e03482c2858301a416042c580d20b1217fc08d05fd0bde04682f685f3023417c42fb811a0bea78ac08d1e290bf604682fc9e33023478c418b80ce062a0c8c0670321064e03381928157022405540a9811202a20c7c067031d0636033818c83eb022c0fa4f0380d23c0a400c80105c541c60db82509fff3ffc0384f9d8466019c0df8f9ca0df19bc019480d918a2032836c0fd04c941ae0338233038a062a834c6cd0659205619d80f506c9200e40a8802a0cf1b3427b50658caa09a2249c06b09253e261688f88a0c73ef441a50178c6e404e2ac85fa9073221c41c4f8981e2405a3fcc34500c2089c80987f91f11328e1678ca2a0c3089482fc3b91f351fe63fc88d51069328e1698ca290af20ec42b4f3980963ce203ec04900f91f4e46c87d2a0bb)) (q (ReplayFast.packedGroup 6 0x3692928c06924a20b6c16c8e60a4a301a40328c8105aa31da650c06b00ca0b3c1698ca0a04b1e7c4249025090943be11090eea0bf068c82f478b8f160ad2927c273249b0d1c15a524b8aee0592924c5331f973f2c4334f9f84423e7a923c33d01d63f5a3d6c3370f59491607e820b0151490e2ad924188ba1c9291fc0c9018e113c02b8032a47b06fc0c6523b867e0aea91cc1290b4e064a91bc069058200a407152358aa248ce3a28724a463177c7bc522f8cd619d2916c235230548ae3488f8d0ed9457e2ff915ea4530854109804f0159489e26384fca44b217c44f51438e8a16c280cc6bd0daa19ac8a1869089bb180480c84dca4471b4c3368690a44306d40dd8650a43f1b34053832ea43b226c460521b8bc61d3a742c68d1d09486643588770b29485e6ed83b51b7d4856303813523e53c6e33487271e35484e047808b0bf148462f5874e9d1b37641dc8e8c9f47111c7d1520f8a5e4072906d1850c99482e2e99138a41317943a752078ba244e2902c53f0cc9480e784876e9197232c439856ea40304c412281d4a3ff17842bc51fd8da21dba8fdc131042d47e66ba81fb199147de3358676a3eb023c04591f0a3e7152c2e08570a3e3154c2fd51ef806e01c28f6c8d10f2e1bea8f0c5d72271342e468889d0ce923ae475876e99f7342c67d4dfd81a2009c8f481929a1747846bc81fd1a1533ee67d8dfc8277039c09d8070a3d738ac72881fb1a7147a6047808b2025479e01b900b0f5222ea8f2c089011608528f1c79711a1445e88b88cea27744ec2b74d719132224c385867699f735c40ff8cfaa3c307e40fd8cd0a3bf0d4c8eec2810581476e7cc8170a3b30d348e351d780a602b28eac7070e22164a8e9c1850aa215dc24b85b6a3a320ac1fa51cf850e0a2439251cd871e472e39282890811472604283370f6d471e13c82c0a38b18dc0658546a387142c223848d1f773eec25f51c18caa18da8dfc10d0a8d46f628784470d0212328ddc681091546e6043850d109d46de1a2822f1fad0a5e1668273052d46d60a883ac88af169c22b8492a36718f430d51b184760ffc0fa51af8e5e1dba8d6c109235708d407151a98212469e11b80e2a34b0d2c18c827b05ed468e08191a180963e9a8cfc6bd22e111662ad85a908b21c928cec48f006546460339190a337156488c51998cd619ea8cbd18301c6022c204519589aa134c66950e9a1d212128c9ccdb034a330a8c8c06b0b65463e08580fd19b11eb618387aca31b1a04675518b80aa05923d6c0970f5a3fea8c4c34f0869461e3d48096a30b224446f5089808642228c1c08d06aa038a8c0c6c90d551ef62b587bd20150456089811519891ef63de813ca2ff13cc2a347b380be1eca8bec30704ee3fea8bdc059006545e606780cd0efa1bc2401c33706ca200c7fd5177866e09d418182e2a2eb1bdc1b54f07847204940c9475b84760ffc1aa843486eb0ffc7a3436f86ea03341b74759814e08623a4c71d0e763c1c1d48749081a2c1c8ba840f081a104438e83a90e7e1cf43ad87590e5a1c6c5808afb14022bac5568afd08360dec2f4878904be19842bc87670c162be436588b90a962c0c477866d119945d639d8f070e3a0ea43a4840d081e2c1c39e875f0e5a2c0457d8aad0c1a1d1c3b386cd160a45dc57b5161869e10fa3a4c73b0e3a3c1c1d48b5715ea1d248b08b4c8e93104c55c873d16962d443af872d0e3618348ba91790ece1d242bc8b49073e45f28bcc6cd16aa45dc5a351758dae2d528b0c71d1e0e0ea457a873b16ae2d445aa86d70f1245e2783c73d0e761cb4098916122ea2d5c7838415140e2d2c5aa814f0dae2d248be8b4d0f1245ea8bec76122de18344358f090ed945ee8b0873b22ea2d5c7838b550dae45e620a8a070ebe1cb42f4825f22ba1994305852b1e813c1e783917515e945de36b9176a2eb3c1c8ba9160a2ef14bc7a05175881a1044098873f0e7a1cec3b0875f0e5a2bac5008b0715f6106c0a78af922be2bf42f4878904be1984332860b0a562c1436b8f409e0f458439f873d0e761cb438e915902aa0e9c1468f070822282c5028a0d06f6152c8b48a109e0f0a343af8b2116ae297c5a782af0cd245c444b88890d0e1b5c7834f658ec216fc7b25173876e36ea8b8c6690ced45be2a585bf0ae145b63438889112d457e2a5915ea2d723bc33488990ced45a63af875b0eb23f663348fd8a2c31c745a8841122c2456450951678c1a1dc48b2c64d22c7224447a5161881a2c028afc5bf0ee215c443788f0a2bb17a4330515b8bca19828acc14d0751455e2ac85f682d3047c0fa416382d2006c0b151558daa1dba8a9c5531ef145461aa843ca29f154c2bb514d8b9a44da8a5c5e5226d45260808546a28f15dc8a2c71b0e9d450e33a9141913622ba89fc8d10f2e1c0289ec101015944ee43988dea2731cf43a751378aa615e289ac383081144ce40988990cea1c442b746958d6a1a52898c5530af944be053912d83de085a895c74507a144a646888ab0d2d449e2a88578a24b17642bb51238e8a06141e8512185de102234ac6d50d29447e26385f4a23b228c42c511b88c215da88cc1ef0bed445e4378570a22b14bc889c6bf09bd44460ac857ca21f154c2fa510d8e3617d2885c26104b2038a417c80d105d442609c8206a20f0bbc355510591a60de441583f8a207) (ReplayFast.packedGroup 6 0x154c2ef857689bf24ec31184de8d3b14bc3254623a2021a74498872b0d66257c365890b101e203442f90ff1266188c4b5882f8ea2234234ec9890d96257a26fc93b09be4abc34e840d128d1a7626f92af22021acc041808512be251c3658379121620bc1fc44df92621d94359808701021a7443084df0a5624162f2865c90c3261c3659101120a1acc4308811121702040428973125d1a764c386cb2202241449884d10eca1acc499852f21fe218442e881112161a74958c73b0efd4abe88081ef0bee17e439184090d3e257a4c4c413125d261e880895e8d3b1a740438081010a1a6c3748ebd2292349a4b9c315052a2552485c72b11a21d4448549378e561d5420688d0921702040428937126a2632482c4150826242c3658904926b0a5418a493392621acc0438081010a26243658933130e104c14a8315101e217c270846108ca25cc2a989350aed440649886b3010e020495791011166217c87f84e109be14ac95986b312624abc88088b310be43fc45588f30c1625ac36a876d12a21cc430f894ea203021c04291010d2a2632957c9310d66021c0408085255e1a5c459885f21fe138426f852b25624ace4aa92b312a14aee0f79276a56711943b2865d0bb22532958c62312a14abe3358954926b17944c384650bbe25ca498c955126a24c4366894a926b1cac3598081010a0a54209831510224ac4359808501020a542098315255e202a498c72b0d6624c436489350ea6440433588af1156226c95952b987120f3a95bc13723e54ad61498676a28f1d948a352b391a20e7433b52b18e161d8a957c89b0ced4ab62e58576a5570a443629170a5530d3416252a7805a006c152407380e6000400690e8a54b15647ba491f84f20b0a15bc91f056d4a8e078878aa52b110c01e82d307724a543cc88431f52121c06182b8a5433e64805529f8e460f4a94ec38308094a6e0c890a103b54a661818814a52f148c1ab86a50ddd1e2e48f878aa52b068c03b529384e60b2c159523b84ee48ea948c7410ab218b42d8528f8c5a455a946c40d13514a2e02a8166a33311948cc4bb3a5162ecc35f86bd175d2ece9458bef0d862eca945c6b50d721adc5d84c479aba317c0cc8c46987b35740d389d9836630f24eac9db13aa11944ec5289820a0dca943c40906323cf24fec03713f94a1635e867d2507487437e52818c9214da93fc273068a0aca872c0fb21c949f6024811d0382058293dc31924f309ec15152778aa617da93ac23d02d1461e22284d30975189e12f910b0c4e06327a2c2811e89280e1a283b51ec127f6073918700e127d60da80ef00e127c6364866f098a1aa24f2c9e513e227d414989fc93e30a3c1488a0293cb27944f8829513cd49ce0848372a4e3023c03383cb078a3dd4392845d006549be11f843c8ddb09e416346eb8dd60384376526785de0cb28b6c669233e1b5c8b652618e321c7c7ba9257869a0b026b4cc47034635a2929c6c30ce94936340924c8df31be444951d5841602aa8c2d1850ca1474e10f80f50f6547267fd8807239146461d7875a8f5707fc07487aaa1e708b4875c59102e5426604282770f1940561df88c49f2f1b5c3424f0184ee3ed23fac33f0fe93bee1668f969d5b1d148e94e9f80221232741d1d50d0937d684c90149be321247e98f351fae00240b94cbd8cd61adc33b4ca98e3e1c642db4ca190a21fda620c6690ce930fe1a29032986b087c6fc497b898e1aa2495c6cd014e13fa494c4470975246e48d8c41186207ec61f491b923630d40fe8c64923707fc0fc8c328b1b0a54362867c802f163447f858d01ae03240118017032a09b448d89291306177c0b2492992820f6c48749238bfe193248fc013000a43ca48ec24503a1246e033806524c124663cc8843090916362c6926723211636933858c922b152c2b7458d92f624ac035806900ce019465e8df11d523be4169852b00d6019448e891b0b1a12dc2308929123e248c29786bd0cd2245433a8475113e246443985ff0add25ee495852b00d6019c032897b123a499c2d9891b0b7e246425b8475125214bc48a49838e7e495a4bdc0d9019201a403292671306323c16d897a93070364064806505a60b3c1b98ca892f70dcc7414977888643aa4a2c73d1289036e06d80d700d6019c9348636928b01ac03385510b6d24ae92980d901ae01ac034806700ca499c2d9892b197a31846478cb7077216244a283cd0e7e0f4c1c4874f0f0a10ea495c06724a601ac93385b301b6036406480691d5a1d3c3c283730de625dc4bd892b12460b4c16d8e82925701ac03489831d3e328449586d71251260e03480670d0225fe75485891b7925ee03580671e023bec2c48df492ef25ec4c1897f12ee49b6397926c9d5b494c933873b00ce01ac2d980db01b201a493786f305a63aa474f8dbd1d5a16244bd89830dae25fa937c73b0e5a24ac4948923123e49b636b86bd1e81499e06d80d700d6019c93387850c6e49ae39e92698ab216da933c0db01ae1d3c89c873b0c6d49960d38c4aa4c3357493081ab24c7067c61e526180ce3574032925f989606646204d5d836a06bc0d18d5ca4bb0aec3e4817891ff17ac47f525b83de084a92cc31906d9494e2f584b101ae0324136925311fd495e034806707020f4a92ac8ff121e0f7449c525380ce01949298c5d033e31c2929c1b50346))) (q (q (ReplayFast.packedGroup 6 0x4aba270c5e3134d0e8e39588cf11a23d3440683a3062a02448fd4377871210bc2014203a68e27245c1820316da07bc8cd8931265613042fb8723080a4d9c20c8355003a009497f922d232e084c216813116f245bc8af887517e220841bb420384061e146c58add0862148c3774203a5761c2c2a985f703ba1cac25c8ac50e1e080c23084750cf6287451a8a330ea21372101c70f158a4aec38585530bee077439584b90afa15dc098936d159a080c270470fa5761c2c2a985f703ba1cac5164203959a2ebc3a889e111be1f9442f8891144e080c12589d326c21c3a4e9c5e313a5289e56685bd143a14bc2e6864b0c1a289a4f0c5bd14662b842e685e30fce2f644f0889515cf18347b94ae19466178c101824b13c128b625c9231145913865da84e114692b363018601143928b65f38a2d0d7e1b045664add8f0a4ac2562cac50d821af45704ac597de1b1457349ff809e02a24e4c4131589269e0a7857e8e1f178c4d3467b8c061cac5cc8751119e237c7a6889b0fca154c5c5870f158a0a5433d470f826204cc89b85e3139119ee30182030746092c38989c90cf6178c88d470b882a104c4ff44e18e562ba45f88095052a1c3c098857d08c21384912885d0e162342387c72b040e1f843f38f4d0ec61c3c1d14a2d97d22e9c5168add0ea22e8a9b8c41315854dbe2098abea6db154c918536b852a0a4c51e52afa55e100a9b4c04f01fe02a29b3c409080a0d5417c511181c244429b2c72108052e8e3048ba2a6c3105c9b0536396c602545644ba391be02543f2885f17454d8604a8ba389c2081c23081310af910ae1c4842b0805286e5d186010c06286a9afc609141d2e8e5d18609145148f636f923d1f1a46ba9aec3890e7e1c929add23d1f1a4d429acc6c511254d5e14a8293146d261e4c38a00a67b105499e535588260a5479753538d86119489d53518dbe1cbc3b65253a4a621c42b7534f8e7a1c929a6c8d1119e22747a6934b87461c4c33b45758aea227a9a4c60d0ed94d1e1438930a68b1cfc1e7534383e210cc2fb871b0f054d063068f2492471834491533f81ba099289dc72922754b4639492d111bd4cf620989f6a67717fc50752ff813e085497f8216a5eb4bd41d153398ab24cde3a281850b694cd61ee89a4a5a321cc95b52af9e8a4ae2912c4e1244a19ea929c89d245d490622d9240a47b19b436f8690a20311949294987882e2ab2485c8cf1136494a143c9872202242c7a2808f255e07bc8cd821501c2037c2648f310bee085c7a782870e3648f49684b4588262aea1bbcae906ee2d12999c82107450dde14a837707452ebe5d786c50d862b325d7cae10d8e2eba4c3c02d005e261a998cb670c06282a997c05101554cb608080aa8aeb21cc2ba532b8ac207cc2fb53298a2e133a5edcbdb0b7e2f4a993c60d24194c9622a851f099d4c8e3988f24a6431d4c33586b7263f3cb433b4d89851a19da49ec93d1b12264298ec76b12d54c6e2588576a63312c449553178e9a1d9a98ad1630c95444606f843c88f711ec88853138f0a362a988c40d16a93ebe1aa8faea61f00bc00f81649b1336242068b56a61b007c152530b8e8e1c92984c7890ecd4c16982864ca60f156c0194d898e5636245c750fd8d6e43f2982c24502621d62981c52b12554c0612b80e2a5ff09740b252c9a5864b2297ec65d0a561bea2e8c5d10e7a16c297dc2cb0d0d4be62b992f790e6227a97ac7150ae14bce29186f0a5e322b4977c8bf0df54bb639786d70ed92f368cf86fd05921a1a5e3cbc717994bae39e85d30b614ba65cb86d717214b9e20a8a16978f1b5c5e352e594f20f5c59852e3868a1eb25f1c6d50dbe2f8a5e4c6d50dbe2f2258ec6d50dbe2c72970c033072215762ae8724a5bf12b432e52dd823a0f4a96dd29b03b14b6606e826c97971b4c5e549238ee2458c49152d7827245ba96ac53f12094b4e02c84fea5a30f4c21e52cf915623cc3b752cd8dae46ba894c75322514b2e8a08676a5932bd42088a00a58f1c9c6c452c585020d4c17f4d8b8e761e0a2a0c54108ef11dc27f4d898ea61adc9624d7d9afa36243208d8aa20b103488252c58cd644a2882c75522094b0e2068415140d49261ab86f0963708c41354b19a4922c6435a8b1aa4931af435b8b1ea1a703cc92450618482434a7f6c2271fd9417e16990609f2f1cbc7cb502581e640923d6c2d320bd03ae07587aca48f0204923517581f245d28dbc061236d41c60779070a38b146c8e251b38a0e46ca756c5cf1d59237611688dc9c5b0d047164f8986723e2295ac6bd2569466635b9198a4cf1b2c933509980c24262960c22903c945fe080917ea2bb097c8ae429780760a5a8ddc513237546b61a791aca38308dc8e052bf821a0dc286dc22b21b543fe35f90fe85c30d0417048e981ee23a2473c50f11cd239628588e48c3b08bc30e48e18686238293dc05924f5461e2819186a47b08cc91e52238d6a488a836c24320d945be2ff916e91b3017c46c48bb81ce22ea95ec383080525162e68944a40f1e249034f498d463d227a9c7851ea53c561a98f14a5671a7c27683231217242c88080aca55f133c018845b22320bf2133c1c704cd440600e801f130f0be407084ce92e71a043c5493383de17e226fc4df12c924c60f785f70e461022485c0cd019e0be401884ce90c314a41ab80e28c47) (ReplayFast.packedGroup 6 0x36c9b786b704ae1c2c10a85f9012212e487e88b5102224d456f923d15b51c3657487850ece2c3438686ce961b19ec06d87ea95d307bc06d938915f92b5e2df92ac95a31cf499284cf0b6e007c2e69386958b45947954ab58daa1db47ed91f6953710b47c68772939314bc8c2430d8cd61bf4182830d259610b24a2c73d0aa21c3c4a28159241a0a1a43acac50d6a1aec35b8ae28e2721d45834635829e47fa2c6c213143a037411a8f4e8a834b3c216c66b0d250f662098ac0850f472c9b340db83de0f6406d82030e7a466c2ac85d30c5617ec99284cf0b6e00bc00f9243089e4dcc1c1924b038206fc25b913d0429080e0f783150e361c8c2a9855f23ca4d9c2048405040600740128f4506aa17ac9b9847d050e4aec9d091510c6e14941e981c1096d0a1e0f782870bf10c560f791190bf64aec957420383de3cf47998c4681b707bc1ec85410bd64874101873d23d2466c2ac80db0bf6130c51991cb174d080e18a8203158a1ad435d8ae284070c54560831507b215049da8203074717fc5b44203885a104c1ec85410bd64e9431a831503de1c8c202841908120d549b38025243a4ed47af856125fe47942a4872b0b1a080c8c1902d098224cc27b860b08c22e2c3a98893227623bc2df8bdb26a22f5a101c41303de4e94391840905ba47943958f5f0e1617e425c820322521d4c389866d07460a3c54d46358e361d943a7458d978a2edc3989340862b0c5435b8ac4862b07bc1ec93a50e46101420483550a8217ac38d921d276a3d7c2b092ff08320b749b3802523ca15242168635230640b4260874f12661d9430592b109f6118404883150b1a17fc55d458d8e5616344e48ab115d22b943978f2495631d4c796922e939327249128abc8b1b1cac56b8b4526462b4218ac413052a163418a8811114118d60f783d9274a1c8c20482dd23ca15042168f5f0e1617e425c820321fa22bc44d935723ed10b61ec85411ebe2bfc0f783d90a8248749da85eb1ebe2c341c4873f23ca4d9c20484050e9e009401691cd06aa10b458c876525fe15242ac902d01c6130427b8461156218d458f8b11161e2c52558cab5155e2ac4587c5ff244918d692985ff16262c3c9ca8a47163a18d2929cb0315f22bec912c5bf24a52c360f783d90a8248742f58b0d0e7a47a48cd85590c5e036c2fd9151098628ca90ec14b0146085a586c3d90a823d7c2f58b19276a07bc9d2872323ca102420291511e8a106438585f909724ee45898b0f247a2c322a0c1ef0a820e2439f936708123cf48e78f33270115060f7921d0eca4e745d79381246217ec88c93a5188e130c95d873d0ba61c841c88a1d244a4e8c027854104d948763b3921d24164e949c0c55327014e960f785fb2232130495d8636a43b07bc1c1929d23ca454438582350bf213b410a520d88e628ca386cf5f0f0a1d9c39d81ef27624ecc391870d0bf64464203808f09da182c3198431042a005c12e80e28eaf4874380470d871e0ff49d243d98f0a1cec90893b727561e143b3867b24163c8c2ef81ef241a1d5c38685bd072a311c39183910bf644649d184ed0c16091410b864d0262222c409857107b148362de83950e561acc0f79381188e17ec88c839109da182c9d18217048a04c41ec85ff241a104c7b28abc87b32c9c1ec89bea76f4edc9dfc5eb1e454ef633687370da64eee1578686a7730a845758aad1602291457d8aff055e0a442df8e64a76f4e7433d8aeb148a0f6c4d453b588ea13829d9d3b123ca4d9c2048405003a00940168355239e10cc071855325fd4ec631884c10bf1311e6239366a50b056c10c463585224a12248c635092216ca816c53920594ebe2188f5306ae4af29d6c57325ee48ba8f8c1ef23e14eae3c286cf0ecd4ea68658492a74f1c9c99040eb84ee03aa9d2cf5306ae0be29d1c213042a013c0b253a1a27a43c410a539f819e18da9cec1ef27130e0c9c4539b8da2182c56e5399918e192a9cbc0df0a8d4e561b18a6ca727230437e53918ab6123c22f538f86c61bf29c6c4b908c213da9c5c8bd0df54e2679e8f32a70f05949b953858c1a4bb2463c891118d4e060f79380a7074dcc0298216a2a310248a88404988f00740168c46a7031c8c2b09367003a311a33dc42f0cf52ea63028ba8a6ff1b4c5f24b098c0217fc584537d8daa1ccc3b6537b912623bc3b65379887a3d3a9bbc521099d4dd63008b5893c309ec4f053738426085c07e80aca6c318b48cd534786c60c42912c72501b628ca7a6c405080e48941c78f72988f05947a64c3d987a311a95dc0d10e154ac628d84c109ed4abe2908636a55b152c89d5225811600845ec520f9466100a8fdc02505160bc40714f739ee62e9a8f2c08b00524d9a8cbc5210a462b7288dc66d0da61a4a7b9c0d905f13d3650e84051dd308d41094e5386962fbe07f837097b31014203808d14652ed6045808d080d2ebe06380d104da47925d3ca3300662e8e0f5936695c32b8477486491ca52b8631f863d1c9d2b363208ed2946b394477386411dd528ce1c78391006528b60458089042d289e51383d907ba294a513c9ab07ae266a50ec213042e03f413647eb8fd62caa4f0c34b05f11fae1ec89c2827b04f43f5825093a7180490749a7889e133a43ac41315911f1e02f87c690431d3472f470f8aa24ab2385c0dd04863d3a33dc73f0712)) (q (ReplayFast.packedGroup 6 0x4f2e2088892a7930b3c37e536781f2141c7c352f18cd6227445593670ced1a469788690a78f0164187514989ce45229e2c62d21c14a8e19c92a2950b1afc54253c394f64f0658383d716654ee687885190b613efe118808b02163efa9dbc23103e94ece366836ea08b03e4822501b80ba406a9d8cf750585431e1dc90c6a757144485153a58a0a4e8e2c490a2a093041c032824320914e86046835301c54e76285844709090a2617d82f705121aa23dec0390f794236116908ca4931a9492453958bc63c8a9c4c0f100e94e1e3cf900a89bb1afc26e53818a2609cc874469d8c021a7208cc119022615c2744c3b71d11093e077824ea6ff0edc1da8dbc921719a4361890aa6f301a403387210e320f4a9bac59120494dbe35b8899115a45c49b3c42d051a0b741964915902624529b0c2ef25792f3633486bd11de23c44798899114e1e5c5e651078d96441a9accf6b05491e4e139879324fd45b6397916ca2eb0cf48ba4e2d844e38b27c4c3b91f114cf605390dc96331adc58c442d8d6e10b24c3d33d130d48be35b922ea44f1b24913515d8f12457287fc60121fd1dfe3c2877ea6831cfc586462780ce189a7dbc05f1f6d43b611090ec9beb03bc6fa4df180be37c2874c6811fa24932812c19d204a3cd446a8011000643a299bc72726b1362e32591631e5535c63938d708eff1cec3bf835d1b154c8e0858ff0a6430d448d4530181ba037c37852ff8116023c2fd4ca9830e32a2977c18707a54b660c293370e4644aa07dc0fb01594b3e390871907a14b2e0918216a577033496c52af806607ac5ec51e987121e92757c60d2039399e94e8d15846a45425d5c219042a05145d5431185be0c425d5c08b00652e865d08bbf0c0a2eaa187c08f23d10c2e1218404860f0c1c7578d2f061639aa183c30706060c3c69443079a2a0c1c73352ad89e24892929cabb0bfe2afa925c51b0c6d490e2ff9374a47b05140f682168d9f07b4367523386960bea912c5592465487680b85f886db03841b6520d86960d44355520984720632566cacd1c993ff606e8ffc86db033c1b6520384f60bf26b4cd69035e066462f51f7847204940c551e9889e00ca8f2c68d05c5473639183a8a3970f4c1e7823f031947260c287a52256466e1ac82c0a3334abc2fd46f586ba1bd21eacf6d07020f528c2c3812465459620783f6a28f130c27b499987e2266282fc1a320bd0f561ea83cca28b15840f6914526ee17ea8a2c5f50bee133c0f68f30a253103c5ab510ba0c20742882cec91cde0c0c75850fd87a6436609487248abb1d142ae50bb828a00ca7b9c385070e00ca278c38b1ee5035e03480d901ad014e02984f09f2b09040ec4f8d819a033c37a4f73871a00ca7b8c20d202d3d8e1ad82c09e9f082c10681da974317fc3008ba09e9b155401981470af13d2e05384fa9e7b06141e64c47829a0eb25f5c72b2209080e5958203138501ce031807297cb2d2420d8b269047208c4784be3944e29125dbc0cf01be09b25d3c2370c6d2e8e12e9300968f0f744e64b1f964a106c5a34b1584da08423c3c2771fd9035e03380d708760f32367c5610bed198e88c89330abe133a272c4e50ecd14ee3698b9489df16dc85d85b085e307bc2fd4091963e005c3c48629002e1e2458f8f69002e1e2498486cf012207bc1784433819a032c21e42f1802e454495d82590cc5079e12f866481232c7c00b80910f0e1d9c367843303ce1c8c2bc857708f611cc2778f4d041219920f3c0170f0e47940f384030a760bc41ab87810e3615dc23d84731ee514ee58a853a8867005c04887870ece1b3c58f84330c531c743a74433886610c400b87870ece479429d802526ce18a410491450af118a63c3866509de451a29dc7870a761974332862922152c7e00b85db01212c663358690962b009417c4b13869e10f2331c6630429024658980908cc71d9c27986629627005c38e8ade8a87226497740918122150a56dc73110da1db2048c091002e07bc79e840526ce102400e835515b6189412c89330426085427390d9074e0592588c85110c92c3e3c485e524092c363c485e90e9d2ba639f8adf8f12482256dd1e5002e07bc9b38f4b004a038c260862112652b467ca919e83cf10cc0f38404953717947914543802e1b3c98443098da60c2229dc5430a76038a4a2c27b1ec522f64358570916b07bc202486d90da16523f5c13108c215fa3d2c7451ee11c3636a83088d271b549be8f8d0d250c3641e87a486131b1439383091126234c99088bf11461bf4181842c86130c3445f8899115a47dc184842c8cf70cdc8e440dba5ee466200bc0db002e2dfa2c6d2031179005e00b80db17050c5606288850c2d0a1e94191f684070f6c5384091805a2e8a00bc0912336182c00b855903de1cf4143839107120e0c31593610c5e405c8f49379019a0c542c6818b040625145684315a33618ac2ac81ef0e7a0a1c8f485d7062a4c9426785b7003e4dcc05681bf04290c560f784c3243a28ca101c26d2745024606d8ae90122154c18a86350cf61faa048cae9072a07bc35b80db0e1a0c54101871f0e4615849c091e5080a10249b38f3d243a106416e8f4525fe02448fd84c11266182c12b8a9b085a2b7c5f58be5115e0a54385c89b233d095e5f1937f17d502460f783150e46102416e84050832479457483952702) (ReplayFast.packedGroup 6 0x330a40ac51128ea337229bc4db199612d42578cdb19a60ce40d382cf077212cc66c93a51092212c79a8f8f02ea003c15944db86c2124466f810300ca11fc1ad91df05820b148e384b5199a0074014838b19920cac66d8fa71fe60c0c66182d50b1228ec2d98f2722451246a4386d1108e330c40a8ccf0a6e065474f8ccb039e0cf4289810300ca12bc66990a3108a21247e98fb91e6a219c26d83af076e3c0c6688ccd046a0d647bf9413058e3324195827105aa0c0c51d8ffb09220fa421f44db80ca05d40bb8115043608ac116808b19a233741ac904901c6336429084db20893a7e19e851328fa1a041dc82b90ff61ffc79a884d1d3e05d240ad4870a2612bc66990a31092212c79a8f8f102a06548288ccb068e1a041dc82bb001e05d240ac4af02063ce47d38cc9003a495c23f8ccb0596506a29bc1031f4e040c2578cd3290e144c032801f0096332440a8ccb096a336c25990a319b221147e986f701f23ee443385350a6e13446c3863d19ba08dc29093772742522634491771999205616488150d02212c7c7924e908f45d466f81030466211c6678ff3003252240709272a913019481b8aab19963f44666484799be144ca438103038a12bc6698443090a3f4c43382330dee03e442354878b0252246618233290d52262c49482a90f040c0e290b7031952162c29483896a336aa40c0f300e951fe13c93588933111c2228cd50932334a780c0851e0151f61688c3128f7205c8bac4b319b1205e1679479102e45d2a3cc6810a263f4c7f3848700264932a3bc0f9068e0b444b954758a16141466b8cd9011e4122a39cf89198551c603c8c30a067330c8c99032a8df1da431b53fda3be33327e8c4af19a612942598cd527fa1a042218fd1010a0d1c34088e10a260ebc8358cc7095e334c2218061096612d466c8cdb090e03dc7e988671fae4294111821d1b0e51b666e946b8be2331240ac6810886144c2464253902a088412954698a1203cc16d86f7217a01e2a33c09d0431518602a8160a25344a45645265a8c22ab4a30840f15e9167e596841b169d16662cf85990e49168e2d185a91ee936966d2863d1b51369e9328c730346369a932c1bb24c93f8e0778fe2a8cb13c489554638e8a16d2a30c413081a2ae2946d28d1375361e26d8d8709ae336226dc4db09a6335a9edc33b20353f2e0798fcb27b5517e0ce8176a8bb149c7b180310925516e10f858902ed4a062829280a8b3044c7db51e781ce479aa2bc4d327b61a34a2ac86510a212f2a29c05702cd4f6e26993daa03f03cc29b901f201551460f8929ca89f1ecc6f8937f80221212746d37f1d194fee92f899aa4c717fc30189eca4bf29c412589e8a43b35ac07151f9825607d26fbca4526ae29ca6aecd5d24c6497a516c14d1459272630089c89aeb006401482a4975703e49fd4021a3ea0084044802b004e00640148161175605926b5c0d501a2023c045921c9a0f47e46b541fd9a0e37dc0fe8d749f47142c7d150ab811a022c8554d0983fa3422a26c0d3018e0dcaa25c0d1087931fe63f868d1921500e7e98486a26b02340459134872700c40178392a6d700bc2af92678bf6500c2fa4a1f8c0617fc50f501989fe13ec23084b920312f665ec82eb241d2f6601981f317b111ce23984c321b940461779267162f0cc407f80aa91773ccc7ae805528791ea63d488ba95b340448ba4a4994922c5c1488ab295334dac56c828f153151263348d0aa88f0424199544581e64022558c6b71561510e0c5802d058d5106399875108361044475543fa2aa3f6c65e543d85de0bd415153bb8e6e4eea978c36125e143f61e783d3047e43f491a818ca87717eca1cd2750be90c462078310a86f0e141d353218a524c823abc7570cf924ce2638932861708f4185543380ba50caa1acac915864b34563543380be018c62c5431844a0874625542f806200a4012801d241d50b6a0482d7281550ae2a88745030a16da436c54b0e621dc430685bf10d904f6089821f027903ee02380faa853014489e542780ae15da1fac41b06f60fd2a12c18503ad3e4e36b8f92a64702341ab9322a84707fc0fc8cf4a8432e545a8841b165d25ce2898972a83f1bac37785290f0550761ab82fea8331ca430388929adb35b46654d778a2650626b6cd6d03f635daa0dccd31996335428982732833110c8745417888609dca0ac51321d1504e0718029058d502601d9408903300ec805425384a61fbc40c4c5f833e06d40dc8c5ea8230ffc17f540fa39e0bdaa06c23b07fe04b27a3d1cf1e8d502e8088364a8130b5c0385407888e142c24354058252064aa01c23d03e950061208190a4c706ac1228d5d24c54ffe042808319ed4ff628485131a854fee13a8303100520066678cc9100233329fcc21f1fea05c29fbc085066e0c0c7c34e8987723a229fac6cb26114fce1eb8afc95c31e243324a3595c228d2835d06b00363fca9f8c11d1f86062a50eca1d0466084a904c12524114fbe28f845509254fb687d848727d700340098fb4a7d30d4481585b8a7cf113c9bb46e78a2a1b9a9f2c6fb230e2c629f1c4c70bf54f8608e818ea7bf08fc0c853dd830a07629edc5030a694f667b9803302820ea29ebc71f0bee17ec22e9376a7ab45b41da93cc8aab15542bb53d388320aa41e753d1915223ca9e7c4cd0be94f369668fdb233d)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1e292610e4a04a41e38cd1075e04141a691df0582333400e84a5292e3e9c66a81950302018c7cf54b1a3b252be16c8cc8a95b042482a541b999e0d6c377868922ee333494b928199ae111c25f50518a06111425e42758922331c07b847f096a12bc66d8cd32836011494086f720a2333a022c045088603dc282806310ce21a47e993a52146330c2c0858519ba477c1208ccd010a09d41a180150f720444a518192a90f111c24352939efe335a29bc3b71985136e2518cd48923040c2528cd50922337c26d9047199d136e26d850522e9136e2578cd309b6332c8229487214614dc4258cc31f1e4a4aa55c4af19a54a4e83581c5075e468c9498cc88937126c66c54a98946336aa53c3f103c95296115805f077e49747eb8fe11fce003c15d525d8012002c92e54a3843e0884a50ccc3293f0f1c66850d9878e064c09390d8a93b09d419f82cd056952660868cd90a0614142838cd719aa3374871c5ab27dd20660828c310212331c0868cd901ca03348718ccb1032525c160481981ca04146188109198e438c66580cd10323354a4c82c09033042466381051862067410f808500ba043466c80e5204a164440c8cdd0f321e74427908306863344a4dd09d19bd526607281051862043466c8109198e438c6658283050a00c40ce821f00ba033c24985990b02168c66d881919ba19243cc879d0f86220c84181770c3633441d787690865525e28185050a0e335c66a8cdd0b464fba871c21f067e1eb2826c195033a062c6614ffb866e0c0c8268ffa908f16042c888469d3f08b411482231986331466390e31d3e30c2a4ac02d2335524e25a8c30a9231f0c78183af078e330c0d18176a91f16ac66e548b8d4a17eaa3fc7ad1995510e34482fea083023c66b84b319b2194e2528f7f19a9129e032810501c510963b483af07d210bc2128cd0849f3374253858519b6071c66382231f5201ec1d7819500ba03941278cd1078e332c16980790f3e1fbc329884f00160aca329c22301ca033c06580c92072522c66c424f844620cc03d817d075e065402e80e50196093ca21884f199e0d141a4810d1996337c66c86530c82335c12a946b0fda51fc820424f810602e40008cc50842093ca46c3e916e707dc0fa44a799ba061403d884316e6331c03681db032a039424280070886402c669879f0fde52342538cd8a91b088c0ca948b8c8209525b9d18f04c6071c66d863d0b0a2dcaa3fc2d919920164a3f546b821a33640728cd320121e6441e9186a887088419d884e8ca70f1c668835b00f605f40c08067032a0ebc047852301c603943298cdb038e331c7cf9075a52e33327cfc221010a0d040628f9f106e07dc83a8421198a0fa40fa5083810a0d047eb465381ca148c036835b0b7a076c0848ccf05b64a5c37791c70d12200203dc18100ce06541d785010ff230c4329807b2886335428585132106335c66f8ccb011e0d6c0715443830a510c78ec49d19b1194e0c2865328863362329c7f9186214040c2818109363354a3585110a16144c66e8cd719be194c78e863719961d0c3ba85ed078a0d6c39286a1283d1fe60e487f8a90b127466a4f1d80da030406185010a5606140c08195075e51ac6689485198e076c32986370ed2109c41a879d1fce3c72a42c067231e420a81cc339067e333c81c8ccca8eb14743be86530c6d51ae0c2818100ce140428585110a26335c66e8cdf011e1df479386370ca601ea3fcc1c528d633643fc8cd1093e3354289881506ba337aa35c185288501ee0c2946b00f6076aa35d18f28871414a09c50319aa4fbc66b47f98ff2041c0ed47f98ff2076a841c0b501861404285851319ae337c04780e306ae0d446668ccf04ee0b4484182b28ff3060403383af0a02127c66a850b0a22144c66b8cdd19be023c071835b06ae0d446658ccd199e0b3c3fc946aa7b7071c801517ba07e45ea852c069281201c4664803504f200f4019903f19a53fce0ca81bb2006336a7bfc0f7088e018c281808700ca3fcc66790451efe214c4338fd70442088c10f821d19a233746618cc5024a429494091dd99b6072480150a58116140c37b8cdf1e4e45e4824c689097d3fce07b84470a06019408284af232a3fcc66e904923ba088410f821d19a2330c66281c90116336c79390a519be219c7e9939d090e16043408f07078e332a8eec4af232a0414a4180f700c6140c04390a510c6213c19a8372a0933fcc66e84af232a334c08280f70a0612d47d38cdb003642944338fd3273a4e942c08cc3048206327f9c4af232a03dc28186410a66219c7e9948527393dfe28180f700c6021c8228f7f19ba088c320884f10c63fca7bfc503088e3f4c243939d0b023f9c0328f7f0442087c10e8cd1198633140458f07075e0f1c6658681059e40f466f8ccd0efa3c9c1ff84389eff411403180870a0603dc4278863096a03dc2818cdb1efe4292822c335066e0ce466691dd19953fce28285331eff12bc8ca4e9f80c6333c07c82d7007601d43cc88431f523a7c665833904e651dc1598cdf075e14a42918cdd19ae46e49ce822d045216046618f0719893a7e66780f905ae00ec03a87a110361e6442185011476337c294852319ba335c043939d0b0216442c28cc319b6071ca219209078e3314668822727b528ee66782d701f20cf437b91df06ce0c0c66648478326) (ReplayFast.packedGroup 6 0x86c94c8cc7055a334411f823b0486330c08a8cdd0c82067c26d8cdb0b0e05cc3e688810b8d136e3d78c3111c6136a156cc3f19b23fd415687af1862426c94c8cc711c633540128ccb00c2086c1a280c50fde4a84661824119ba190412a84a3299a336a950c0251996018461f8cd91fea426c10d83451fae3f9c4718cd5077e0aec00784a31f6e435e0d08cdaa13730fc66c8ff511c633540128ccb010602e46628239047608f46618cd119ba52942c394a88f5f4a646638c3f19b23fd40128ccb0f5e020c0008009198a08e411d8cc319a2067495090d6a12b01e43cc87c321291ebe94c8cc7187e33647fa88e319aa0094665942d19be125c66987af068a0cfc6688ccd048652fc94b8cdd2012361c320909a8f5f30fc66c8ff5055a0094665821b0f5d50b661f8cd91fea238c66a80251996018410d94c5068e3f5c3ce92e3a01246ca94ccc3f19b23fd40128ccb0436124411982351862330c9718cd09feb03cc07b92989f57124466342ad91c633541568f9f894a30c2156cfab004a332c1a282b1055a3344a5f94b71f3d3eae4718cd51f563fd48d9c49719a53fd6a6380251996018410d803d201252bc3cc82af0f86213c0418009198a05c411c8cc29f57238c2508cd491c730fc66c80251996018410d80df01ba14144718cc3047e08e4120823319a2331466e8cc7068a020c32080f71fae03144278fd3106e218c7fa8c310a663eac2c28cdb2366337ca1686f30ed212b4669803d1b0e406c94b82af297950b62438443095a334a8d9cc3f19b23fd46188025199601844718cc30466331c07b850504723314041821b047e33441a28fd70f3a3f4ca6286812016001c24350eb85a61e2a7d5c0251996238c661823f19a20d1410d8239198a020c61f8cd90466331c07b824119ba018428280c5110a3f5c7e9864101be03747d5861a9feb30fc66c850511c6330c11c8cc50106086c0128ccb00c208cc66380f7047e33441a280c5110a3f5c7e9824119ba037c06e84b519b616148d98faba3761da43798cde91c730fc66c8505004a332c10d8fab19b6238c66380f71fea164466e8243047a33446628115068a0efc0418fb7033a524a7facc3f19b2238c663850501ee40946188fab2905238e61f8cd90a0a00946658491046208dc11a8c31198a337466880f30b22238a7d5cc3f19b214140128ccb0b123eac6638491046208d46188cc519a203cc4714fab987e336410d80f70c9206847fa81a1004a332ca2d90eb285930fe61f84b3186130fe61f8cd104863374a5f823f198608ec08a8235198e03bc254849d19a6335401e92a121e530fe0128ccb04360d1461f8cc3047209041198cc519ba331c04180ef1f56533c3f494c0a99f009466580610436213c2889484a983095431f84b119b53eaea608c3fa98a009466583bf068a086c61f8fab198e03bc3d64c3f804a332c3e58f8f05a6009466583bf0436037461f927f207a03c46648ccd199e4afe18c92bea97f08d411f8cc7033a330aa57d4c7004a332c030821b1f62020c6628239047652baa5ad1cf05fd52be8198cd0a85b0efc66853a581ea03c494cccc7092230c2875c21b047e08ec1218cc3022a43ac66e4fab846608c46618fab19893e7e11a823f0476331ca5a8cc285c303c419d942d08420c041818ccd07d23c52012cf9f004a08cc66382e118624e940c094d513350b860128233198e06d4a5780250466331c0778239198a08fc6688f9f0196037403887990f423fac40d94bf058e3c0c1388279199a332494c82e1200a333aa5fc0251f3e06044cd54bb807640a2a5bcf350f3e01e2814d1c71991009601294d09e6f068c6184999833e331a012ccc3019600740128f37274900968148c31198609140ce802519b6074c4cc502981ba0b04663823519a208c46628f9f05060a04666840b07e2297a012cc311f3e03bc0ce902919be534413c82811992333401d80710f321e843e1881b004a533c6684025843608ec012811502e540a661894bf205252be01d94b7199140a60ce8f9f297603bc10d902900e200248ed5029a98a01747cf821b01de52ec8148fb1198a0d2411d8cd0a74b3e7c06580dd058e3c0c00e8283094a3e9c66a93a509221ff29d2cccd047e08e4120818303923344662840b19ba336c1f8858514c93e7e06e82c5295e4e9466180cb03023e9c0258cc905aa3e7c66754d58372520a9d2d3a5295d534e0d09482a74b032c06e82c1058a007479bc3af1f4e06542488cc7096a12bc25284b319b6334c66a8cd928b63cdc9d254af81ba30c48e394aea9a3037416049999862086c13c8cc9007653444cc8cd1046a08fc11d8243198e330c08a8cdd01de161c0388f9902e52666618827929a20a0466682830832534c6638231198a102c4cc54d385023334618827929a2332401d80ef00e21e8440d94cfa532533aa68ccc905ae533ea5c8ccea99b08cc0dc8cc6a99716149d5861b2993221442454c799b6464c0db8233198d53160da8cc70466530e0d18cc2a983330c11981b5198d52fe289850909363352a5ece2d199952ee1d780dd058952e606580dd06e552de06e91c6a96b401c66254b3848a05ac66881d1076e26aa012c281199a09e46648581006200a4012926119aa16442c48cdd19b614a4793877d048620648e09475021d498629384929f3f45d42488cc701ee)) (q (ReplayFast.packedGroup 6 0x1b9c66e87790a0a140c66a90e319ad1de6093812904ce04946628227010600540598ccb00c2157406285010dce337478e86a199aa142c66b86ef0de61a843bc87248dcf141c288861d9e3a33522aec023004e00940728ff501c6147466c4267824a331411384190166332c09380150222008c013802d004a337c2ae80e51fea038c66c85190a36145c66a8cdd19ae1a043b5861d0b0a336c13388b710aa1b9c47286198d121b8466642679fea336428d8cdd016a1f6444281e10c3207dc31c824d04ce331a30ed1bd299218722aeccdf024a331411380b31996018404180150dd21edc0628fd71f1e22147e9855d0b021dec66a8681091a004c3da477b8b0216ac30e8cdc8abb04946628083002a089c0598ccb00c21ba43dc88570f6e221c7c7877b19ba15743408cd527de127466b849719b2461c669455d8ed610640598ccb024e049400a802d0dce1a243708ccd24760ebc2ae477b8166332c0308125198a020c00a82270dd23f5c7e987b71f1e00bc8608cd50d020ed415dd09f05751ba609381250a2a144c2878cdd19aa335c79d93ee8abb049466284190166332c0938015005a1b8466683b50ab91b8620282fe8abb089c20c806101060b741f8923b08162c8c3fd8fe7106e3f5c3708e2c85f3336428b851b0bf904be25f83e9288502f62b0812e802b005419a80b3805a0b0200ac33519960d1c66f80150dde332c19f8ccd068a334405983ff068e337c2b0948a8167332c19c8ccf004a009c19a8015094e30c41a28cd1004646b4663886319b20cfc666834719be030c059802f005a0bfc35184351f5a0e342ae877d0ef63374094926119864dd466a401599960d146688335004a0be421d834719be148c66b852719aa111c2948cdd0046218c66c833f199a0ce4667834519a2030c05e80b9022200bc00d802707d228cc1ff8cc525821f5c3ee8857097e461c3448cd3250e33241398015007612bc61842f9868e337c2918cd70a4e3354223852919ba008c4318cd9067e333419c8ccf068a334406180bf017a02e419a8111005a1da437482f905fe0c641f483ff1992331413992c10fae1f7400a883b0076186461886411f55218e1a38cdf004a147481c477b8ef61a8c39246178c7a141c41d849719a6166430b4615986218f42838ff5092e334c80485990f32220c30b459980d618f47fa8229044608bc6628cc719a2022c0dd90090f4621a47f884550a3e46b466784930b02147c01e863d0a0e3fd4804901f0f321bdc4418cdf21161da430a434380ba18f42838ff5109e218c7f884550a3e421418a42cd99a616f47fa852b19aa12dc03185850922428c6638fd304463f5a141c2cd0b46337414182850b32337c1408ccd068602142848ff5092e12946698c3100ba15647ba85af1986464c1168f8520112196284852b19ae361c7f8868d088a5152166c03109264fbc93085010a4a335c66f8cdd059a332c1408ccd0d1a1284252849719b630c466991950c7a1114a2a88ec859b149466e85010942129424b8cdb1862334c8ca863d088a00f447690d310ca0b344288cc9097a09ec3468ccc822b331c0728ccf033a087c1d7802505b63f1c41c8425022a52dc0b84115833a087c0888003022a2dcc7ff50d986b600941e3906d086633743b4877b0a0e088c320861b0b02436414282c6a53308ac02f8ff5033a4a6495087990f3a1f0ca2f81710b0200248db8cdf28ba3354282908327f94a867fa900aa53300ec94ad1d9199146de28483491fad3e460308277010a3fd416983b51f2240f46628fe7236e420c66e822b198604947f98078a3cb333466887991f520b4c85a509b8a261a04243509986964afa474c2d127110ab634091df19950116320822319aa14141568681199612d48ec8cdb1992532c02286d711d10ab6320822319aa110c28284871092221425a8cdb0b0a185a02dccd319aa110c2828063011e3fd40128521055a337c84c8cc700b6019408284a7206e2aac1a78ccb199a334434082212806420a02dc08f0a420ab466f9099198e335466980251862426c3408ccb23b20d3481b8cc900b6477c95482c1199a00b440c85ed24e2330a84dc5051fea06d44bb509999aa14147fa802509220424618903719961a041a390ea855b148466a8cd30a5600941a884a7186212dc84c8cc7021252b481b82ad19864a546655099804a14841a884a7186200f4221850500c63fd494b909d199a334404282210682406c7eb87b10f3a40240ca819d198652c48018ccb022242627f8cff50a56335c6c385030a653fb61a88ff09be3420c6664c3f81de06dc80548e3869e49ca3e6c8e519990dc61a191e4855b3fd401282ad18621f34665834d23b2477c91b82c106e2332466685290a4209c4180803b19be335c1a1868d05c620143ce82d900e91f361568c310a0a3fd403180250d02337c29483510dde42743448cd10f9a2aac0718ccd011609dc7f68cc48f9b0d140338cc304561eb2156c0250922331c8208f7f19ae148481b84a719960d443408cde843737c42424025987e33647fa88e319aa0094665821b0a0e33741208243047a08dc6618cd1198a331c1df82ad1862067480387af9e6a1e7c97144dba012334a156c8e319aa52a40128ccb187e336410d850719ba090c668824119860efc11b8cc7047a04547fa864903424fe210dcc3f19b2) (ReplayFast.packedGroup 6 0x5d466a812f1986020c1128111002a3f842c48cdb0b2233747db819500be1ec43ea90ad07e207dc8769065198d1ba609783b9198514d61a78355199e33349d282d11e01136e1698cca881704bc6618023004e0094205417582ea3c72205d0a9021a334481b83bf199505d60178175092604bc6618023004e14ac7fa840b19ba166c2528c312326136c060821f045608946638cd1198a46b4667849719a640243d188690dc214d42f88d868dc31bdca4d468b807a3f2c30ec5f119ad136e01781750926102c66e859b025e129461891931fea160466181110f5e05ca205cff5025e330c11685071f3e00bc0ba84930b0204bc66180150222136c0b9840b0f65136e09794c289330ffc666417582ea0ebc0978cc3005a038416383b9199505d60978cc3002a04440ba85010a4a147c28c8cdd19ae336411680871fea3f842c381e18942336a0bac12f02ea3cd43cf84a51862078466584db199e126430cd3a525c5136e016925683c3129461881751e6a1e7c3e58f8f002a128c26d8ccf016a078226dc12f0942125c8c984da87e70fcc03a44a385a223a41f9c005056505d60978cc307e608b410f8cdd198e124461884a3025e330c08885810b36464c0ba44a3805e124a1f9c12f198604440b883f31e6d1266250919287e7124425190d7198d07860978cc300be0054088802f09320d3c1a58cd1199a08ac04281e107e63f5a29bc7c9247512660978cc3002a04440118027004a038c25380e5021230c4663819d043e05c47db840b9e6a00049c342f9825e14da0f0cfbd210a05e20bec7db10724332097c12f02fa337c1a88ccf06b6332c167835d19a20d5c66690b5025e05f466f8125198a0d746688357199a0fc40f0811104cf099c3fb417d85f21fdc097817d199e0d34665834f19a20d2c666840b19aa0ed4470440b825e05f4667834d199601840f08125198a020c00a82f90dd21ec41f9cff51e390be60928cc5025e05f4667834f19a20d2c66683f103c20444133c7d503c905f60928cc5025e099c665835919a20d4c66683f102fa30c409382db0816297a0bec12f04ce332c066801b005a3e9c0be82c284cf099c168947d07d630c2133d3a504ce337428a82f9186251ec1f5c4a519a90be60f08061024a331404180151fae3f4c3db8f8f004a0be466a8681249a3d840098005075e12347d88581032a064217cc1e1024a33140418015203600f48d9426784ce1424289861c84cf01849d281e1025e04946628083002a00bc3db8f8f04ce33440f08125198a020c09780e1005e0be466a86811405099e0708355199a09dc92682f919a9078609780e1019a04946628015005e008c01380b1045208741138cdd198e33447938491235a0d6466f8c31199e332c16882f912e63352097c125198a00bc09781e119aa099c1148cdd05f316ac249426783c2335417c8cd7024a33140418127002a4fbc2d08f3b092e12742528cdb19ba334c66c8343186107860f08cdf04ce009c0118025025e038c07280b31996049466280150d02144c1f58cc7043a4fb21f5c0e5092225cc61842f98972049409485fa84cf02cc665826719aa12943504267804e009409780b31996078466f947d199e129c35041e1824a04a4097826719a21bcc3be85f6825f02cc6658061024a3314041801502222fe45fd850105f204bc6668619093233543bc8cdf0a52148c66e8cd70452111c0628fd70f721f647e9885725820784370939d097e12ec1f583f30cfe1a0c3454779999a3f4435044998c3202cc66582f9025e33342808061024a331404180150a4a147c2938cdd19ae337c11487b910ae239c24c86a185a630c230cc0b319960be40978ccd0a0201840928cc5010600543508cd50a4a147c2938cdd19ae337c114868d0f72215c30c46a18166332c17c812f199a09dc2808061024a3314041801502222fe45fd86a119be14a42918cdd19ae08a422380c51fae1ee47da87d91fa6215c33f8683258207849ce84bf09760fac1f9868b8b161a2c81d46a184ee14040928cc5002a493434087ff1e02213411486e119ba111c2908cd685f304940948ff505f104be28080b3199604946628015025e08a410e8cdd198e14a4292849119be3354618868121d504be28080cf0166332c0308125198a020c00a80c50f6e3f5c3dc87d91f1e3f4c42b812f19be1a8428f8cd50d021b84009924d28fa0dcc66746e18a02121a350c125198a020c00a85010166332c03080c50fb21ee442b812f19be3f5c7e98111005a335c37082ff07d24b0435046e199ae1404041801500c21ee442b86890c311a8666e852519aa1a04a4346198a0212fc223844523663352097c501022200b429385290a46335466e8cd72582111c09742678166332c0308125198a020c0938015022200b420c822704ce15743bc87d90d42140429385290a461ee466a8cdd19ae215c960844707e2186425f46a18ef21f64133855d024a331411384190166332c0948127022200bc01686a10ef6335c3c386e08ef700bc13387b50ef633542ae8125198a020c00a82270166332c030812702521a843dc88570ef21f6420c8111005a111c82486e18dc2529c66647b5824a04a42fb478780c21a24352878719991a863508cdd0a2233548ab92608d431a843bdc5ab24c11de6133855d024a331411380b3199601840418015018a))) (q (q (ReplayFast.packedGroup 6 0x1444285861d19b9005605e8cc5025e330c00a81110046009c01281e519ba01bc058817919be099c29480e3016633648c79059020e331c6678c31033a474a059c0b103ca33740bc8cdf04ce0be4037812f1986005408880b3198e087c3d740b3857602c40bc8cdf04ce079466e82f900de02cc665817519aa04bc661805f002a008c0138491264230c4667908f0816212c4268f8f0f46128c0b68078881705d466a81e519ba01bc05e8cc5273a187215dc17919be02cc66581e519ba008c01382bb198e12449908c3105a2333a15dc0b102f2337c13381e519ba0be4037817519aa04bc66180150222087c81287b329a630c20bcc1e519ba02c417c806f017a33140ba8cd5025e330c00a81110036008c013802502f2333c82c8cd90576331c10f90251862129c08285211f4e335c0ca80870f650aee058817924e6333a0bcc17519aa02cc665868103ca337405882f900de04bc66180150046009ca3e817d043e331c24890f1186251dc66c40b180de02cc66581e519ba02f4662812f1986005408885f119ae021c058817919be0d74668822b205d05e605880bd198a079466e85f119ae01bc0598ccb02ea33540978cc3002a1a04a5291c319a21a341aa8ccc8163038403781e519ba04bc661811101623fd49d28cd9199e102c1a8834b02f2337c66687c510a21de2037c0b31996079466e817519aa01bc7fa93a505f2336466780e108160d441a58cdf199a1a0491d8ca10ef101be0ba8cd5025e330c2c48cdb0b0202cc66581e519ba0054037821f0456331c66884910aba30c466f82d312e501be0978cc30166332c1dc806f19a205d466a812f1986162466d858103ca337400a81110a6a14dc66f82670aba26647db406f82ea33540978cc30b12336c0598ccb00be005408883bf0a6a14dc66f82671fae1ec47db879d1fce0aec240806f05570fcca49406f8166332c0978cc300be0444155878d00de524a15dc12f1986005402f8fd71fce3f4c0598ccb02ea0aec66a45378166332c0ba8cd5025e330c02f80150d0214dc7eb8fd31fce0aea29ac1e519ba02f466285350ef6333c06680b3199604bc661805f002a044400d8fd71f6e3f9c0ca878719be0d5c666903d05a23e9c618478782ea335400a868128fa0ae23bdc0b3199605d466a812f1986017c00a83510696337c6668681010a3e2c91d40b383ca33740598353199a0d6c66f8085002a0d3466793a5025e330c02f835919a208ac3dc88570ef302f4662817519aa17c44728cd68cab065432a91928dd3068c03c455d8a521df48e0453783ca337405e8cc50a6b021c30e42f98046009c01280e51fea038c28d8cd883cb0794665949503ca332c016877b19a205d466a8111025e330c17c908d1f7a0794665822d0b2202f4662812b00be00540168fe1210633341a98267058e337c1e8912b0e861dac4c241e58dd20794667817519aa14d466f86810a6e04bc661822d0b220054088878724ba3f8229bc17519aa04bc661811106960d3c6668cd1077e14dc846453583ca333c0978cc3045a05d466a8591017a331400a8111004a0d442ae82670f663f8429a8195075e0efc6638cd1021210d40f5826484cf02f4662802d010a021c666826719ad14d60f28ccf06a215740978cc3045a05d466a8591002a04443d741e5825e330c116817519aa164400a8111274a07946188491198e1de466f85350f5f067c3d94535805a02140438ccd19ae14d4352941c8ef34e940978cc3045a05d466a8591002a1a04a3e817c8a6b02f4662817519aa04bc661811107d20ffc66883bf211a418c87741e5a74a0792133c6a503e60bfa0f2c12f198600540efc22d0f5905f687d93eb091902f60be826719be02f4665812f1986089400a8027004a0d442ae81df094e1eb461841df84ce337c0978cc3044a020c0ba8cd500be005428085230a521ee466b8cdd109a111c2c8848482fb04bc66180bd19960ee4667817d017a332c0ba8cd5025e330c0118027004a077c66881e50a02141440a80e3231e30c44628cc683cb333c0ef8cd1274a099c66f812f19860894041817519aa00540888023004e00947f085810b22162466e8cdb0a523c9c3be9475238212d408741df82fa4e941338cdf017a332c0978cc3044a020c0ba8cd500be005401681e50f621de40ef8851199a0fa417f86890d4a4a020f2c17519aa04bc6618023004e0094280850501c63364083918f18624054663417d84ce337c05e8ccb025e330c112811106ba0d5c6688ccd07e205f40f24267817a332c0978cc3044a05d466a80150d02144c3da8267199e4e94a3d87af18620efc29a8cd084cf1ed40ba8cd5017a332c0978cc3044a04441a5834f199a33441f883bf04ce23823dac17519aa02f46658681025e330c3da83b90f0d1ed60978cc3017a332c1dc87af82ea3354289812f1986089400a808300be1ee442687b71f1e02f4665868105751e1e0ba8cd5025e330c0888023004e00940728ff501c6336428d851719ba237466b40bd805a02f43bdd3a524ae333a05ec1dd0ef604bc66180bd06a60d641a68ccd19a2333c1db8778817b04bc0ee802d01791dee0ba8cd5025e00b42898cdf06b602f6163838d0179195632a826c83bf05d466a812f1986020c1128111002a3f842c48cdb0b2233747db819500be1ec43ea90ed03be331c0fb90648ef3) (ReplayFast.packedGroup 6 0x1e6441e84bc868740d4665904719be1a041a18cd487e7413466343eb8c7a42f4a404343a06a332c8238cdf068e0094035849d0942125c66c8cd307d62aac1f98ccd19ba02141a143f3804a01ac5558ccd008a30c401e8cd91fea336c81a8ccb07e6023c9f780e30b560d3c8c991e520150fce66c85091fea0114618802519ae361c43284450d1a18e432484bd198e214c136879d032a40221f5c5250a3e337466b80870687125c66984a119b60114618859906850d9e3f987a0859b3dd4160404d809a3e9a0e4d48f19850686181836680b710940fa404587d6011466790450392330c2598cd90922331c7fa94830a0a087c0d0858900b60034a27405b83420fca022c491198e410402d804519bd016e2598cd90922331c01284a5059a4a4c66a4045895e334c2598cd90922331c2528cd5008a3dfc66e805b19ad07260e4917484eb4e9412a41c98392124466382750446087466e8cc50b5633547bf861c84eb072413a8ccf095e129c2438cdd0b56016a253c491198e194c66b448784ea333c2488cc7208200941668cdf094a09d466784af19a612440228cc6859b148c1a884a6839312446638015004a064c0c687f90392336c25284b319aa33642438f7f19ae14dc13a8ccf095e162c66e865f0b0a25d416683352511162e2598cd90922129466a8cc71efe335c29b8275199e12bc02d4537998e088c10e946c84eb09d41f544878922331c00a86410c92477466e4275a95612d42488cc71efe335c2828063208a3fd466d8649037209d412a8ccb0fda1fa41679479109e337c042907487db07d46624275a08a12446638cdb1efe335c221850500c63fd40dc83f319860fb466482d504ea337c82b91df29464fdc66643f3843e162410d43ed802a0194047804b04f200cc22d9271123d0aae282907e825f3354665833900c63fd42808015004a205c66f85230a52335c66e8087088e04bc3db884f1fae3e3c3cc8fd3090a211c2c283af0556336a097c015004a088c1168cc7198612440978c31273a212c4268f8f0f4601e41f9819504cd09c61b08cdf0a46335c2948cdd088e021c13880631fea140400a802517f22fec1548279050233246668337060614dc3db8fd70cf6201c7e99177090a121c34788470b1e162c2c890f719860fb4a4f453781c2009474f8535845a08bca5042838a6a149c14182c08a6b0d0401292368a1f0094292850f069a0d0491b450f89421494667850f092616042d585a31986464c30c87990f860b0c16083af06b205dc1158cd08a1f3fd40188441089a11546698cd70a06477c7b18ccd19be1bdca2b442587d243ba1a0c109198e06d41a092a88817418466e4341a3b2332401d8109198e043466c805d01ca0334a5182d900e21e7416091df292e3334841881929410be61388ffb199901b606691c719920d043cc8843019a471c66483410f3220f47f580b119b2141403680cf018e102c17c941a881703348e38cc906821e6444187c31fd61e740588cd90a0a018c072939d090a335c00883df2552042494b8cc7199a2354a5190831986436466843df9992033c0668ccf0dde4a5ca4443418076039461f8075198e0b5c0848cce85f30d6c2de8069002a00942c085890b0a330c66e818d0a5246a40ed42bb802a00942c0858919860f1c0c942ad85a20ce49d28015004a1e747f38079094606548c98267875e062a0bcccd3007a0b443708fcb19ae05d63d185bd05a20ce49d293ef092e1604669861719ba16ac661816d19a21b847c482250d1633120b6ccc3045640ca08ac03b067a4e944b9807519961e640348feb004a0cf48bb8973199a4e8466540b182da333c9d2851d004a12cc24e84b1095230c466a8cdb19a60b6c0dd80790886099c3cc8feb10863ea408a810b02ea332c0588ccd011a4c8c82a8179198603049d140b18216147400a8025207a431c1d78cc3032641542c080b1090905d601280692742471c3778ccd19921a248bb4115896630c40b6851d055a332c08a8174855b12c425981db198e05b46678c3105b64e9466d81bb00f21e647d4884304ce12a4669849d19aa110c28e852b002a00941568cc300ce062c0c683af0b0240f42428ccd018202c41d7833905b606d49d286d117f22fec15d8cd3007a27d47ff879f0f421fbc414881b04aa0f7c1b2836b0c06105436091ec85770ce40da93a5075e3bec664827b05b6017400a8059061e00cc66b844d010e33542858f870f6e0c0441c86f3084a0bda156c3b91189045666782db198e06d406693a5238e1bcc3778cc90d12502440087991e0620cc1d794a3022a0b84a504267a74a0d741ab835b19a2333466583b5059e40f47d48799096630c40f2c1bb00f105e6032806728e630c20bac02506b648da0b6c4b10a3a3c8c2dc412f802a00942c08585031a071c66d40c380ba3c0c3768ccd199202141a0803b1f6102d67f586d1004a0d648ef8ccd0d1a02d466a91c7199245dc66782c100520a0c46b8cd8817b1b2c19940b5907a2392059c83d0f9a111c2878843055a121a037c10d1fd9008e61880b50182030c03780b1004a008c1a8904a8163023c66b850b290901be034947e8047331c6188ccf0046140401280e300de02cc08a8cc71862008c05840b398620674a5940b18a021bca037c501212d008e1ad835d19964054668401582ea335405e8cc5002a)) (q (ReplayFast.packedGroup 6 0x64c0c6807b000a03943c5416d806a335400a80250326063403d8195075e00140728045186205b466883c719960b4c03c87991f52093c15b8005019e03343408cdf0efa1bca0b6c0050212331c01a8cd5002a00940c9818d00f606541d780e5019e03340228c3100ba088405a8ccb02da1a0466f86f302f2334ca35900919ae1e7494b8df082f312b4791416d800a03940228c31068a3bec6648109198e088402e897719a649ec2538ccc816b0014035c045068230c201ac4a1002a00940c68005008a01ac01a8cce80d701146188015004a064c0c68195075e001407282db00f21e7c41483e4806b04240ed4005808a30c400a8025050602d466a827119b2111400285250a4e337466f8223045a331c661803502f204bc66d863d28d100d622280b519aa00142928cdd045a330c0228c31002a00940ca81bb031a168466d4005888a01146188025000a330c116821f19ba331c32a80b519aa01146188035199611140028cc304563344012806b230633340f287991f52431a002c17904e233640b680b519aa01ac141803519960ce40228c3105a200540128193031a0ebc0ca81e50f323ea481e82b305723334002808d27de416c0718cd719a60d5c2128cde83cb01146188283006a332c16893a500f107260f28cda82f30724668844504e2336405a8cd5008a30c4141803519960b449d2849b198608b466e859b19b6464c03c849702f1126e2c0827119b202d466a8045186216842d58cdb19ba06ec30a41c9888a02d466a822b045e0722222c27119b205b405a8cd500d60a0c01a8ccb0672011461882d1274a00942228ccd0936334c01e837120361e64043800b1f52335c159851f23060ed4668449b816a125c66a444582da0a0c01a8ccb0672011461893a500ba02147eb804518620a0c01a8ccb05a209c466c879d06e2334c05a8cd5092a0ab21b8c03d29010d6e10f8cc684e302d4a42416d816a335478e837119ba0a0c01a8ccb06724e940228c3105a209c41ad816d19a202d466a806b0a12140c66f8cd7011e3c9a1b8c283006a332c19c93a5008a30c4168827106b605b466880b519aa01ac01285070a2a143466c8cdf19ae0d747e0435b816a33541ad8cdd0a0e126a1adc0b519aa166c24d80b5282509c605a8cd5002a00941ad827103190d6e05a8cd5002a009403d819304e316ac3738cdc825f071c0c641158d0202c205ac0b519b20a0c01a8ccb0672011461882d1274a25cc058c0b119bd02d623f8283006a332c19c804518620b449d2802528ee04bc2828cdf016a3334046835701c6019c661811511f201744278fd72036423c3cc8fe7000a01e40b782b2822b08ac1388cd0816b00d4665804518620a0c168850528ee337c23f812f002a02d4668835d022a09c466190bf0116023c6628cd7045208742238cdd198e1df49ed86f5055a1a2442984be84e308b40f0d09d19b9045601a8ccb04ee0214282804518620a0c19c82d1274a017400a8025109e3f5c84787991fce160403c82b3032a05bc08a40b5806a332c13b80850a0a0114618828306720b449d2805d002a009405a884f1fae423c3cc8fe70b0201e41598195077e04560c68cc2816b14140228c31050600d4665833905a24e9400a80250456330c05a82b30ffe3ea43cc88e900f2001c0ca818d0b02432205ac035076a332a059c04504e230c201ac0b506b6337c14180b319b20d4c6668335274a011461881151992078401a43438a1e337201ac045186200d4138cad9290100d648f8279006a4d620f0c04518620b6c14140b3816a0a0c0228c3105b60d4c666808506b233441ad8cdf066a4e940228c31093a12a466a8cd30a2600f403a901b0f3208bc11380b319ba1874662411580760b5c181940b00e902d60348283008a30c401281e119b23f0466b811519aa0b6c05a411583c23c7205ac1e119b201a414180451862009405a8cdd0a364e8466680b119be1a3408a9028816b142c04381e119b20a0c9d28045186202c466f833d016a52ec80d40b5808a30c400a80250a6a08bc1168cd1198602d40c587991fb907860f08cd505060d840228c31004a471c664803b05ae52043d0881b14760b04138923683430cdc0d041e185064e940228c31238e143c6648cdd00760b5c283834319be1bdc1f581e0868700942939236850701146188ccf088a12f466c834319960d341414343808a30c416984bd19b2333c222806b0686011461880250b1633242c78ccd0fea1fdc7d48fb90f320dc42cc8cd7011e038c1a8834f19be33442848f908b33162c664858f199a333c1a187f50fee3ee47d4879906e212f466c844500d6011461880250a063e44668834f124a038a1b8c277199e1114070851f0a4e335c66f900506e1163e2488cce8b1712f466c8ccf088a01ac1a18045186200942c587991f5252749278ccd19be149c555458b808a30c401d9480897b333c24e8445888a40d4665444599aa11142548cd3088602c466f84870a2643a49c08277199242646664445888a14dc6664445897a335c66a8cd9088a00942c58ccb069a48da2c5c343008a30c47e6884b1f1e0b4c3fa44bd99aa3364282804518623fd42228343004a023c81b8ccb0a6e12f4666453786960dca25ec33f21d5129e8418fe7247512461a59258890f0114350444581c20dca212c52b1b0e3f2c22294810da6) (q (ReplayFast.packedGroup 6 0x4c66583bf1df600d4664401380b6333c0098cd1008a30c415f8cc9007600140038cc30212331c0ce810d19b208ac072805d1e063334841879d2541016e00980451862016c16b82d100da332413c8cca80b700140728045186201740038cc319a208ac02d8fd71fce213c3cc806b19960efc251406b80260114618806b00763324039c279000a0334163406b800e330c668822b008a30c402e800501ca3f2402dc01319a2001c6618005019201146188015010a021c0008009199a335c02d8cc904f64f1c669806d00d61e643e181a321b501b600280cd008a30c416882c7199501ae00280e5008a30c400a802506e201c48c783f280b733440228c31000e330c0d18045186200240038cc30456001407283b700e5004e6688013199601ac02d8cd3002a02146668281010e335c00280c9278e33240418cc5001200041d78007198608ac0728045186201b46678073232602cc3cc87c3092a335484685f119b902ce0228c3105ae01ee00280e500e901ce0b88f99281101b60038cc3000a01146188109198e06740e882d911f5016e035800900020ebc0038cc30456001407280451862016c6678109198e06748ed900a80b701ac0418cc500120ebc0038cc3045600140228c31002a0094036918f198e06740b88ff70f9607dc41c805a80db0ebc0038cc3008a30c403687c3034605c2036c04518621e6416d837080d70ebc0038cc3045600140728045186201744278fd70fd23ef40358007198608ac00280e5008a30c402e8015004a33648c7810d198e333c80390ed198a52347f1406b800e330c115804518620ebc0358791199d01ae00280451862001c66183af02124a646634035806a213c7db87990006402a01ac005000e330c0728045186202140048ccd02e249ec79a8cd30f3e4022009c00705520f32003c005008a30c40038109198e06d40358ccb008a30c4169806b199600d40398185075e01b47d48833000a001c0848cc7021a336407280451862017400988fb207a1e74666807b07d202cc6688221068a46dc214884f19be1da47c685030d4a335a059c035030a00140038109198e0ffc108920727f501ee0358ccb00da3ea403983af207a33344418005000e0424663810d19b200d42c080e5008a30c48d28cc91df649fca4c80bf068e334466f84390efa1da466e86410c3501ae002806b000d01ce0038005008a30c403d8025002a062c0028007021200d402280b300da210c00280070212331c0868cd9006a160407280451862005428291bb273a337c66b9297199a0cfc0398223081502ce0ed85a119a901b60028007008a30c4036807b8682332a036c799008a30c41698013800a001c0848cc701ca011461881b500f1001e01a800719aa16ac66e85a119b601146188ccf00da332c168800501ca0ab43f6886700263364283863d0a66125c8ca8cd319ae05d41b84013806a001c66a85ab19ba168466d8ccf008a30c4002810b198e06dc111863f04e9001e667806d19960ce40228c3105a200d42c0807b0f32210c7d48007022a0ad40098488800f02cc66d80350b0201ec3cc8843273a335c667806d19960ce40228c31000a0394168897319be3ea47f580cd019200540128bf917f6336428290a32546121466986830cfe001c009844905660f7c1d793c704f633341d883b50f763344455906d05ca337491183ea816701ec3cc8fa91086333c0368ccb0672011461882d1006a16040028015004a167466e851102da121408a8013021e0acc0e3826680f701146188ccf00da332c168800501ca0054012807b1fba062a03dc0451862333c0368ccb05a200d42c0800501ca0ebc03d8cdd0b3a072203dc339008a30c416880050a2201ec1118cc7231e5204251800721921ffa03dc00501ca0114618805d02fa04540598cd880db333c01a8581000a039406380451862017400a802500f6062c3a283c7078a334419d82db018633540368799214a3fcc0da8cdd198e144429a918f0167423c000948080db030c66a8ccf00f620cc0228c31004a00540c582db078e334419d83af000a0394066805d238e33240368cdb20063374288853527ee46e42138ccd19ae1dac94b8cde80db0114618803b05b60ebc00281bb00da0b8466f94a30166463c66340c3808a30c46678025002a01ec0c582db078e33441e280350e8a0ebc00280e5019a031c2d085ab19b633740dd8535214a1e6441982e1205101ee01a8005019a06140618cd50b4e16bc03d40c3806a06140ca8ccf000a039406680451862030c3cc94090dda3322061c035030a06540978cdd008a30c466782db1fd600140668025018633448e38f03058e0be4664416d8a22210c24540c38a22001407280cd008a30c411780c2825f00d400280cd0b4a16b403dcf75058d00d600280e5019a031c0228c31002a00940c9818d032a00d466a816d199e01ec66583c707960f14668833b05b642943cc87a11066093c40d836520520c0419d8195075e001406780cd008a30c4012830305c23334a51828105ee331c1f4826328de108a03dc16d199e00d466a8015004a064c0c6807b032a0ebc00280e5019e0114618805d05520b4419c81790d02045466f810f04c604bc12e8079055a1e647d4824f056618dc005877d0e863f5c66892b9044e0fb20bcc16d199e0ce40228c3105a200d466a8015004a) (ReplayFast.packedGroup 6 0x181c28f450b8a1624a224ac4d320a10ad62f0849480cb019415a431b8636394a18fc31f128916be0e093f08b53173ca1545a78a2e45222d2c5232491168e2c293aa8b4301a49d0459d8f124b52127c20f049d166e04093fe8b330e3c8fd458f8e52232a2a0c6b70a81163635b8ab48b171d44386457b8d6a1a4a2b7c2370c4d150e00d914486131d4c18445358d8a24d228fc4152211145630091148a1f18cc9a1450d81fa4752277c0551ecd13ae02f822b0f6d139e38d929e86b30d6416244db87d60fe225ec62d25224c9488740b58cd202d497b9100894f3c3c00b44a38c1a106c792449b84f6507224cc5530c6912560a984790af5071e35f81c6891b1b5c5e692ec89171ca488b448989da4dda243c18d2682064a226d405214215e2224c4710aed05d63948174888b19a49dd42b18d824d1a038c0e7006e01c43cc87c31086020402e822d0a2243cc2c88fb1002205dc158848c885319b436f8686884f2dc409c8a18884b284435e8a16862f105c04a86091e220c5a0f0c36303c1108e33492ed27a23e5a205c6bd0daa150c91743f38d5e1aa41ab86f287db163437d43eb810a3fba1f2c10904d90f7e2db811d09dd0a2e17a828a859b0f441e9835905990f3631483a6879719a488043c98832182c96c43c78c0627e21e2c62d26710efe55d85bf157a2b0c2e283bf13490f0e477863d25d90efe2de8ac1146e1af43348f2315921cbc36b8bcd286a4bb420c860b0c7a4b6437d8ab71182229c9dd43b19ed643140a8905286eb16fc49143658d8a0a5444c881d26950d6e333870723fa1aaa1a1c07b0e3e4f8a1a0c72b0bfe171409b83410e5617fc09b881e86831c5488b40b58b7e02d219ecf7b0ee50cde2a28664860706b484442f98cd21cd438b42e5a8c6450c0c3919c85c31cd443b88891d050b7e4fb840f140d0b1e00e802d02c10afe1ac90ae8577033499f42b9a6fa3f6c91742b78eaa4f2a15ac10324590ace8408782827f15ac09f42ada902141448c42a980aa014410b4283a0864e72140c0871f45030e16f80c284eb11949d6412382464c1a138d4392025099e027932c849f03f4055c04f015508be7b98724844f1b244bd422380620bdc17e835713e10846338807a83cb00b400d82a283c31b0436b92832555072636582ef0661071e29786fa82f3055c0bc41b787020e9c895829d030e00ca0d0c0550096075a0cec3810f4905e614e801282eb181c09a911682e3023c29091a682db05b46b381af18b905b60cc81a3188904be0978da9034631d2097c1b5033e318208acc5f1b4d043e2e7912681871ad488d40c188ea15fa05fc46109724cf205ec6d1230102d62a584650c0a15ba059c2430c6d02c636582ef0d5d01ee26390b880e70a740ae83aa80db1b24366801680b71b347a540459ad2069c0dd89d8806b0d748d540259356273420d89ba80470ed4213401589ce44f400f9328800f1bac37985230d5d001627591d6800701140118003000a001c667810f067a02c2003c007016a332a003c007198601146188023198e067400180bf000a032400a833910c60d1c1a2833f199e336466f8cd1199a009466283ff236246940fb8cc91bea19040f04025800e330c0028025008a30c40118cc7033a039484a4025808a30c426d8045004a30c2011c003000a01146188109199e0ce4665802305ae01b46644023800600140848ccf0676334419b8ccd067a337c19c8ccb017e001c66180451862008c66a80350f3252442c082bb0b22336c2ae8cdc806b00140228c31000e330c07286e88047000c19d8cd1066e333419c8ccb017e001c661800501ca033c06380451862005478183c307924ea40d18581214a52443cc4003800e330c00280e5008a30c400180c1004600d48c740238006011402d8005021e008ca42405b800603040038cc3000a03940228c31021a336401ad47f004633540228c310a0e0d0a011c0071986001402285050a26144466c918f19be008c66e4003808a30c401a8ccb0006009616d82d9252a333a001c0071986011461881a30005004e1c183aa8007001c661800306b6000c05987a110361e647f58007198608b466e8225198a004c01a8ccb004a016c6678005231e01b46648073199a0a041ff8375017a4b12039c00501ca45dc0d086890dee45e466f406d800a01ae06691c68007004c01a8ccb004a001c661800501ca0114618805d1f62000c01d8fb719920ebc0394025800e330c00280e5019a01146188025010a020c05b800100123334662807107fe1e643e1908702e100d60038cc3090e00d4664827300d61e647d483b9056501ae01a8cc9008a30c401d848700f500d60228c31000e330c0d1806b199e121c0098007198600140668045186200940368035044a08b410f8cc519ba331c8c780b30f323ea40618cd528ee337c836877d075e10ec81e8498818700140038cc3043e331c8c7822d19ba089466284870026033c06480c7008a30c400a85ef0186334c370868a8187016422680331e5216a482d40b3800a03940229470806b121c01a800480db001c661800501ca01146188085010602dc6668cc523223e6a035c00719860014072804518620424663821f0f59016e0038cc3000a0424663821f006b03940228c3100ba403a009c00719860014072804518620174668822b00b6333c0848cc7033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e0f7838301ae05e41219150956b103c99b4ab1899a1aa2555c0a704292a660fc83f6950f014415242fda39e0bf2541c7271a1518ce3199313047649da524d41f0f0110b644b88a3085928ee0668f1e946708cc0c84265819e037c1324a25a27a199245ac389085e22d2198c32d066203fe07f8372943b482450e4a1580b2433a507d1f714391e4611d8ee880cf019c3c8462f80ce18ba3c5c0670f1513be03384ee82a7019c0a9477b80ce1dea0b8c06702e106de03381b68247019c09142e580ce0b92117c067045d28360338fc09417019c8bd4a0980ce4f1a037c06700dd00d60338034940f019ca324a0380ce2f624fcc067243927de03392e08aab019c2aa49f580ce4c8a4ecc067241d26660338fbe930b019c9dc498380ce4f624bdc067255d25de0338ba2861f019c187497580ce4ab24b4c0671e99258e0338f7289e3019c278495980ce40b24a9c06714652516033922c9283019c555493980ce460a49ac067235924a603390f8924b019c878492380ce416248cc0671e09038e03380e2921f019c785403380ce00ca47fd20907a123e6442910681233c3c83b809091d319a439a8ad0825b04b42fc48e785b6321234ec60508ca1af4899888b117e1a749cd81c691cb17a412f8ae085ff0bfca0e83550f010c461888cbc91c31b34053833091431e5c35e92f10df90c4618888a0917b04c445e48dd8d7a2faa46bc2ef26ca02c246ad20d17dd22de45b83ff27c5232e2949016916f1b24263909d0d5901ee88f89330e3e01ea419c06703de22dc88c8157106501ee263807b281a17e2462c0670c5e4f3c01948b780260e0c0f78933055244849b948878e4a2216033906e90af1a040e0417982f2220a25fc6cb0ecd116e42b84be88a30bac053888508a2116c86e488580ce4abc01983ff2595220e033893122320bac3174877846208241324867a01a186229bc06702ae42ea084c1090a6d219608e818c90c70b4c6ce4861a31a338a235c44308d521562a5848a8f9b1b2c35540c985b603222c7c6690a96163a273c7cd1bb1036605386cd0665035e1c188b481930b3c6454069859e31e2033c0d901920dcc487806712b2258c4c1894112a60abc928828d22da25a479183db11fd019e033894112720f5c487406780d2019c273937926ba035c79185eb24a92136a1e92bc90973a246ea83b51b69211e35a86d30df520ee113871f223d20e63e68dd690671c8c31782f50811208e36582ef2242101c390838904861d9c811910688031c94200940e903f474444b48198d521abc1ab940e8c530d543144817a3be4ae240ac73f243520068a08b188fff2a6452441fd9a0e07f40ff81f919e50c4640883108ff7350c77a84d71de1086e2c4944f001a086a3fcc081010e34023e3c0830f8d1fde37b89648feb034489a843a892b1a3424a47c58f8a20fc23647f3810a02040438d268fd303b407b8d0e8fbb17642bf47db88362d523eccec90b123b1a3ebc44303811f562c485871d9d1f363e685910b0e3b723e6cedf0b123baa3e5c6d31551070603185131fa901ae48f873f00d609e48cd891f00960702384c38107a107061e88381054901ae13c891f00d6012c0e093588c5f1584317406b809601ac7d3462f8abe00ca1e0c8230781173e5298a5f083629ea2dac1c1023a3f0c0c6442585b227d21e2c665046e197217cc72b0e6a0a4c17c916926650a169a08a0f050a16f47918a19142e284c39786d7078a28349c28a11179a27a21e2c2850b7a285c7918a1914261b5c3978a1113d22f3424683c925990a169a08a0f050a28341e28a0b0d2617ac2a58f231432285c3068a13270a1b5c47788f515b6204c448816b22de480432643c58aa6178c50b8f2314320a145069341141e15dc2308a13270a23bc44c8a11084a3102142c2851d5a282a142c55923c21e1450c8751142e10941e285b50e421e9414291c88b6b46149ae92c314010f162b193410d26283c39f87291126222c47785cf0e12152c50685d7030a0f142da8a190c163c943b6869d08321b4436a8a09259e089c50a45cf8e52158c9a08693112623bc50791170262173c50687cb1425173e9a085cf0bae06140ea81030c5d1f2e9c293bf14311f26300935e8f772f745ea860d17e51ede3db821d044a36723dbcc351b1d1ed6a188c65043e31223d9c6cb0ce20bb435547b18346066462147af9ac206bc62a47ad84ae2f9a3c8c08d10c11e36041903089431284791478b8cde19c40a945b58ab216d23c3cf5d1ed610da3bdc437146645423bcc46f228d079e3b281e68e8302140408d248aeb1814232857522011c5e2c285871ba903062f080c08e1b17848a947078e4e2ac20b3c5d5030a07540b3802d024247220b3c18503aa4f7402481668ddb281c50c841b14091ba607391ee8dcf28943018bbe8dc33c248d746a18e521cac5234693a662181c99d468f960a0f5c53c468b95061af4543467f8cf61af4329467b94f22c141ee89ca8cdb1ad45c5462f8ab22c6c135862f0bed197e2ac862d251e1d0486f85b48cab43d4195465395fe27141ee8a728b3f167c5c746298e3a1c8ca5a4627a4ea4edc32f461d88361dc230dc41b1171054e0a18153006510a63978428894f41dc2534619867245f230bc73126911856261936a86231aec18845cf8bae50922a1c02d0a8514d620985348a3f) (ReplayFast.packedGroup 6 0x2b1c35e8ac09af32d5c2088a1886870b740ee83429a4b4d4436f936f11dd331e393944898df131c1f94bab97561bf2621c46525f24402209c1ef198e104a11fd1f722a208fc2024be18c0a4d4a5e8c403087a100c11d8408979b11c45e64bcf979e310c0da8d78979f06bc0d58c6e889b08cc2264bcb979606ac0cf8d60979735e40cc8d9e834f06e40d38d9e8d3319c434c4bc982ba155259dcf9525b51a664428699011a32223d8cd9f077239023d7c7b10f5d1eb62ad934e84af2f1c2ff87ad04ae2f8459d4bc797962f245e34bb18e463492516ca2d175d1a8e06680cf0de51a6637588850d461a640698bb096972df4594841b16952f2e5e88bcb179d3a163a8937a962f133422f432d962e0cb232dc65b0ecd275e393872913ad3a0e36286bd158d39f63348e549ceb12bc8a74e638376375c0d18cae8377069c0dd8c549cc339840da819f18a939866cf81a318dd3956393931e9c9f47dc83e84049c97392c72a86f71c9d2f8636b8be09ca7311425b42f785ee001a5d8c66f19123cc43794ae3898a42e2567d1990bed2b2e56786c10d7e1af45654acf959e2b8c3638bb0959f1b0c3628ace9c5b1b0436289da9bf30cac19986cb29692a06661829b053a2a0263fc40f21264592346c68d18fd31ee63d82d905a6398a2ddcdf90b7531ee63d82cb191537e60e185b09bef0d7c0714df58d6e1ad454f47b985220c5a22dc45b0f71332e4b18cca9be349e46444dd586ce0a5a003c0070d5536a61ab82f699131aac356808f11091a3616782d30d1931fe63f82db1911369e6d382cf05a6329a6d3cc8d05b63a026c3cd8707720ed46eb4d87a2e63a2a6b6c6810fad32ae19f8347068a3ad2017c02f003e05824f0c31913c1328e7d9830699270b6c16c82d31cc120064008cbc8d1b328c655868d192535a601c80370005322673a8e851cf931fe63f8c889a871b541f64d258e42117a687d3010a5218da21fc0e11fbd090e12180b301c210fa685d3990e013426085854684df0e9c1d4805504dd341e306848c9a03125c1ef45758cd215d258cc899115a48bc9c68b1886970364470834b29692e965d28a4499c717fc5954cdf88364b3233ac6750e2215ca559d2e7160925ee9de8b808f2325ec3c88032955f2abc2ff8ab2954f11fc25b45dd8bba2a9c257857e99bb025468e4aa78bba15e40ed81d70aae096c0c94a9d953a1af4553492b92c60e9a084c0d9021223823c8c1eb0f221dea187c92b061e016a66dd3571bee0a445564cd99e660aca4c2c2bb1251220e07089849067484c4414413a42620ca1b2c41306c91236397848c988347d448e47f98d7a3102212c03b0849150e01785428c53020c3fc43fd87fa18a266bc6bd27c91e4e03087928503018c14042758d8609d2348c6b50d21261606a89848b3300a42cc4283807a0a0a09fc043027d09c62ac827084a703d41294023868a008a66ac6cb202125ce1a38972976b0e048e447bd83621ef2501cbb5140527665da89d8940b2c842088a0496f32e0c5b6916f16f12fce50c841715912fc65f884cf01be05a45f94cd3938617fc4df405780ae11f259fcbe516e12ce659f85ff16712fa65c285ff16dd1fd606987f496772fa42ff8bce966b2cd42ff8b3a99a329142098a368de33114378440d881a2d42667d37116012d165a28af887b30f6457f4befa6222c125decb4f081a2bfa5ddcb6f22de2dea545c6d50c2d29f65f78a8b0c0229f2542c765065928ae96d823f03b1288651085ff0c0e28aa510cbbb0c0628821a6c751069928be35a8a84944728bc5118603177928be2ff8607145d33360ed811d03b12dce5b98a108de314743784ccb979a0ea22f0c47900aa15fa224c5e10af217842248152999307c466485f90e460c2a664c1f10bf5331e185915095a30e0c5688f5c94cf35b4a118d091bf11d4e3aa875314cd0e8e1d18b7e98bf317c5084ba9975227a259eca13082e2b0a59bcb3d0bfe2cda662cb870bfe2dc2661c3a7075a055c4b145b3848608fc2d94a8192c614dc1d449eb940a181c59347c98f922a0430189ea98930e9c1d481e528c12ee62f0914e945311945b149ed93da181c6244a1f943e28a45dc49ef93de498c5454bfb97f60cb2650cbf1226d31d65638413160931960a9810e98bf105c56041e784be079c02982188273181c09c49ef8c0e17fc4f74ba9882e28da518c6070bfe28c2160d1df05812e962068a5e96a71d543a98b5295732ae45d2860517752e7e5d48bbd0c022e7a5d4c5ff175127b653e860913d9312630289ea95530384249434d8ea62aa2160c2c1069a0cb2622c0cd01c2151a61ac41513d130c69f784f897f74cbc1974bbfa56218da5cec0cf01be09aa55cc5ff0c022e7209cc4150272122a48ec5e1226e2efc8a74375a2be21b41ba813102d624724b4c47112d10b7e16f8411082e2ae25fcc031003e0a8a5f9d2770a422fc2144c2890d592fc62a9943a97df17fc3028a8097cf032c9cf4915922a23ba5e6c15d17992f7631b823d0bf523fe1c488ff08092a1e1968a87065d2f66a13857897ab42fc0ec4ab58eaa2ad218bc6c7062d2f360a4803282eb152c0ba4bbf88e2054a5d1c4470381272635f89c896e7105457f4b238ea223aa58dc7510ea62fc2514ca1f0c0e28a256cc3811ed62b4648c83a6957710641ad4179899a02c209ec1970279)) (q (ReplayFast.packedGroup 6 0x3c8c45a8381218a0a342ea487590ea0844565453982ba17ac791836f1d8e0a8474189a519b614e4389ccd118ea1c4c0f08cce8a7327ec29c8751181e28061b18b9a8a73395429c8669160127ee5228a7b0ea214e24d2c73f1d8e17ac79188b5916a0e2466d85d58baa2b1a45ad26519b62b243a88e411cfa2b0a1e3c3c715a6181c4fd47b9968a0d065b887b916d50a563ff85ff06820a4414a434194720a4c557415d948e05744d28340858f0e0445a82c7075607941e8d1cb1efa471c1e880dd031926961c0873f18923dac8628157162a22d61c090c51ed6055c0a29053239517565618e9f15910d0633d836f13860a842ea8f230682269450083dd06c62be42e28e6a8bab174c2de89c30cf619fc1b782a10e7e2bf445a84b517b228041b18c0f18f217541ee81af15f22bec2ff88548bab1c9c6698f2d0ba92f665228a6d133629d453785ff233e4bdc95b4afd8cf619fc3938afd068226941c483dd24ca2be457d8b01160e17fc47f415d8e7e177c7918bd907023dac862815d1d6a414c13f90fc97b319ec1c58afd934a0e3450083dd16020784583438d94f63a7c53a438b8e460e2c1c68bd90af215540af49a5933626944e381e1139902f616e866701790d066688a3714f6266c5228a6d0d8a1d441a04a01a66a2ab24e1ca7115fa0f744e14995932a0f745004a698ea229a2523c28d218a336a163c2c710cb21948cd92dd239521961e883cf29a2219214ac295148d01a66408c9300d231da640c2d505960b646404a1d90ca287278ece9f17013abe74f8b6b22be2dda216c6d30859184e3af91710dae4f348b6889711320d1478488bf25da1bec37e861326cd2f369f1911f21be08f48fc83d096db0e349774573970218045af40db81b615ca485c7270c0a242a58ec7270d7a23fa33ac01b17b21c8c8e543a18e4e3cbc46783a1113621bc33a4ae58ea23aba48ac9150c2d0f2636b872f0d7a49b41e483ec940f1d4436b91ec92d3183421143998cd20e6247fc7350dae23fa3fccfdb0ff124a672a83a1091523fe3068e84916b261c45a9264865b473c19647078e0e3cbca248b03052a2b92466c553159d1fae3938fd88a730a5429c87438fd61d0a3d2c2950e850f1e2ff83c68e871c9c9a645d5934a266c95589c6885f1d0c21788fe8a731b149aa419d876206721f9c6c9098e3d0c29c83f30e3e4f8c88f823d24950ff65b685ff17050b0658e8b02830b35d40c2426f8d9a1d6447081b7057a0ff43d241b7a2463cf41c582c082cf17540b3818514762e7446d82bd06663cf411a8928805f1d141c083a705363dac017826f036e13c67be83d2830b061457181a1140e13c47be87a4903b172c5e646798c0a2d9a1cdc813103a2264393867925ea0e6c2b388cc8aab25a42aa4f1b84be413a518c0a325a511de0518476813f1b2427d86a92172027c03348cb94621aa2262c4c500651d6605386c90212238406c8759042a0ba417690c3023e0dcc27d923f09fd17e62fc8bbf0e3e232a2fcc6c90ece07bc2fc4f118d9e1f1a785c4c508de19bc9c84e898daa45546a18e8911dd332e57184ee80df4c0403792f300b53286256931885eb27c48c082f500652efe26382f09197131c113893303de33244654ae380624c3202bc057096d2b46254931a87330e6478d48d78d8a332a2ecc2cf22d9109e8a985d915a102c65c38b71084e45bc5be407b898e02c446b871f00f52b4626386c90aa6429c23a910f27c608f45df4abb8da20b748c046e18d960e0c88182ef15750e3e8b886e1112d0a2e1c7828a87330e6472a457388ca15ca50ac6691136229c97d91708f731d4473e467186c61ee22e0c5c105410a2e338828a93a744d456848e98cde2b8a462c6bf13a5128e39884a28b830e9450a40d7a26a035a0bac5c102e922de39388e888a3023422847c7a426231203dc8b700f5089611287c68c4f047c31342758c0a09d2377c6ef283e148c294910c862f0d8c18b45a98aa21d140c285a9056a0b3424784f0902f0e4c92042bd857a0b021bbc743085e205c1bb4427884e2c1a5f8cca1226e453c2278bf09e0b06140ea4f0189524b7a77dc4af095a076c66694529deb12cc59d4a698eaa29a2096c4c7044e02c41f9852901be04b23d4c7a90dd10cc60ed81d70466064a15ed1df057a0cc2573c5c315cd37d60659396962b15648484a3d8112031c58a4a39947a17fc51c4a9d9bea2a7219bc049066d3bae8398f39065d3ba690183ac8393280c2378ee880270724009442d885a32f2225c44b03812a7e81f933c8d173bac3458a9e85ff473c17f4ef18d7e1af45ae468b8d7e1a2a5e6d1f5229e2f3489b4a3f8d821af451f4ccb852239523bac2c3123e50da2fcc4c727c617e438f8775044d22f645e83ac92171194485407380e60e9c14d8cca9dd71b0c3454337a0420cdc7d34df1855e3472463c1e51be11bfe32588c70dfd3ba63669135257a280ca2882e712b2451a76fd19f25ee45ba767d24109f91c2e38588ce99ab1ca45b44bd38e621cbc5e94b17962e00ca3c0cf17054e1e023c1d4010f05072666a804f03913b1e0aa8f6a962f18bc58b4ab1991202344428ab100653ad60a4815d006640fc5e44e9fa79a4f4c8b646878cd21a1a518c52907e51b9e51886e69d1314ac58c4b4d896212b47a14b49969a17fc5a44e419c821b043628b8c9c83) (ReplayFast.packedGroup 6 0x572060c0c10162057409b85d516ce18145ad8b851e1e1e145c382f9170104de09b815d0e7e178c40a87650aa644dc15a84491eae050c6659231065904de4e180c1816217fc09b8f2301820b3409c40bf881602fc34841398baa02c2060c0b10182180c24c8284826f17ac060c0b10bfe18040ae867b026e0a543c28f231e1e177c0604137816217fc30186010eba057439f81390e9e1d940c081370eba0e2c15e8293214e15cc1bb8a6a857b0af413c85e105490a4e33a91cb005a15520c0c99513d104e605885ff0eba177c09bcb6b06ee29b2060ca7d16120f744e740b18e7e04dc05880c10bd63c8c8628381170e0a3478e8b84818304dc058815d018204e47918b9502ba04dc0588ad907021cfc09c9241219643147638f6b1eda3c8479180c100620e540ca83af176a02d40c085b5096e492c5b583e116ee20942df860d10863bf4a038ef8827317ac09b40c1a18a0a3456c80311ed604c476383810e7e2ed405a816b03863c8c060813882eb16fc548413996e22e6c76f8b7c81830a343978e9f16de2dec5dd854b0b7e183490c40b5870213c438440b1826e17ac79180b1170e2e0453882f9170902c639f81370bd61d3c3b28f2302ba03040588b950e7e057409b85eb1e461d3c3b280c101622c043a8873f02ba04dc2f58f230e9e1d9406080b102ea158c5c986bd016a059c0c282bd04de47a45af840d08ca0e8205ac6bd05261d442b1873f16ee152c2df860d0e6204e42c68285172202d4206839f0712440c20c8eae816b1c9c1d08be1203a11849818b5e816305d41c6866902ea0d6c5cd86bd256a227c44e8873126e2d5c0588185057a47a2058c56306f202c405a916f16c604c4897435b8526158c3a882f912ca25841ad8b7b02ce061415e826f23d22d845f7890a86b71cbc3a886690a9616fc306835b0ebe1b0c1cd8879111623bc2c985950c9a192c3b88617090608ac07b86e5204d0d6e39787510cd239541cb87ea82eb29d453d856314f205d40b38185079209bc2978a6a818304dc0ae835b01822c040ae813706b603042f58f23071b2c1c17c8b04818317ac79180c10b520b365b78b7105f22daa060c2930bd63c8c0608b9516ee2dac5c987510e62183435e858d17220b3420687431e5d03062f58f2306f203045b782f916e10de65be8b7b05f31af41bb40c18cd217ac791873501822e6c35e92b5112e227444c8889126e22fc5ab82cd17321b4c9e4868681831d44306848d01822acc1cf839705f218d2060c66905264e9c72a8b970d860b345b08b55018248c41bc813105f3152417c435b826e0d6c2d48a6c86b729d409b85eb1e4605d60ba8a6e859b1cfc2f5874f0eca3c8c177842b0aa6001c3c591fe82eb29e453d86bd078e2c7209bc1750e7e04dc0ae8f6b218a0a6c14e838108f221942e9920b024600bc79182e50eca1c94540860b08b20b34333845308ba19bc99e835b17022e1c2468b8486b743141468bb30cee226445f889f11220e047b5829b10ca06241ad838d0b8a273429c89ca871b3dac0a290c50536193432582450a5612dc839806b00fa3bac10a83d5019a50421adcb6f178e071c5ac4175826e05d40ae41e194f6457c53741758e7e3dac862829b051a0e0443285d31e460e3209bc47902ba270c33f867b026e0d6c57c81e1052a1e14791920b0b7a10bc57d869d13522bd457b875519422654964817483c307841bbc72f0dae285446086fd05aa17621adc15d08f2291409bc67f026e0f744df835b0f0a482c4e0842f138e152c94689bb0e6a1d541cc435b8e7e19ec33f82950ea20f7414989c70c7619a41c4928d1ca904de4e1867b0cfe0c041d78a6d06b61e1414a8a750dae266c48689110b8a04dc1bb839d0c250dde39786690ea21c9c46983a109163954475888908ce118c2a687930d0d0d6e4e1873f0cf619fc3a7920b0b7a29bc1ad854b06ee1a745d2864525a224a4334899c8c8b1d543a98b4d14c1190e89d8711150511e60ae847900e70e047b580730062177c2388bc888f31cfc2ef8f230cfe19ec14a838b08f2078439786d71d3e285416a93928c770a4c1ee85399d3e271a23cc5df07163c8c14a87510cfe0d6c38790a70aa2453491a846108f211c424b92eb0cce32a444293771506057c8f88ba486b719ec33f89c30e4e0d6c1e3ca45073a14e21adc2950ea2224c4778a6f270a29d21a0c72f0e622a5214aca7b168e2c1a0f0c9c707ba2c020aec15d0bd63c8c1a082951eda3b1c4f78a230dce28840f083c6852b0d040ae85eb1e460d6c14a8cc50baa2fa40f08b6b0bfe2e022eaca6d0bfe29c214ac15d0bd63c8c1a0835b052a0a841b785a90eba14e42ea83631cd618ec5c381e1170118ee322863b0c8638f47368e69046e492a2eacb850c02180c5b093b5142d14e653d8a6f14e229e453a916b27090d6e92985a9157e2b1c5648ac3157a341c51b42958ffe0a54301849913c90d0639f815d0bd61d3c3b28f230a72175438983811eda067486283b11ed60a341e9813102a249f493c834111622fcc59e81e117510d0638983810d8a0dbc1e7841906820e346d3835b16fa16fc5c3435b9ae223bc9d387270ea2237c72a887306b62de21c6c38d14f11c4e3898cdb05421b141b787b90f4a1d446078a0114f51e963628f2f1caa19a45808b9314ea1e941b1856b1cd5175639f815d0bd6))) (q (q (ReplayFast.packedGroup 6 0x35ac06b805903de44bc0c48aab0e7e0e24084840915c64a9c154845109dd016608680d70d2611e41428d6b014e03641468ae3254e08440198059244e4cf425c825700422cd44008b3684af0a1412b42118d2611e414280d9051a043413d827904fa487c108836129723e8412b93450eba2cd459c8287166d036678786cd01b1043606b847681b31d6408488e101b22aac13794b9128204342f98747069511de23b93f30ba906260f78aab0212062457182a912a511de2ff85d507ae2be206bc3a317d2126c3498479050a35ac24180d70d9a1a4c3ae8cc5169211dc3998e8907fa029c91e86cd0eb20d0c14e829b0da22ac224dc69308f20a146b584830933338c5934483814e48f439f90c507020a6c5058a8109864cf223cd2430cf22d6a23bc41b169101be23b835100dd11de06c849b243d0d0e399876108361dbc477882d07ea0d0c1fb43b18762272a02dc05b124617d2233c8231261118e3b2809d288e519a22ec6a30b722fea187c6cd12b211dc18744598d96440c1778721000d114e8aa88f30f2e150435e943f1756350a224c7510e4e19c21cbc667072d10ee1c18bd083a30e0c0e842bd857a20e220ac585082910e630693150c2d10be4d889ad0a5e26e220ac5a3109221fc2e3440d8e522f9460d408b8e4e022a18dc0852161043618d810d09f5102e36b87331e12222496683b50d0d0fae0aa91cd23fd0f96360938e87bb435430f84e50cb90f662eb8f0487ab008421b438f8dbe1adc1c743d38d8a4e3a0c6c18d12ea062a1e7ccb50b0e31621e4ce9d0b0e36d21e3c0ef00f10f0e3b284fe837309140ca8021037206ac1e38fa700922f2c1e18d84878f032c25a81950042067c0dc81ab1bae41ec6c243c38ba606460c8818f019642da1d8ca1704962e1217dc01705f50ebe01091508743005c901439b8d7a1c2a1ccc7f925d90e5e360841707162aec789409f8d92131c5df893319921c7c32b809e871b1cac20a88d08717105c0ae40438a961cbc2ff860d0b7e185c48a8adb11de23c447a881310f622448b785930c9a010c46c84810f890dce1b98b11230d0de6028832905450dde06680cb08690dce28184d311d90d6e2d58f06867f1f0c42185910a224dfc879432d807a402ca2280ef1c850bc63c384371e7e0a92172c7d51ba216146e542e1846a08dc98942cd90ee399a163c7d91b8d0af638b84e6852b46241a780cb06e50a4e193836e851f13cc332426f81c240aa0e8cbd1069e4af20e3c2190526085a0dbc3e501ba49ca0cecf0325520caa0c4cd150809061e3c48f0e830b1c9c3948a8c83030d6482b8f52825b294c0b78a6e816b1474379402f8e4e1c1a010c02f0042255a058cfad1f420cba017c0b1025a00bc5da803115b20672017c12d01621d149058f6b218a01543c28765240e0e043a680b5005e0a3c1e983cf02c206240c08a810ab6123c81f9241267a0bc421c843b1f4e394a0c0c745162900be86280b500aa0e048ef8f7d238e476413c905322560374070832f02460b94017818724e23dc205ac7450aa23ca440e40b1825a02d47b680b082932a8c09cc6d525d102d609680b1277e04b4058873f0292431405a934115b20e047b581c3219616d481f84b70a5600847638a1f171e2e245bf8b75171a2da42df8138829302c49a080211d8e287c39f838118be17ac3a787651ed643141d8813102a202d41519279079e42442da827f0832152443a8149118e0d74003414986de2c6c0a4818117be2f5c2df8bc483032c6c5b48bd30e522f6c79288eb0dae1eea0a4c48b1b4e2a32058c3810e7e02c47b5814907a24312096cae9025904de13b833f07d504b60968137004206045bf865323c2175c5c687650f0a2e240c28b8f0e5e1b5c13781b716ba3bc420c852f07d90606096813700422dfc3298b75171217ac7918b8d171e1b5c9c2860d11de23cc47a88130f2e22440e38b5d276a2da42ff85bf260a45ba0b3c7fd03a104b609b8021025a194c8f08ead0eca059a096c13700421cfc5b98b7f0ca62e345ba85eb03021d3c7918765058e022c15e82951de201ec1f9812d1df61c7c51d8fc517990af615e8751171d0b1e3868c410aa60074794832c857b224c4778b89270a2e3a14ac66d17190a4e11883e4851f1d145b642858f0a3c3a0fec2e110d504de09b80212682194a0c0ca1b0e1a287a0bcc7c311b10596305922a826f04dc9df802102f205945c6417980422dfa0b2c137004205e41d18e4105420dbc0c080210bd605920c0c02114e505e609b802102f21c3424c8a1a82f3178c0108e4105420dbc539816587b22bfc5c78ac10e560a3c3a88363112644fc73583c31711057636091e3271d04e6306864b22c64bb209bc0210ca5031e3958a4a81171ca43958b0a80e719bc0bc40278d9613344658f10804301cc0109341004e3c8c6b540278bd60086039873f004e47d40109207016100867b580d1018e09b401040278e7e2b7c09b80731aea031c00c8fa701a20224013808b027205941368a3d132a07f416c891a827347d40394137922601ce39f8adf00e503063a8864281630e041638f6b10ca0a6c862407380e6030405881371eda1a4a09bc07301820574862829b1ed601541c080b10e7e18bc09b86931502490481f88650bea4cf49e2860b173e2ae42468ba0826f27bc53e8a8109862a7a039c0c100e6) (ReplayFast.packedGroup 6 0xe0c0358f2314f6294c6c382392142048c53a873d2272432c44390910b621d9453b8a730c163492032cf5d1e66015401f929d226a4af413d838307d20e540358e8b067601ac79180a900fa01946d38a7a815300fc0358e8b1b0e36ec529822b1b4e10847d38835032a01ce41383e080cb047c0358f2300fa08e48508da70e7a048c11a88870dd63aaa01fc0731e4610dc01f8f5d00d610cc799804500ca369c2d780eb039605041c191591eaa015414687f52222422c054813903fe258450b8b9312ca0abc36f86e30dca39147408dbb25d203d410f888511f20da417a89ff19ba2d820ffc7510dae1b545098b6b17221ca444288f905ea2b0c18b8b5e82732cc436b8b2e80e703ac7918437007e3d7403584331e66011403281410706456402a87f51b4e10dc219911100e6422c44288f905ea27fc5998a19172a4d8c6f84073a2221bd40548b9b0a762e62032cf2314f63c8c21b803f08660194799926f06ba011403982351dad01ce791806524de0d741aa80eb086e00fc7ae843300fa1d441c191591eaa0fa420c806b046a30b47558ec5197e09dc0788a5314f227a453688030e66181c18286c111d5019601f8f23086e0e0c075806b02722f441ae81ff13a601cc529814900c907fe7918437007e0e0c09c8bd106ba03ac8ac8f5d08663ccc02283e900d627fc0ff8235853e29e20ffceab1d8a3b5c03288671ab1062e1dc886682733c8c2198437007e3ccc8888045211604e445d8148827301ac7558df320ba3b5a075cf23086610dc01f8f33008a3d7402a8383222201ac7d382cd20fa04546d38997133e2684845899d0dae019675583b91be5011624881d0807f3c8c21b8433008a019401f80eb00fa496a075cf232222011484593c300d603aa01fc0451e464f0c888806b007e16bc84580eb81d604e40c580a881d73c8c9e1806b01d629d436b8eab1be60ee4529403f80ca011479193c3086e0fa4035823503fe2f8c07581d524de0d541a7803f053f1b5c53a41ff808a08d403581ff015108d67919111211507fe09c8f232786062e36b818b07ae2cba0c5cf23278604e436b8b0082734b94582403f9d56397c7628ed7007e03d413b87950602200a075d2e5149d00fe7558e5f1b1a35647628ed703fe00fc07540a9860e0d3c9444065808a3c8c9e184370866444420c806b00ca08d4810843d06ba0d3c0c58fa701520a7c14682f114762c3490387890bba12cc38c872d220e3c3c32e860b05d20c1c160813925c90c1e75582cf1dad0ba65d9808b1e464f0c4f682e91486293c52693d514950ba697282e91e4a0e7c6c642f19e4644440228065015208d421e834f031610dc14f902103de0bc2054c0451e4610cc8888065046a10f41a7818b1f4e0d74069843701520a841838795015a491412f83430ef5062e023804b06560c1c054ca37155a0f5c55b40459e4610dc035830d06aa0d741a78da7008a2f8c188818b0152006c1989139240e1d9451d834b146e005c35582a10e420c1c7a784088697028419740a9861a0d3c0548f23086e0d5402280dd06220a9414fc32b150a41a43a7850d0e3a4542054cf23086e0c341aa834f00d6369c022831103162f8c069835d08660a7c51b8307015202b412f8791068727c400b418b83160d0c14f8ca3146d0d0e152832b20d2093a188c06b061a0d3c6d38be3008a0d5406e92db22721d94543830d01ba01ac1a78da717c64b6c89c876506aa0d7466681db0316322490380451e4610dc219829f002e28dc4ff830683170154027832b0685011618680dd1e4600740168311032a062c02281150696057a188c02d00d60c341a78da706ba0d5406e8f23278610dc21991110832294c4cd838914560cc4188874f0e32166453a828d14e64f3434743899e464f0c5298733148a00b400e843707d2106489c876519124b9453b86d508a629ca1a5c03100520074104877a862300c4014801d01ba1e243bd820914750c36791843d24de08d40ec830c80d70d64954806b1e063c8c48f8311257a173c8828a37150a0f32188c91f255201ac7818f2327860c448828a3720ae0b0c77687b302910c460358f230b9e0c441614343860e28da188cf03285d01ae9548311068601ac16a90571dae3c8c1ac8ec906962ccc5968b31165e1dac246434b80d60b541ac8ec9058a0374161802d076e373c0c9873d254901ae0358f031e4639ac82b8e7306b239bc2598e710dee4b945988b9b160a106c95e8b548687329c16a891f18f90c4616d82d92552247c735430d822a0bbe51389a885d31b5c36a8aa08023162480580110f310a1e18684ba807300e413ecc3f1fca41c213cc05d1f0a30fa0b9c05d01de3e140b941638d4a3c5a0b0c16302c201547994173807a30fa008c8430f861214008817284af0e9494540d78e4e1af446940bf8cd6029c80c852b017d016634980590602035c00b8b4917d20ff42ea80d90745035e23c86c901ae1e143b342118f0a129a06bc47900b20c0434980d7042211e45a48cc5098e1b243b0841b06861b4441d86ad0c160b7445c8ff907e90846010849883131cfc1c090c51ed63db402a88870ab20f4206cc36305220c4202dc0a7244e036426386cd044e1ecc356871f0e421c6417493e300b6282c6fc410d83de0bbc233405980b2494a06cc1ed0ac24f8a06bc5f9002d01663498479050a)) (q (ReplayFast.packedGroup 6 0x111c22d40f58b021da431c805d008613448e284110d7e14bc06186db0dae1cc4306860300e6302c5d385210a4a309407a8c1e80bb104402184d10d7e14bc06186dd0db61b5c31c85810e6218343018073185201746068d090a32145c6108c2701eb111c7dd940680bb18e4125824d048e017428c85171842309c2238087038101762a391bf020e040460a8bf717fe0174859879d248d030e30687311e8101ce3b486890daa3a1403991c51a1e30aa039cc2f0de230a2021c04326da0992021c04312b6030c20886030c1a1cc40398bc101ea2fb2039c4110c06183439887690ea21c9c35e82e91d0a128c4458bc715ce01ca061c04304ca104430187690ea2160431c842707e611845c48b6b0d7a2b5a021c2650822180c36b9385163a23bc47a882d1026224402180c30ed2109c5b440c3a70a23bc409882d0c06104458e86d711ea22440218ae7115a09940fb83e90c1a1da42c086390dd60bbc35a80c326b623fc61786151ad6430461184810a16214c4208469183a11d404589d715aa2b64121840c85df4db45e140f58d6a1b5407a426584ca104430183e90ea2008458f877111de0ba45d642658c06104458e8b5c80871044301860d0b7e152c02185711532193208cc11904160992174c72720f10b368cb84ce8463154c7bc8bf0823308c408c42c180422f8a0cec91f03390aee14e884c853f00849e0425780424f0a090c12104ad027e04f85f88507008451342778c0a310a12ad14f08f108d63c49207045717a49a08ae11dea198210ec5e3226d07f6538802127e62caa0bbc6c111bd05a655181490f9504e601082b28233082c4c24105944e2f8c1ed8aea82071e6419640f98bce2cea07ac7291d0903ae9a893d1085103a618583ae814b0ccc54280a505d600ca05fc6d50d9a02fa072c0d710560fd2065d3df0f0503060108b2680fb008459240738e6218342a585bf0ea21ca4993885515ca237c7428f25044203dc43e8509069251642ca406580420bba030c5090635013e027811f041a057a024c36d1ffa250201fc41926c2167a012c065007e01ac79180250b9e3a2c0308caf00e63e7403e8e631d92032c02440739e46019401285cf007e01846578e51036a01240a6899a80c33c8c03280250b9e00fc03590210b5e39446c381b9132e0534024c03f1e46019401285cf009201cc6574049807e01ac7918065004a173c745806100923b2419c80f100fa39445298a7b122227a44cd8d870776055486f8a6d1c56181c10e83c70f321e7c3d0884f0fde206c12a836b0c2214b46c54049804a00fc03580c11f3a0122060c03f00d63c8c03280250b9e3a2c1ca8e51018234e4a5c836f02d20c048f589fc81830c949b48e6f06023754212407d81e20ce47ce90d11bae417c7154073807e01ac2d780499b0e294a012c065007e01ac79180491b4e01cc012807d1f3a361c59980cb140a03940aa8b3f13d62cc41b788db0b3e1af40608465030e2c92072c04900d6369c012807d01960aec93940cb829a0dbc0db93090f120c9c1e6402580d600fc02480731b4e01947918245019605340128115297241ea065c2451b4e1bb40658c8d05b206d47328025064a076468e90df03f63832065c2cb076a0b4c5908c7d234a32641f88c6b21be04540ec89aa809301941ca803f00d640842d780491b0e24fc4a180cb020a3e9c0ca814d01d63a2c7288dd70596087c73791a5064a129425990471a723b747738cab01d20392075c049019604147d3814d007e01ac2d78d8712863c8c59980651642408420e841f01d6391416584a5095e12cc8238e3f1cb2395c72d8e5f064a110c3f4885681d701ac02480cb020a3e9c0a680eb01ea03a407b84b31d4a354c16583251ce103d6032803f00d616bc6c38b211e462ccc20f841d009204147d38195128624fc1ca80e5020a12bc25990471de63a946b68efe81cb141407240eb8b5e03d407b80eb094a378a07ac4a509663bda075c065007e01ac2d78d8716423c8c599841f083a012406581051f4e0554593814d13d606544a1893f072a03ac07a80f90db62cc207cc03f00d6361c4f58f2316660e541f08825104e1f0c3f681770872095207ac1950a12141c1f088250f862cbc86d817703fa0462065c03f00d616bc6c389431e462ccc49f8065164240841ca84b30196107420f80f51d023a947228dbb01f203ac28284a51d3903d64a1893f072a0b3c7268dcf1da603dc0758505094a3b32075c19f01cb213c41283e081973a2c1678ec880fb39141698c7280e73a2c1698cae80cb00fc95e8f331eba0154032943d13c1019601f806b00ca3b2474083b514a600fc0328ec900d63a041a283b51eba0fa41ca8da7204216bc7268dcf0442067c039842080cb3d741f48395007e01ac032807d0196369c16781030b5e39146c38dbb21de067c039c0731069032e07280cb1eba3ccc02a803f253a047c89a92bd04f600cc1c1806b1e4629ec52983b51b0e393c2d790a11eaa4564646858101d60d6c2f885ad1d3a3a8479082831d2903ae754876b0d463aaa03ec06b007e019407280cb1eba3ccc02a929d023e44d495e827b00660e0c74582cf20ba375c72785af21423d548ac8caf024601f439e80a9a19616c203ec58106b617c42d68edd1dc63c841418ed880cb01941678f5d1e66015401f929d023e44d495e827b0066) (q (ReplayFast.packedGroup 6 0x1f5c42887b5092a17c462d409186de08843448301026d01f68d288bb13c100ee79180730042177c02c8093004612d425681810b7a00ec4df807d136626e44da842f050a268c1848b4d136d01f63c2920b07720ef41d9807d138202ac268852f13aa276c4ef8c13012102ae05589c5138e02464eb8091139502ae3aa8bf513760b6c8f393af182203fc5fe40918cd2152c45b878f051a22f203ec7852416270403e84d10a5e27544ed89df1826163a03ec54b138a38b418089d70f0a01f44dd8383137a0244624407d85221d5420787eb13be27441b180d902ba235c78980bd13b900ee2ef85bd07b603040cc819f07b600ec8b78871113a02ac03e852f16820f2c5a1407d87b61e1403e8f0f156d02ae409888b10e21e5c44e80ab07ca4e6c32640ab96824aac5a14095881e1d540bb403b87b61e149058b2880471e14905899b025a16f40c087850e76482c06585df095a12c425084b52866266c01d8c4f18ae316401181311eba357417080950c160aca04ac1ab0b7a1934446887b012a296c54a8a8f0ace1ce204acc61026235742de86810d06318c2ae87af076a295c52a85670b29008e25087850e76482c0658c590302313c53c852d0a62266ca198769012a09141248641025e02ac488802281570d1c1a280ab18c5008e9f680c50d0220dc63180230157427462a40958f0a1cec90580cb14f2266c0de8c4b0f9e1f44170889910262254077864d051a182c66c403b94f214b4298852f133606d40d781a3016600ec6008d9d1b66357c1b8803d088602ac3cc879b055a363c421883f055611ac236873523e6152c35e8871091622a47b286870db21e3201dc99b14f21e1490580c31132204c077803b29020d9c04a40c394f214b4298899b111619343059313018636846b182e111c6372419c80ab1b2a020c114901b006e3fa467440c39116193445f853112e614b42978371007a110c3cc879b055a20f441f860f08d611b48f986bd10e21bf4455833919ae406c48b8f43124d02ce53c852d0a62266c2508785241636d46ee8d651b460dc401e87990f361fc404a888b0c9a182c98988e31b960ce43c68d970157047c868820902c102561ca8899102603bc1468273052e3ccc14c8ab50165024e79185df00b212d425884ad0f0a008439d920b019612840c080730b7a024c305931315ba1b4404a8a79133605b409880ab0ca248840cf8c5c8157222c44788130f2e03d437d916f0d7a2a4a04ac0c9012a238c05580c319163a6c7498db9036a0cfc08140c385a6317465983b9033e16444d740939e46177c02c84b5096212b43c280210e76482c06584a1030201cc2de8093019229e44cd816d0c9604c4445888f1132204c3cb80ef051a3ccc05980f522de030c54a8a93108e2ad47878f43148103d652a8a8f151a2a240b786bd01ea1bea077c0ef23e62a3c8cf8a8c81eb36e43408de081df2a548cf8a92818745bc54a8a7f0aea2a4a059ca6322de2992049cf230bbe016425a84b1095a1e14010873b2416032c250818100e616f404a8093016629e46858a3f1e1e1a2a059c6d11ea6238c0c080ab18f602cc06182d318ba32cc1dc819f0d0226d2061d43319163a6c7498db91cee03bc0da8513043e0c6c3ce832c81670c641b740939e46177c02c80730b7a1bfc53c802103021e1439d920b01963c8c25884b5012a06dc04983b1015731c41698e42812700840c087850e76482c0658f23096212d404a809305261d9a04acca51cfe3734169809481273c8c25a84b1095a1e14010873b2416032c25081811e660e9c1d68721070a0e1c0ab809300d232946e680958346266a049c785052a51347a98b1706a21bba039c0210405018e2a883de80bf2e0c595897b14e101763938cd48087010c64f82d31cf5010e16788e6801f1044301860d0e621da43a885810c72010c26886bf0a5e01cc06186d70db61b7402e88c51e4a0adc46988df0946193c2e1841f10f220ac3f2885f049a43fc02f800f03ba0fbc0fd822501ea14542a484b90bf9003e306860300861afc29786390b021cc420884d100e6030c36d86dd0ea201744628f250946193c2e1841f11a620ac46f885f049a43fc3b486d70fca017c03182b710f207dc1f4800f0a2a138c10384b902e61f5ca2c85970202152486f85fc801f183430180430d7e14bc31c85810e621044268807301861b6c36e875100ba231479284a30c9e170c20f88d31056237c42f824d21fe1da436b87e500be018c15b8879119e07dc1f48093012a1eac13c800f015602cc07a85830202437c636849f1c6504066f2849f18c103d62cb844b0f1d02ce3a8860d0dba1b5c398871506fa165c3eb828109b902ae2a7837f0235018e20881f707d2018c04a81fb1c72437c6f6800f89d63edc403800f022e0b8c1fc406389a2138c6aa817321ca32ea02fc4d103ee0fa42c091c517ce017c31b85210a4a018c0fd84e308c205cc3eb87fb21ca32ca031c0630156437c71a8ba31c6102ae6f38ba31bc1018e2c48fb71c6204440fa405f89a2104411e824100c6366402f94591f6e081c0078117012a136a031c1f703f207ec1128d67015633ba02ec4110086134435f852f01861b7436d86390b021cc4306860300e61da402e91c501ea092c126824700c602cc31b8c17047a090420d8c09044a301a031c5210a4a309460f808700c6) (ReplayFast.packedGroup 6 0x2142a1800b0bda17c49f386250c3e121c6c88e17010a020c70a8a9b0bca44943758e1d1c4216245e3897912e225f42b5856504e9002e3c493f51e1e002c10580f680171e248ad40038f124fd47878081010a000c2cd87f3264a1d042f985f10ba24574695920919ca16444a740038bca0134043808126120c84689831d1a5a1e2403f8d4d0006353c330865d04b227d424e8d410b0a002c68d8353121d002e04380811a8202bc05d80b701720b24873817c80070204043804d0c524fd498483211a260c7469683010f1218e40fb823d001a34d40018d410016094c68682610cb2019c6a58d510dee29e2005c08701020b5c2528c38800718a411e8081010e353431c81f70016346c1a992c503d6000c6868fcf0cca094c2d082d7020e30e2001c629015e02ec05b80b900fe021c04082090ade000c676819b0435002e31c81f7010e0204164800b04a63432006c5ef06aa1d6c1ff873f1bf1002e314823d001a002c043808104c2019ca0a8d50809b4fd49848321063a1e24787800b01060204992804d19f208546798cff04b2098403092c519ea0b24080806727ce34146bb8cfc82034fd43c48f0f01ef2414061d3290abe17da030c26104b21e241738171141a2412026c1ef27ea1e2478793250be617c42e8915d24124fd43c48f0f264a174454d85a5258a4c94040895b0092253c026886119e1013604085870b2217946a240499a3e356c3408d468023004498487890bca030c030938302020124029820b0cc901269c181e7010e020404282190006098402680f71a4e30e48ef80490362346c69682d111f504063c485f11e0103de0438081010a353469485f1089e1a7c994865c80c303dc061895b0bca00447b59309072a18e40fb8081010a040410c82170006097c8fb810500c234a434f8f45252e4c9468e8d590d023512030c081010a01846918ce90d3e3d140cd8d1911f60abc47e406183660182082c087010234f46a68ced03360182080c5e503ee02bc0048083010a03ec082820b02024acc6b78e1d1c2a1ef463341058bca2b8403f913d2852007c6614101815e002404180870209030e2f2801101ee4c24011878903ee02bc0048083010e14fc902859d2766239413080c30202082c2769073020b38dc6348d730f7a38ba080c2170be213e2061c6c90dd6021c04084e909ea01346a68d4b1aa2000c61c8d2d0dee06c44f1401181ee4c243c480c30bca0044080920509d2082431440c3818603da080c20f051d030e0a687890bca0cdc008853f240a0f1425b8fe907ba030a008c7890bca3da40a6833702ae4c2431c81f702020044104810f0cc104061278a24802302bc00080bb016e020c0408085042a33dc3148d0318663e7434f8ce1264a06940088cfe81ef1e240418081010a1794080930909be03dc57088e50cba0f14130810510ee3fa467b86290bda1a7c9f39377224a4c3a082c5e515c209843c483c50cba2394082857f02224dcc10b801f008e12dc30f90c08223020408c80030be2021c0408d4d1a9634f42b484d912dd04162f2808701024e0c8eb85f1000635342b4914b1206066c676812521aa121a07bd30902021e242a2853d020a096412f8659022203dc78087dc81ef4c2426f8101020a097c4a5860501ed04460418081010a21dc7f48cf70c52040c34f8662820b15142f287890c7207dc3309229020a0834259810f8be2000405b808701023534686827d187104163c485e50cc21514914821901f644f400d85f10f12198411e90d5090e074c61e89008207256c0418081010a33dc3148f15252e33d46828681093a33fa080c53f11ca03fe063890081ef031c48140f58c06180448440ef810e02040428515223a1a52064c96b15362542051c6c909ee13fc05180c881db102c9c540c780420654082409b81da1354143809a809f05640a3804f018e0366800833281971c3c06585cb0042154439e8d012299032e5dc914d019612fc2388551056a3d642e591f50f1631943d980d90eee280c32f40d981961b2c7ac90a705da1ecc35784cb08b9032e06584710aa20ad45018f590b9608c2065d0a70b9612f47ac85cb214e008424b85b301b203bc21f80ca81df172c24b85b301b245347ac90a7004203d404680ee81eb172c2d984711eb2429c010815305d603be2198b130ca90366087814308e215448fa873d09dd035e2198bfa81973e048b090f512720caa064c08f0989031e0198baf02bd031633488d68187127461840c1805a006c33989f6817b1d5446840b38d7a111450a88a51182226437e82d5233d02ae9ea839d0ea2102c06b40938036007c267926680e71c9c06340618ad604fc2e488810f81008e54d93bf004500ee4e583db1661008e01080731e461cec3c281812416032c2ef84ad096a01640498023007602440db806110c6312a030c0910c820182048c091059e0b4c6294091989e0b6c6d7406181ee1284a198061015602446da8db3189e36f428282d9036a1df46d594451b6201f43ce8221210636b2048c35101ee1284a19873b0f0a0b4c1658c5918c23134282877d00fa3154524809118a102ae6df82d318c5018607b8245094250cc3688add015636cc62782d9036a36aca22807d0f321e746d6883d00c212543db85f11b6d02ae07b824505a60b2c1a38c5718b23134221868100fa426c4ad8c51108a))))) (q (q (q (ReplayFast.packedGroup 6 0x834023874d0099011e03f863d1af624040d8819b18e2369402380fb024a08e4111818c809b396c3fb8acc8073190431f8039009a48243a68d7d1bd6065c480404d8bd607540108f06807318fc32080390bae0f6421b931d1dcd00e631f86410ba635f448081a920e632e200fc69f000e058c0048951006a00e410585a70ece007c320863f0ba63bfa01cc009006a1cf400389510d4e058c04080391aae18f43208d591a22175c95d85f3080100e600480350102001c4a886a702c600e46888999044e311201cc163010218fc2e98d58806b00044a8896b0c1a253a00fce5d0c7a208200ac9930c1a2602004c0070012058c00380091e2a00040418081003e0e842fb91570aa601644ad93ef006a013c01c804d0d02005467a404fa4663c540418e111c4a38044a8894f05921834496404d854e48cc78a808300721a047058e051c0e1bdc3b5899280730a9c0418087010a389c3b59129009d00d671d8e0f0d0238ca00fc01f000e169c081401f8002007c0418021086e250c4a3896b083638a200fc0090d4e25444b2852f001b089c4a54009801202140418e210b36001c2d3836f1c361fdc70940098106021470f859b0012169c70d89510c7a1d3470e4009800e016c291859b0106021400a8e1b12a219046fd80fd0ece13b4056801f099d0006003807f0106021439d87850002465c006803926262b740268e1f00420ddc01a8dfb0b36020c04285a70012386a026c6a50f0100e60068001000e1e1439d8039009a3d4c02d802100a5016e34d876680a7008c40b859b09121d9a026c62d001a001c00080390efa008404280831c420afc701895b27de1a0470b40398f0a1cec3c086a51ea617b47a3400d800217c4989877f0476008421a40018f0a1cec011800703ee02bc0008087010a0034026805b041a082c11d876709be01642b1914d0aa618d42be8a1d1e8e014c6e28d830072392202dc04d000e1e1439d80230106021c0428e190f023d1c1aa805b0512137c2a9805880b7021c04180851c32001c3c28f190ecd0136003800d0f0a1cec0418087010a3d4c0268e191e2a1e046d48f191e92382413d88d51bfe388c1648910809b3d4c9898007001a1e1401181f7015e00040438085041a082c11e85ef0ece137c78c80591b0639242b1914d0c6a15f450e80531b8a00e675e8647027900363c2873b010e02040428d270c521e0400693131ea617bc78c8f49103100360408087010a349c31480210eb500263208950800f002403f80830102021400381ef225a0434314821519ee0bac173800d0a86016c5db89a70c4601fc0f78629010602140408cf705d60b9c0068663042a44b402c804d0072008c5d3403980fe44b40f78629042a020c042808119ee0bac173854300b6137c98793770071016e4bb814b09923cc2026c1ef27ae1cf48ab85590e4a4ddc315838312ee4c3a006c1ef042a44b403682110982130c4bb8537001a00e45d38237124a27e439e8f6f018248fa01cc1ef042a44b436785f723161c8c199893508090036065804c800f002403f8007050a1b3400680cb08e6154c026863508f607b401980d9038e056c07f400d800e0a14366800900b600340f480b1007201844b540398d9a0a1403f808701020214263922700721d6427d8d271a6a3c0c8d284ab0b9e346c69682d11871003691e807f1556085c3148109029a130c0064061850a01fc037806109862a02030c0870102019c6a8405b80b2001c1428009011602740f481ed00b60284030405b80fe021c0408085098e016c693835705da0c3a050c0070142029e04180851316263c4a488dd16050286043808512ca1ad434a88ab105e02fc5de409d81060204042862919ee131c2d28d0500c2019e4af86d512c9018604380851279013e4c692c71321001e0038059009e008c3c284df0ecd013e4b2800b12a1004636581ed0d3200c4013400d9502462a003c00900fe032c2a98635001a01340f481ed002201842fa84cd0996001c1369285009d001e2a980cb0c6a01842fa84bf0d9601340f680cd000e15f40e3846301b22822003c6cb02b21f1c34c82ed000d013e365826d01c608640ac804f0d324832030c6cb009a07b40f4855317ce17c45ee852904da1ecc10c81591561013610a9277046e2332006c5530e761e1431984bf05fe166c3f985f1027100260418087010a029c004800d00461cec3c2804d0ece12fc1918e19059a02dc920404d801a1e14004807f013a0284287876710660c8c31884070862038a006c95112ca029c006800b80fe020c042894b128e25ac30090ff0d7e002c5f58859127620ac01c83fb128500e67b5814503110036086800b1295002600487650f0a00e44a881e903da0134053800c809b027405086990d521abc17680671e2100e60048785014e004401c80090be202842f98f110e8e3ca201cc07f001200e43c285f1014213340268a8500c23c4205bc021072501863d984cb0b71013610580a105da1a9c0198f0d02564c2a01cc0090f0a029c008c951001b252c4b2800b92be03bc4b54009841a1d9c19480090bbe01641d684de801344dc02c83cd09bd000e0fb80af001202dc0418087010a18e43c480112612000c191800b1c3208341058d831c92179475f8665035a00e41288c970fda12ac3df83031d71002e9fa87891e1e4c9498483230106) (ReplayFast.packedGroup 6 0x76c6d381830e7a44e490387250eca01641c285c112c6014403282a904ba0774033806d1106151c24e84fd00f717c4975406d80860174518806d00df2e3c5148b7080db00540368b5516a20be45a7406d8ea231fa033cabf077e2b1a032c0510eca28ec5ce826b02160f0c17b80928097014c1d6804b219d018601083b514ce1bb202dc151123224aa029c007002e013e5828b0715fe0be4580401b802a005c08e812700360eac092816b000e10140278125024e00541ed8017023a006c1d589a902fe05ec0948007161a2b3a00dc11d024e006c01683a90549013e3968b0516022c1c57a82af009b337c1bd841b0781012601184370866011201cc023004210dc2199111001a28ac51d843a802b008401c80230029011e799807d257900e600b8021018e26a42f58f2315de2bcc57882f915d900d6586871d075205442f48789079a4af400fc0090ecd005e00b8f230bd60a0a00bc3d7004200565998b2f00422cc417c8b2c80271b5435a88f111e6229c3cb93c90851003e36a86b50c1a2a2c07588f3059e230a006c355011a25145ea4009864249e2003c023018e3c8c2f58064800b2da45b8848d16d5000e20b80c4800325944aa80051202005c00081331276008c4b58087010a001c40488a30d2a257c40888c91016226c001892f0d822444148867707a6112433386d100190006000894d002e000c49784170106020400489510f12176c4b28007101e1f941008207048a1824902894a8013005c001892f082e020c0408603040e1f8c4068965000f244400b8003125e105c04080850d820d8c1894001922200144808017000624bc20b8001010602043038135040e1f844379215129e481c1348951049617142e9896506de0d8c7264005800e24ec00280091285001e0028943002e000c497841701060214011891112d6001c3f187df101a20ac8b289471e660a341588964800f005c001892f082e020c040800712a2002c0988155040e181c4a6400b961a1c741d44007804625ac0028943002e000c4978417010602040428603040a081c12281311eba10dc4a3801507ea20c447b87711172253c305863f0c821cf42ac85d70b623b9c24f81da800b005c001892f082e020c040934112a2180c0028205040e091409883d9129e002c00380231eba25ac4a3800f12c9002e00b8003125e105c0418081268225443018005040e04c410e4005a682254400b87e110de00144b580230f0a4e5449d91e1129a4b5c4a740058fc622ac3f0886f0fce005c9a089510c06000c49784170ea2007c4af80051276002c763894d0e521f9400b934112a2180c001892f1eba251c04a8964800b1f8c4068003125e02040428004801704c49a0895100fe3b1c1c0815102822534442916f244a253a003c00101060204483893b0a3e2532001c00b0006008c49d400380020e540058785000e000c064400b800625aa003c7671e1e03d426f40038002000c00389070c062594005807b098e251c208800f129e1564138911f229a182c4a6872912b6255436b872f0d7a3a12005c965000e0004483860300061d444a590ff0d7e216c42c885d11363c24415838d1276002c4a386e1002636244aa400b8c06020c042841107f21c14417400780061b2c9848950800725940018007002e180c0438085128e257c20892c712a9001e4af80070015005e00089068017252c0c389508007000c4af894b12ca001e00089070c121ae40438081010a1a5436a80ef1166254442f8789240e444c4a7852b0bca2554398865d0cd60592001c7690ea2000404380850d9a3c3c9848951120e257c4b286030d6a1a5436a88af115622b444d88f3117e2a2c4a7873d0ab20e3449d83830006001c2e9877901522554295895b0c1649b2001c0032655001e35a86cd00fe255465e86fd051a0d840524003872207cc07440018006001c0008017125e2544010809f12961b1c300800b1276137c39589890ece1e144b2896b21fe2174417400b80460e0c209400987ae2442002c53512a9000601080050002001c041892f128e25ac4a88943081e106c1fb883111ee22e430e860b21c2253a002c00701060014305800b004224bc4a38943081e0fdc7fc861a800b00044b58947000200240028021010a10dc4a1841b1d65007e04380850d761a5c38187628013002c00f8009007200d41068005041600040428021086e391c6c08437010a06ac48085d71d6218fc4a84039800a002c0008081010a007c1ea8d20803f00540108942802b106c4a3400b800225aa002c0090002001c0408f1502c63ebc00582fb01ba07b42f982fd0e7a1cfc0c993ef12b600140248015263a345c3408d32802b34ec6a48cf10b222d2a002c00705f603340438085041a0014774913124ca01644aa92c7014d002e0008009000e007c4a880150d3e1d9c353874712ca00e406682f3000a17cc392812b0146002a01cc5f3281d00560038163002a007c0408d5b1aaa259437b836f1a61007e00a800702c6169c0038f1501021274024895a802b001c0048001003e00e43538163044e256c2f989510d4e3114200873d002a1b5c4b540398072007c34f800700120dbc00089511f5e4c5c04080470c7a1fdc697404781024c7469b4039803e1a9c34f800702c60024000820d0416169c3b3895111aa00e4023874d1e9e089c07d40478416)) (q (ReplayFast.packedGroup 6 0xae00185ce804f11841cc401b8dae510200cc00314f1005e515929c802b40fc767401380060b02008c0031335003e04680190056034c855800f01a2035431b400f97a21c8438e89f728962762005c00314d900060008612800f000418a400584d20452001c053000600843ba400380a600140108023086e011c7af80530046000c1f580108007014c01180030e9a1d2c90880108007014c0118005004244448458003086e3ccc7ae80550866011414683830fea106400387890e9e1c6439680110282003420493090d66002c2f88f010b3a1974021852b00de003c5c68b6f08ca2d82007c1ff07d9002e0298023000a0084888908b000610cc21b8f33008a1ac402b400780a6008c00280212222422c00184371e663d7402a8433008a0e0c3fa80110282003401c84090e7a156444384ef015217c402b400380a600140108023086e3ccc7ae8055051a10cc3fa9111083246848108f551ebe05048458051046a01640038b9b17262e343a8838f00062e5c47c8ac6800f014c0118005004210dc2198f33234212d47ae90211eaa08d401285af094a001c5b88b870b7e49ac5be400780a600140108023086e10cc79991a1096a3d7481080150fea3d547af81412222422c11a80250b5e129402a828d08321ccc0ff876f11e223cc453879707ca019c01a88f90076009c032805f1712003c5ba4005800e005c02780070022004c7ae8005002a00fc6c3800700420fac0eb84af00160ed41db8b3f1abe15ac6d9400b800a0054009803f03ae129442591cd07521c742db800b095e0fac6c38007003636c46bf8e870b1215ac5b2401b802a0abc1dc8b9516d62e044368b768017002c009c03f003640840098047029a236c3c483cd05264c22023c007002100fe00d84b5002600fc0e685e5036d00fe00d84b5002649cc1d682930cb617ac95d401b800e004400d8005000e005400b80210bd601440ec8d87094a212c0238aff171a2e245c7895707d60abc36b875100ba2da4303838b158200d40138b750b1236c490b803f0dd5011e00280150bd60764252884b1b0e001c00d805102ce04c400b8047160a2e6c5c9896707d61d443348b6f0c0e012c5bd8027006a000c563404b8b0616fc13b8b85161e2d82023c005002a17ac0ec84a51096361c0b38131000e011c14f896d172a0fac157866916e2012c01a802716fa160c2df8277170e2c3c5b1404b800a001c00a836f15920d8c6d783b71cf1011e3938005002a17ac0ec84a51b0e001c00d8051002e1d4417c8b0107d62dac303803b15862cf41b182910b16112446b8065072e2d7a01dc2f9002e2c041f58b6b12ba17ac01a802716ee16fc11a8b80804f1cf42ad85b68037001400380170022059c0a6804e802300541ed80210021004e002801501220ee41db807c800b001c00a83db00420014008c03b139a271417c89c6800b014c02580110036001c00a80210bd600141b094b9289a4fa4023819322721d940098065006a009c305804d17362e4c15780ea809b005401086b5009a4df436a833d11e622842cf404d802a2e3c5ca87370da602ca01ac01112560a6c4c140278ab6123c97540138f662ac2008c29d23690016029804b0036001c010802705ba02340029159188e053454087230e420a3414e8321063e086411982170326004424792eb00ca01b4305845f08c201ec0098b8f085a2e52009c01526fa0ae40098b88800b009c16e805307d6001c02880051eba01840e2804c800b009c04682dd0bd6014c02583eb000e005401081310b5e0544012805b00d2320401883a50642013415d929d006a019478380590e7a1eb409180a9039240fc333860b0086001403dcb9b172634945c640058af600145c78b630aca036a026cc81000e014400a805d02d600840268b3f0b3e5084303807f0d7a01ec8cf8b571af2227405e407f8fb62e6a026cc81000e00540268b93055e01f664182db1cf10136028801500fa2d3c5c48b8f055e1cdc026407d802a1af403d8b57172a35e41bd881f22e101ee00a875105f22dac5a8860708220392030c053000e00547ae83ad21be0c7c0308cfa80a3285c50c8a1105f2284a013c053009617ac00d800700424af46fe80510e461c741c2874f0eca2a1419783a5053a00cc013906b096612bc2528bb100da084c3bc90e480db01ec783402780a6001c00d804b257a01441c280211bfa17ac38e874f150a0a7401983a50eca0cbc58687210e460cc40ed8183091e4bac07e826b004e1bac032835f02e21a32028c0211bfa0fac8ac83a9074e437c2d781bf02a2016c14680510d96221447487cd0d462fea028c05d0bd61bac032868d089e115425b805100b2169c19786b300da1d2492040518042481c58780f90185012e02581bf046a014202bc68d00c90146029804b029a0dbc01085af00d20fac090815124f2100c16f82a304fe00a45fc8c810386009400a8e4100ba006c003805900ce0144036805717362e4c50b8b8d0ea2000a02bc36300fa35c445f83e50e021b44295918100ad01f62cf8b89055e39e2036c01516a6224c46888ef113a019465e8b8d169e2e2466f8b8e80cb2e445c58b9705f22e62028c05100ca064c39e822e80cb037c0c1849280a3115c06f92388097014c02587210751012e029801b000e012c2f5836f075a2fe40108f5d1bfa39041f58331239a) (ReplayFast.packedGroup 6 0xd601a832f13e23e9201bc02301ba02d406f828d00063e0c18f917f06023224000402d858a0b0c06e802d032500ae00a80030012266c9f0808100d900a66588c9d0dee32b200ac775000600544cd8009005201340158245000600544cd83eb0012001c021402b80120054001899b07d600a4015803715120124026c5eb1bad01260048d610b7a15ac0eb84af1ba500de0118009002a000c4cd83eb005200dc019886d001500ce0018a7a805700dc01480091b3e000c00a899b07d6001c011814d039a2e7451d8025174e00cc6ec802b02ea2a5a015c0230c1a29e4379802b16ed00de001800714e100ae36b9216805300a4001801513360fac004800700460e54122802b006e010e2de81d5026229c4022800b22be00ea015c00314ae296452e805114aa20940bc915e8053001c001801513360fac02c8009004600a40158029006f000c00a899b0bd6361a014c029000600544cd83eb0012001c01987b1000e000c00a899b07d600cc1dc800900462e7451d8ba71d1a161c54b8a790de62ddc36b8e8e8067295c52c85bf14a900a60018015133600240038023029a311c8ac828d0e461c7401485bd034207540eb84af04ba129453c9091145a29cc01a8bb100ca0af45bb93cd152d00a60038003002a266c1f580590012008c014802b80562962014c0070012000c00a899b029a00a40899159070e1c8c0fb8023072a361c1dc87b1039e320c019820b00d500ce6b4813b1a2d00ae52b916714b900a62f58d84802b000c0968195001200540dc8d9f2042468c1d64015801230146018007032a00e400180231cc61ebc0dd8e6118aa09141348bb703ee082410791c11b26339c6cd803701ce01d43cc879b0fa61e9c53c81e30132025c20789c88023008c21b8f5d02a23d7c0f983831e66001c39e91e10ab21d9479484ef2122221c920804f0085002601080230056106495e8f331eba01540088009262d004689a8f5d08324a7408f8f33257a09ec02a8033051a0e0c003831f11763d44004830100221d1c505801504aa00a200fcf5d1e664af413d9135253a047c02a803307061d1c92040119eba3ccc20c801f2579001e3c4807b000e106400892bd1eba007e02a801e80230084037800780222c3438e92070f12001c11581cb0751001e008800700922c3490393ef0e3617a41f5802100f61e24115804d17f2079419880550ece49e495e90d10bee196425b84e908f9013690387890456098c12d808f004201ec48f8023006a12fc3b384c90dd60a4c1908df68093001c0088b0d0e3a456438d85e9004201ec90387890456096c13192ff0bf617d478386590c42075c0d0862701c64af41739278808300f48f640078022008403d8b0d0e3a1cb438c85e9240e1e2431c8023009210dc888908b07d23d7400b80550ece08ac00481cb00be001c32e85f10d62182c02a8009123e000c01e804d08c212dc860803108822fe41bc830100a6019c0208ed51d8637bc0c58d5680830dcc61d804100c1019e0018de91da23b040c58d5080a73a8c64883731d4d0136359828d008a3cac47788990cfa29ca022c02314f500f6011804b02d22a92003c021004610dc0088b0d0e3a01ec7ae80550f121d9c0048bd1066a4564903822b039617a400b83e92222422c024891f032a0a3431c852b093a12a429f82670cb250cc001802514f200f4029804d00ce3a446428db31d323464022851301ce08b40034067800601a40338dc11d6e01c464a4069986e33a407881de809b0b940268a9280cf000c30c8867100a01a43ce86e880a7000c7658ddf1d763a5c0c58d3e807b18e400881950bd2008403d8b0d123e01240119111211610dc1f49207002e3d7402a87890ece002411581cb0e3a12748ac853f04ce1964001802500ce00f464d8cb7191e505c660403d80060e5401e80770f3e20a4029406780061054033803d00ee1e643cf8feb10fe171c1728587079233ac30c8dc280cf000c1e78c59190e0ee452b4011804201ec903802300224f7c21b84331eba46842f2806700fb0e0c43b805e8023008403d9207002201f4040c07f032228cc5e7407da7c201f203fc7af23462f2a03ec5e5004a398c81081a680f71e242f283cc80df008c015406d831e4f841c383aa80d717ec2fb8521174e442a00bcf5d0b5e0e0c7278f9d1e0e005a034cc5707723212017c437005d019e08a801080cb05c406e8f5a809f44d40f881f3006611bc833804f12b1018e7858034801f003c8a6402f80560192007c063272a3ddc035870f08e211843c4806701961cf403182a106de154431a898726da2b2c01093b1092e12bc03485bb0f92003c632828b069a00bc539406b8e1e1e2403380cb0e7a018c150836f26da154431a8987159600849d88497095e01a42dd807314f21f2453485cf0c16234c78482570ee622e436b8a5a80c71cf42e6802100c5019e2e680210e7a0fac8a6806380c6125c3874065946a07f202bc7230bed013e173842b00ae41a4146936d00b20c04014c0030003008c53c8a75069a29cc53d890d14e20004027400f8052003a030c5030135017e0118e6680bb0084035405b804610ea02bc02303a1014e00183e680a3000c1f1404f8e4e0e6a026c6bd0ead012e3b48148808f0d04591404592fe16442c28dba8087008c0e880d6807f0e5412b403b800629ba01cc00314e1))) (q (q (ReplayFast.packedGroup 5 0x5400580590b7e2b1200dc007000629e479185cf0002444406f800f0076004c063803125b600a407980790f4621a400d81d7005a07f40118375001500b6007803b005a007e31082bc8037000400980df001e4b6c0018f230b9e140401d803102d63c1ca02801f00161a84008837504be14cc26886050036132c2fd402d8a4a14643c4865c804b00e40108089001e00c479182c306b2415c00e87b3001200b482b802506b2000c01d805d0096173c6ed85891dc100e6010819c801f008490380310002000c53c800f00b2000c01a8037948a000c52980ab14e900d60018a72806719a43a88893140e331c452852b08c22a9c7cb40319e4600ca015c60d14e1009616182c500622aa2011cbb7029e2e7200fc00f0899006e53c80330096005c5178046802f30d452240158bc6003c0a784e10c6a155c2578330801b1b246374007801a17ac003401184ae21b40fe40079e46000c010800714ea294c53c86d714e61af4076400d8002004a004c03112a60bac2014007800200fc52840058e5e1cc45bb40018042000c00a80051336008c0008007001e0164004814d001a29ec0078003030a29e452f8a7514a6006c4f4400d802a000c002899b14f21af451f8a9d0d1624840314009800629e400483ad051a011453a93cd14e500160118001086e005400780030012001c0ca800b00721714002925f04d2174c7284005802a174c003819500720054007800b0b8a008c0008437001200941d68a0f00fd000600a800f0006001c7ae85d3004a00047af899b007217140054001802a174c1c18f5d0006001c01180170002266c11f8004800300547ae801724163ccc02a913507061cf40018009004606540a08001019a10cc351805b003e09ec45d831f24f2282c01e83011db632c469d8ee509ae1ea2000cf5d002a3ccc02a828d000e003c02c8003001a4af445d927906020002006cf5d002a005c2e991350706008c888800d0022102200bc5d30e7a16bc2529268802b005c0118015086e3d740988007000600242ef803903c2002a00bc023002a10dc7ae8f330866000c00b802b133601f48d08114805700540038023086e3d7401283eb0006002c01d85bf14e100560018009000e005401585eb006a00dc1208233146a29c201bc015032642841c383a8806b12cc01585eb002a00dc59d8f07006a015c1d34037805617ac00a8007037e08cc085833104d60e1c8ac403580560fac00181850a56001c01185eb14f2016400a8f07253a37f4534929b199a076c06e94b91bea05340a880b5006e00d435986c90d9a00f45d491ec806b0fac0018185000e008c02c8a69006a2ea451f88c70081) (ReplayFast.packedGroup 4 0xec0018031000a29e401a86bd003611fc004802b1f260e642958461096e003473a8058801b000c01b40098002004c58687190e361e2400a800314f200c436b8f23001e002401a86bd00e600143a8822b04be005c00e865d0c161db41cc8e8511de11842bb800b00225064366800d163227ca00ec0010006004c3c4800f0456097c00b8b0d0e3600c43a8852b0a7e2b4400891ec803719a435e86d712d2108c0fe86850c161e2445388c125f900560018a7480231e2400080130006003c4f6825f0455002600080131e4603548888011002a247400e8008802b00040128f232222004407084590dd600c4001804b002a003c01d803514f2004c00585bf03fa1e24787853d1e3627b401b401580063bb475583b514a500461378f230006173c88880df001e00ec00885270a52148c15e8f07280a17f2008cf230006173c88880df01c20354000800f007600c40128011121e146c28c81fd0c1a3bbc53a4011800629e479185cf01be0004007803b003600540b585b520d6501400f80110af2002a00fc7891f9d00560018f230b9e4444007803b0062001400a84a5003d005600380031e46173c0008ba52222003c01d80310ea207f43b888ef002a00bc72585250c92191c1638c190df100560188001001e00ec0fe860d01be033c009824504d6)) (q (ReplayFast.packedGroup 2 0x1d3c38d8789000a1d440018013146e005401a8cd114f201cc78d8017001a242c005865d0aee182c01340178dae1b04001859d26da182c00592ed07323a142b6860711de0d944f34007800e002400780310002000c01d801503fa334453c852f001a4db402c8b1d006900360018a6a801300840008015001e) (q (ReplayFast.packedGroup 1 0x1d3c38d91250a7e006400880070002001425487890e9e1c6c892808b001214fc56584b30062000c00a803519a200ca002c009001e00c400080070f12) (ReplayFast.packedGroup 0 0x600042f580128007001400384a90f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30506 : (runProg 6 (evenMask 217) (s30506,get4 s30506 0) p30506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h94 h96 h100 h109 h110 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u100 Z2700 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2706 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2709 100) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z673,(R (R Z4939 u32 32) u96 96),Z673,Z673⟩,⟨Z1490,Z6183,Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z7319,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3732,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R Z5141 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6807,Z1779,Z1779⟩,⟨Z2632,Z7584,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3999 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1076,Z1076⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,⟨(R (R Z2904 u52 52) u64 64),Z7850,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z525,(R Z4611 u120 120),Z525,Z525⟩,⟨(R u121 Z1265 121),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z7109,Z2189,Z2189⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z713 7),(R Z5016 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),Z6641,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2429 109),Z7342,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨Z290,Z3783,Z290,Z290⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z5183 u84 84) u115 115),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6832,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2757,Z7619,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4168 u84 84) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1109,(R (R Z5418 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6973,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z553,(R Z4767 u84 84),Z553,Z553⟩,⟨(R u28 Z1302 28),Z5716,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z7194,Z2224,Z2224⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z749 71),(R Z5069 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨Z2463,Z7414,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z315 7),Z3828,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5241 u32 32) u96 96) u114 114),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u109 Z1899 109),Z6882,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2787 62),Z7677,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z469,(R (R Z4318 u32 32) u96 96),Z469,Z469⟩,⟨(R u7 Z1143 7),(R (R Z5496 u114 114) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),Z7016,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3056 121)⟩,⟨⟨Z574,(R (R Z4829 u32 32) u96 96),Z574,Z574⟩,⟨Z1367,(R (R Z5774 u114 114) u115 115),Z1367,Z1367⟩,⟨Z2246,Z7230,Z2246,Z2246⟩,Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,(R Z5104 u84 84),Z799,Z799⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,⟨(R Z2503 u110 110),Z7490,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,(R Z5299 u114 114),Z1044,Z1044⟩,⟨Z1949,Z6901,Z1949,Z1949⟩,⟨Z2839,Z7781,Z2839,Z2839⟩⟩,⟨⟨Z488,(R (R (R Z4457 u32 32) u96 96) u120 120),Z488,Z488⟩,⟨Z1182,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7044,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z621 u45 45),(R Z4898 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),(R Z5843 u115 115),(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,⟨(R u100 Z2283 100),Z7273,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z679,(R (R Z4980 u32 32) u96 96),Z679,Z679⟩,⟨(R (R Z1498 u94 94) u125 125),Z6273,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z7326,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),(R Z5148 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),Z6812,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2719,Z7598,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1081,Z5363,Z1081,Z1081⟩,⟨(R u7 Z1987 7),Z6933,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z538,Z4659,Z538,Z538⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z7163,Z2198,Z2198⟩,(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z720 7),(R Z5036 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,Z6677,Z1579,Z1579⟩,⟨Z2435,Z7365,Z2435,Z2435⟩⟩,⟨⟨Z294,Z3789,Z294,Z294⟩,⟨Z917,(R Z5189 u84 84),Z917,Z917⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6836,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2766 u125 125),Z7627,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4178 u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1121,(R (R Z5434 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z557,(R (R Z4786 u32 32) u96 96),Z557,Z557⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5735 u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2232,Z7199,Z2232,Z2232⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z765,(R Z5081 u84 84),Z765,Z765⟩,⟨(R u1 Z1674 1),Z6748,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,Z7428,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z319 71),Z3832,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z971,(R (R Z5246 u32 32) u96 96),Z971,Z971⟩,⟨(R u109 Z1908 109),Z6887,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2806 126),Z7701,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z476,Z4407,Z476,Z476⟩,⟨(R u7 Z1149 7),(R (R Z5511 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z7021,Z2083,Z2083⟩,(R u124 Z3103 124)⟩,⟨⟨Z581,(R (R Z4834 u32 32) u96 96),Z581,Z581⟩,⟨Z1385,(R (R Z5780 u115 115) u120 120),Z1385,Z1385⟩,⟨(R (R Z2268 u36 36) u60 60),Z7240,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z807 u96 96),(R Z5114 u84 84),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1733 u36 36),Z6773,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2509 57),Z7517,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,Z5309,Z1053,Z1053⟩,⟨Z1956,Z6909,Z1956,Z1956⟩,⟨Z2865,Z7788,Z2865,Z2865⟩⟩,⟨⟨Z492,(R (R Z4466 u32 32) u96 96),Z492,Z492⟩,⟨(R Z1206 u32 32),(R (R (R Z5611 u32 32) u96 96) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2149,Z7049,Z2149,Z2149⟩,Z3211⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1447,Z5849,Z1447,Z1447⟩,⟨(R u124 Z2287 124),Z7282,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z699 u94 94),(R (R (R Z4985 u32 32) u96 96) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1510 62),Z6407,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2409,Z7331,Z2409,Z2409⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z877,(R Z5156 u84 84),Z877,Z877⟩,⟨(R u100 Z1796 100),Z6817,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2740,Z7605,Z2740,Z2740⟩⟩,⟨⟨Z387,(R (R (R Z4139 u32 32) u84 84) u96 96),Z387,Z387⟩,⟨Z1098,(R Z5379 u120 120),Z1098,Z1098⟩,⟨(R u7 Z1995 7),Z6945,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z544,Z4719,Z544,Z544⟩,⟨(R u121 Z1280 121),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7176,Z2207,Z2207⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z733 71),Z5041,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,Z6713,Z1594,Z1594⟩,⟨(R u109 Z2441 109),Z7378,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u7 Z304 7),Z3806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z935,Z5199,Z935,Z935⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6855,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2771 u125 125),Z7656,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z440,Z4211,Z440,Z440⟩,⟨(R Z1127 u94 94),(R (R (R Z5440 u32 32) u96 96) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2050,Z6989,Z2050,Z2050⟩,(R u57 Z3030 57)⟩,⟨⟨Z561,Z4806,Z561,Z561⟩,⟨(R u28 Z1343 28),(R (R Z5740 u114 114) u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2236,Z7218,Z2236,Z2236⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z780,(R Z5087 u84 84),Z780,Z780⟩,⟨(R u65 Z1694 65),Z6752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),Z7457,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z976,Z5268,Z976,Z976⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,⟨Z2825,Z7722,Z2825,Z2825⟩⟩,⟨⟨Z480,(R (R Z4443 u32 32) u96 96),Z480,Z480⟩,⟨(R u71 Z1165 71),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z7026,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z593 u92 92),(R Z4854 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),(R Z5787 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u124 Z2274 124),Z7245,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3439⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,⟨Z811,(R (R (R Z5120 u32 32) u84 84) u96 96),Z811,Z811⟩,⟨(R u100 Z1740 100),Z6788,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2551 121),Z7557,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1060,(R Z5324 u120 120),Z1060,Z1060⟩,⟨Z1963,Z6916,Z1963,Z1963⟩,⟨(R Z2875 u120 120),Z7798,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z514,Z4519,Z514,Z514⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5616 u32 32) u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2159,Z7059,Z2159,Z2159⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z641 109),(R (R Z4915 u84 84) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1461,(R Z5859 u114 114),Z1461,Z1461⟩,⟨(R u109 Z2336 109),Z7287,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4990 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1553,Z6585,Z1553,Z1553⟩,⟨(R Z2425 u45 45),Z7337,(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨Z269,Z3776,Z269,Z269⟩,⟨Z888,(R (R Z5172 u84 84) u114 114),Z888,Z888⟩,⟨(R u100 Z1848 100),Z6825,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2746,Z7611,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z402 1),(R Z4150 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1103,(R Z5404 u114 114),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6963,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z549 28),(R Z4754 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1290 28),(R (R Z5649 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,Z7183,Z2217,Z2217⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u96 96),Z6725,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2454,Z7389,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z942,(R (R Z5222 u32 32) u96 96),Z942,Z942⟩,⟨Z1871,Z6874,Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z7661,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z459,(R (R Z4262 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1135 7),(R Z5470 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),Z7005,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z565 28),(R Z4810 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R Z5768 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,Z7222,Z2240,Z2240⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z788,(R Z5095 u84 84),Z788,Z788⟩,⟨(R u65 Z1701 65),Z6757,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z7470,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z984 28),(R Z5292 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1935,Z6896,Z1935,Z1935⟩,⟨Z2832,Z7772,Z2832,Z2832⟩⟩,⟨⟨Z484,(R (R (R Z4450 u32 32) u96 96) u115 115),Z484,Z484⟩,⟨(R u71 Z1172 71),(R (R Z5598 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7033,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z597 u92 92),(R Z4865 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1397 28),(R Z5811 u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2279 100),Z7262,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3446⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3718,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6795,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2584 u52 52),Z7579,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3903 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,(R (R Z5342 u32 32) u96 96),Z1072,Z1072⟩,⟨(R Z1972 u110 110),Z6921,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2894,Z7827,Z2894,Z2894⟩⟩,⟨⟨Z519,(R Z4599 u114 114),Z519,Z519⟩,⟨(R u57 Z1242 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7073,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3254⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1472,Z6029,Z1472,Z1472⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7294,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z675,(R Z4946 u114 114),Z675,Z675⟩,⟨(R (R Z1495 u94 94) u125 125),Z6197,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z7320,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5142 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6809,Z1782,Z1782⟩,⟨Z2633,Z7585,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R (R Z5348 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6928,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z526,Z4618,Z526,Z526⟩,⟨(R u121 Z1268 121),(R (R Z5634 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z7112,Z2191,Z2191⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z714 7),(R Z5018 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1575 u32 32),Z6649,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u109 Z2430 109),Z7347,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨Z291,Z3784,Z291,Z291⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5184 u84 84) u115 115) u120 120),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1853 100),Z6833,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2758,Z7622,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4170 u84 84) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1112,Z5427,Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z554 28),Z4769,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1313,(R Z5732 u114 114),Z1313,Z1313⟩,⟨Z2226,Z7195,Z2226,Z2226⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z751 71),(R Z5073 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z6739,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,Z7418,Z2465,Z2465⟩⟩,⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5242 u32 32) u96 96) u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u109 Z1902 109),Z6884,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2789 62),Z7681,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z470,(R (R Z4319 u32 32) u96 96),Z470,Z470⟩,⟨(R u7 Z1145 7),(R (R Z5500 u115 115) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z7017,Z2071,Z2071⟩,(R u121 Z3057 121)⟩,⟨⟨Z576,(R (R Z4831 u32 32) u96 96),Z576,Z576⟩,⟨Z1378,(R Z5775 u114 114),Z1378,Z1378⟩,⟨Z2249,Z7231,Z2249,Z2249⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z802,(R Z5105 u84 84),Z802,Z802⟩,⟨Z1720,Z6763,Z1720,Z1720⟩,⟨(R Z2504 u110 110),Z7496,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 Z333 71),Z3876,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,(R (R Z5300 u114 114) u120 120),Z1046,Z1046⟩,⟨Z1950,Z6904,Z1950,Z1950⟩,⟨Z2842,Z7783,Z2842,Z2842⟩⟩,⟨⟨Z489,(R (R (R Z4458 u32 32) u96 96) u120 120),Z489,Z489⟩,⟨Z1195,(R (R Z5607 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2136,Z7045,Z2136,Z2136⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z623 u45 45),(R Z4902 u120 120),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R Z5844 u115 115) u120 120),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u124 Z2284 124),Z7274,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z680,(R (R Z4981 u32 32) u96 96),Z680,Z680⟩,⟨(R Z1499 u125 125),Z6329,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z7327,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,(R Z5150 u84 84),Z859,Z859⟩,⟨(R Z1790 u36 36),Z6813,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2729,Z7601,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z369 71),Z4107,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,(R Z5376 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6937,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z540,(R Z4679 u114 114),Z540,Z540⟩,⟨(R u121 Z1276 121),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z7167,Z2200,Z2200⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z722 7),(R Z5037 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z6685,Z1590,Z1590⟩,⟨(R u109 Z2438 109),Z7366,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z295,Z3801,Z295,Z295⟩,⟨Z921,(R (R Z5191 u84 84) u120 120),Z921,Z921⟩,⟨(R u100 Z1857 100),Z6838,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2767 u125 125),Z7629,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1123 u94 94),(R (R Z5436 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z6979,Z2030,Z2030⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z558 28),(R (R Z4800 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5737,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2233,Z7202,Z2233,Z2233⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z771,(R (R Z5082 u84 84) u114 114),Z771,Z771⟩,⟨(R u1 Z1675 1),Z6749,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),Z7435,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z972 28),(R Z5262 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u109 Z1911 109),Z6888,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2807 126),Z7709,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z477,(R (R Z4427 u32 32) u96 96),Z477,Z477⟩,⟨(R u71 Z1158 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7022,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨Z583,(R (R (R Z4835 u32 32) u96 96) u120 120),Z583,Z583⟩,⟨Z1387,(R Z5782 u115 115),Z1387,Z1387⟩,⟨(R u100 Z2270 100),Z7241,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z808 u96 96),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1734 u36 36),Z6775,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z7518,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3880,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,(R (R Z5314 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1957,Z6910,Z1957,Z1957⟩,⟨(R (R Z2872 u115 115) u120 120),Z7791,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩⟩,⟨⟨Z493,(R (R Z4467 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1207 u32 32),(R (R (R Z5612 u32 32) u96 96) u115 115),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,Z7054,Z2151,Z2151⟩,Z3231⟩,⟨⟨Z631,(R Z4910 u84 84),Z631,Z631⟩,⟨Z1455,(R Z5851 u120 120),Z1455,Z1455⟩,⟨(R u124 (R u100 Z2288 100) 124),Z7283,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4986 u32 32) u96 96) u115 115),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),Z6419,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2411,Z7332,Z2411,Z2411⟩⟩,⟨⟨Z265,Z3763,Z265,Z265⟩,⟨Z879,(R (R Z5159 u84 84) u114 114),Z879,Z879⟩,⟨(R Z1817 u115 115),Z6818,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2741,Z7607,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1100,Z5381,Z1100,Z1100⟩,⟨(R u7 Z1996 7),Z6953,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z545,(R Z4727 u120 120),Z545,Z545⟩,⟨Z1282,(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120),Z1282,Z1282⟩,⟨Z2210,Z7179,Z2210,Z2210⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z736 71),(R Z5051 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,Z6715,Z1595,Z1595⟩,⟨(R u109 Z2443 109),Z7380,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u7 Z305 7),Z3808,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z938,Z5201,Z938,Z938⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6864,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2772,Z7657,Z2772,Z2772⟩⟩,⟨⟨Z452,Z4227,Z452,Z452⟩,⟨(R Z1128 u94 94),(R (R Z5442 u32 32) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u36 36),Z7002,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z562 28),(R Z4807 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1344 28),(R Z5747 u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2237,Z7219,Z2237,Z2237⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z782 u32 32),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1695 65),Z6753,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z7458,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z325 71),Z3841,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z978 28),Z5270,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,Z6893,Z1925,Z1925⟩,⟨Z2826,Z7723,Z2826,Z2826⟩⟩,⟨⟨Z481,(R (R (R Z4446 u32 32) u96 96) u114 114),Z481,Z481⟩,⟨(R u71 Z1167 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7027,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z594,Z4855,Z594,Z594⟩,⟨(R Z1391 u92 92),(R (R Z5802 u114 114) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z7257,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3441⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3713,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5121 u32 32) u84 84) u96 96) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6789,Z1743,Z1743⟩,⟨(R (R Z2556 u114 114) u115 115),Z7563,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1062,Z5326,Z1062,Z1062⟩,⟨Z1966,Z6918,Z1966,Z1966⟩,⟨(R (R Z2876 u115 115) u120 120),Z7808,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨Z515,Z4563,Z515,Z515⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5618 u32 32) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2161,Z7062,Z2161,Z2161⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z644 109),(R Z4917 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1464,(R (R Z5861 u114 114) u120 120),Z1464,Z1464⟩,⟨(R u109 Z2339 109),Z7289,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,(R Z5006 u114 114),Z705,Z705⟩,⟨Z1566,Z6597,Z1566,Z1566⟩,⟨Z2426,Z7338,Z2426,Z2426⟩⟩,⟨⟨Z270,Z3778,Z270,Z270⟩,⟨Z895,(R (R (R Z5178 u84 84) u114 114) u115 115),Z895,Z895⟩,⟨(R u100 Z1849 100),Z6826,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2748,Z7613,Z2748,Z2748⟩⟩,⟨⟨Z410,(R Z4154 u84 84),Z410,Z410⟩,⟨Z1105,(R (R Z5405 u114 114) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6965,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z550,(R (R (R Z4755 u32 32) u84 84) u96 96),Z550,Z550⟩,⟨(R u28 Z1291 28),(R (R (R Z5651 u32 32) u96 96) u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2220,Z7185,Z2220,Z2220⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z745 71),(R Z5064 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u96 96),Z6730,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2455,Z7396,Z2455,Z2455⟩⟩,⟨⟨(R u7 Z310 7),Z3824,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,(R (R Z5237 u32 32) u96 96),Z943,Z943⟩,⟨(R Z1893 u45 45),Z6875,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2781 62),Z7664,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z461,(R (R Z4263 u32 32) u96 96),Z461,Z461⟩,⟨(R u7 Z1137 7),(R Z5488 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z7008,Z2058,Z2058⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u28 Z566 28),(R (R Z4813 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1350 28),(R Z5769 u115 115),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2241,Z7223,Z2241,Z2241⟩,Z3405⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨Z791,(R (R Z5097 u84 84) u115 115),Z791,Z791⟩,⟨(R u65 Z1703 65),Z6758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z7479,Z2499,Z2499⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z987 28),(R Z5293 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,Z6897,Z1937,Z1937⟩,⟨Z2833,Z7775,Z2833,Z2833⟩⟩,⟨⟨Z485,(R (R (R Z4451 u32 32) u96 96) u115 115),Z485,Z485⟩,⟨(R u71 Z1174 71),(R (R Z5601 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z7035,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z3190 62)⟩,⟨⟨(R Z598 u92 92),(R (R Z4891 u114 114) u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1402 28),(R (R Z5838 u114 114) u115 115),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u124 Z2280 124),Z7264,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3447⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3719,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z843 65),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6801,Z1756,Z1756⟩,⟨Z2585,Z7580,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z361 71),(R Z3979 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1073,(R (R Z5343 u32 32) u96 96),Z1073,Z1073⟩,⟨(R Z1974 u110 110),Z6923,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7831,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z520,(R Z4602 u115 115),Z520,Z520⟩,⟨(R u57 Z1248 57),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),Z7077,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3255⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨Z1473,Z6031,Z1473,Z1473⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7295,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z676,(R (R Z4953 u32 32) u96 96),Z676,Z676⟩,⟨(R (R Z1496 u94 94) u125 125),Z6199,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z7321,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),(R Z5144 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),Z6810,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2634 u52 52),Z7587,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1078,(R (R (R Z5349 u32 32) u96 96) u120 120),Z1078,Z1078⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2937 57)⟩,⟨⟨Z529,Z4619,Z529,Z529⟩,⟨(R u121 Z1270 121),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z7141,Z2194,Z2194⟩,(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),Z5020,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1576 u32 32),Z6653,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u109 Z2431 109),Z7352,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨Z292,Z3786,Z292,Z292⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5186 u84 84) u115 115),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6834,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2761,Z7623,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4172 u84 84) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,(R (R Z5432 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6975,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z555,(R (R Z4771 u32 32) u96 96),Z555,Z555⟩,⟨Z1322,(R Z5733 u115 115),Z1322,Z1322⟩,⟨Z2228,Z7197,Z2228,Z2228⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z758,(R (R (R Z5075 u32 32) u84 84) u96 96),Z758,Z758⟩,⟨(R u1 Z1666 1),Z6743,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2467,Z7419,Z2467,Z2467⟩⟩,⟨⟨(R u7 Z317 7),Z3830,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5243 u32 32) u96 96),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1903,Z6885,Z1903,Z1903⟩,⟨(R u62 Z2790 62),Z7684,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z472,Z4334,Z472,Z472⟩,⟨(R u7 Z1146 7),Z5505,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z7018,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z577,(R (R (R Z4832 u32 32) u96 96) u114 114),Z577,Z577⟩,⟨Z1381,(R Z5778 u114 114),Z1381,Z1381⟩,⟨Z2255,Z7232,Z2255,Z2255⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z805 u96 96),(R Z5106 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1729,Z6764,Z1729,Z1729⟩,⟨(R Z2506 u110 110),Z7497,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨Z1049,(R Z5303 u115 115),Z1049,Z1049⟩,⟨Z1953,Z6905,Z1953,Z1953⟩,⟨Z2843,Z7786,Z2843,Z2843⟩⟩,⟨⟨Z490,(R (R (R Z4459 u32 32) u96 96) u120 120),Z490,Z490⟩,⟨(R Z1203 u32 32),(R (R Z5608 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2138,Z7046,Z2138,Z2138⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z625 u45 45),(R Z4904 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z5846 u115 115),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z7275,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z683,(R (R Z4982 u32 32) u96 96),Z683,Z683⟩,⟨(R u62 Z1507 62),Z6337,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2407,Z7328,Z2407,Z2407⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,(R (R Z5151 u84 84) u114 114),Z864,Z864⟩,⟨Z1791,Z6814,Z1791,Z1791⟩,⟨Z2735,Z7602,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1087,(R Z5377 u115 115),Z1087,Z1087⟩,⟨(R u7 Z1992 7),Z6940,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z541,(R Z4691 u114 114),Z541,Z541⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z7169,Z2204,Z2204⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z723 7),Z5038,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z6697,Z1591,Z1591⟩,⟨(R u109 Z2439 109),Z7367,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨Z296,Z3803,Z296,Z296⟩,⟨Z924,(R (R Z5195 u32 32) u96 96),Z924,Z924⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6851,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2769 u125 125),Z7631,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4187 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,Z6986,Z2038,Z2038⟩,Z3018⟩,⟨⟨Z559,Z4802,Z559,Z559⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5738 u114 114) u115 115),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2234,Z7215,Z2234,Z2234⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z773,(R (R Z5083 u84 84) u115 115),Z773,Z773⟩,⟨(R u65 Z1689 65),Z6750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),Z7440,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z973,Z5264,Z973,Z973⟩,⟨(R u109 Z1914 109),Z6889,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2818 126),Z7714,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z478,(R (R Z4431 u32 32) u96 96),Z478,Z478⟩,⟨(R u71 Z1161 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z7023,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u124 (R u116 Z3114 116) 124)⟩,⟨⟨Z585,(R (R Z4837 u32 32) u96 96),Z585,Z585⟩,⟨(R Z1388 u92 92),(R Z5783 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u124 Z2271 124),Z7243,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3430⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z809 u96 96),(R (R (R Z5117 u32 32) u84 84) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1735 u36 36),Z6776,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2518 57),Z7519,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1056,(R Z5321 u114 114),Z1056,Z1056⟩,⟨Z1960,Z6911,Z1960,Z1960⟩,⟨(R (R Z2873 u115 115) u120 120),Z7793,(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4468 u32 32) u96 96),Z499,Z499⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5613 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2154,Z7055,Z2154,Z2154⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z632 109),(R Z4911 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1458,(R (R Z5853 u114 114) u115 115),Z1458,Z1458⟩,⟨(R u109 Z2332 109),Z7284,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4987 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),Z6521,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2422 u45 45),Z7335,(R Z2422 u45 45),(R Z2422 u45 45)⟩⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨Z882,(R (R Z5160 u84 84) u115 115),Z882,Z882⟩,⟨(R u100 Z1846 100),Z6821,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2743,Z7608,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z398 1),(R Z4146 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1101,(R Z5387 u120 120),Z1101,Z1101⟩,⟨(R u7 Z1997 7),Z6955,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z546,(R (R Z4738 u32 32) u96 96),Z546,Z546⟩,⟨Z1288,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1288,Z1288⟩,⟨Z2212,Z7180,Z2212,Z2212⟩,Z3326⟩⟩,⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨(R u71 Z739 71),Z5053,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z6716,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2444,Z7383,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z940,Z5204,Z940,Z940⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6865,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u62 Z2774 62),Z7659,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z453,Z4239,Z453,Z453⟩,⟨Z1129,(R Z5467 u114 114),Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z7003,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z563 28),(R Z4808 u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),Z5749,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2238,Z7220,Z2238,Z2238⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z783 u32 32),(R Z5092 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),Z6755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z7460,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z981 28),(R Z5271 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,Z6894,Z1928,Z1928⟩,⟨Z2827,Z7726,Z2827,Z2827⟩⟩,⟨⟨Z482,(R (R (R Z4447 u32 32) u96 96) u114 114),Z482,Z482⟩,⟨(R u71 Z1169 71),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z595 u92 92),(R Z4856 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5804 u114 114) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2277 100),Z7258,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3443⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3715,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u1 Z817 1),(R (R (R (R Z5122 u32 32) u84 84) u96 96) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1749 100),Z6790,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2581 u52 52),Z7567,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1067,(R (R Z5327 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1969,Z6919,Z1969,Z1969⟩,⟨(R Z2877 u115 115),Z7818,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z517,Z4595,Z517,Z517⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z5619 u32 32) u96 96) u114 114),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2162,Z7068,Z2162,Z2162⟩,Z3245⟩,⟨⟨Z646,Z4921,Z646,Z646⟩,⟨Z1469,Z5979,Z1469,Z1469⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7291,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1568,Z6625,Z1568,Z1568⟩,⟨(R Z2427 u45 45),Z7339,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨Z287,Z3780,Z287,Z287⟩,⟨Z907,(R (R Z5179 u84 84) u114 114),Z907,Z907⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6830,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2749,Z7614,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1106,(R (R Z5409 u115 115) u120 120),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z6967,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z551,(R (R Z4763 u84 84) u115 115),Z551,Z551⟩,⟨(R u28 Z1299 28),(R Z5712 u115 115),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,Z7189,Z2222,Z2222⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u96 96),Z6731,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2459,Z7400,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z312 7),Z3826,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z954,(R (R Z5238 u32 32) u96 96),Z954,Z954⟩,⟨Z1894,Z6878,Z1894,Z1894⟩,⟨(R u62 Z2783 62),Z7673,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z462,Z4311,Z462,Z462⟩,⟨(R u7 Z1139 7),Z5490,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z7010,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨Z568,(R (R Z4827 u32 32) u96 96),Z568,Z568⟩,⟨(R u28 Z1351 28),(R Z5771 u120 120),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2242,Z7224,Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,(R Z5101 u84 84),Z795,Z795⟩,⟨(R u65 Z1704 65),Z6759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u110 110),Z7482,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨Z1945,Z6898,Z1945,Z1945⟩,⟨Z2834,Z7778,Z2834,Z2834⟩⟩,⟨⟨Z486,(R (R (R Z4452 u32 32) u96 96) u115 115),Z486,Z486⟩,⟨(R u71 Z1175 71),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z7038,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3191 62)⟩,⟨⟨Z599,(R Z4894 u115 115),Z599,Z599⟩,⟨(R u28 Z1408 28),(R (R Z5840 u114 114) u120 120),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2281,Z7265,Z2281,Z2281⟩,Z3449⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3722,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),Z6802,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2586 u52 52),Z7582,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3991,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1074,(R (R Z5345 u32 32) u96 96),Z1074,Z1074⟩,⟨(R Z1975 u110 110),Z6924,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7837,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z522,Z4607,Z522,Z522⟩,⟨(R u57 Z1253 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7078,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3257⟩,⟨⟨Z657,(R Z4931 u114 114),Z657,Z657⟩,⟨Z1484,Z6051,Z1484,Z1484⟩,⟨(R (R u109 Z2347 109) u125 125),Z7298,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z677,(R (R Z4966 u32 32) u96 96),Z677,Z677⟩,⟨(R (R Z1497 u94 94) u125 125),Z6213,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z7323,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5145 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),Z6811,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2635 u52 52),Z7597,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4071 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1079,(R (R Z5351 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6932,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z535,(R Z4651 u114 114),Z535,Z535⟩,⟨(R u121 Z1271 121),(R (R Z5637 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z7158,Z2196,Z2196⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z719 7),Z5025,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u32 32),Z6661,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2432,Z7363,Z2432,Z2432⟩⟩,⟨⟨Z293,Z3787,Z293,Z293⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z5187 u84 84) u120 120),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1855 100),Z6835,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2764,Z7626,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z427 65),(R Z4175 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1115,(R (R Z5433 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z6976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z556 28),Z4780,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5734,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2230,Z7198,Z2230,Z2230⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z762,(R Z5078 u84 84),Z762,Z762⟩,⟨(R u1 Z1672 1),Z6744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2469,Z7425,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z318 71),Z3831,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z969 u115 115),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u109 Z1905 109),Z6886,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2792 62),Z7698,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,(R (R Z4371 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1148 7),(R (R Z5510 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z7019,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u124 (R u116 Z3102 116) 124)⟩,⟨⟨Z579,(R (R (R Z4833 u32 32) u96 96) u115 115),Z579,Z579⟩,⟨Z1384,(R Z5779 u115 115),Z1384,Z1384⟩,⟨(R (R Z2267 u36 36) u60 60),Z7239,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,(R Z5111 u84 84),Z806,Z806⟩,⟨Z1732,Z6767,Z1732,Z1732⟩,⟨Z2507,Z7508,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,(R Z5307 u120 120),Z1051,Z1051⟩,⟨Z1954,Z6908,Z1954,Z1954⟩,⟨Z2851,Z7787,Z2851,Z2851⟩⟩,⟨⟨Z491,(R (R (R Z4460 u32 32) u96 96) u120 120),Z491,Z491⟩,⟨Z1205,(R (R Z5610 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2145,Z7048,Z2145,Z2145⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z628,(R Z4905 u84 84),Z628,Z628⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),(R Z5847 u120 120),(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,⟨(R u100 Z2286 100),Z7278,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z689,(R (R Z4984 u32 32) u96 96),Z689,Z689⟩,⟨(R u62 Z1509 62),Z6359,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2408,Z7329,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3761,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z875,(R (R Z5152 u84 84) u115 115),Z875,Z875⟩,⟨(R u100 Z1793 100),Z6815,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2738,Z7604,Z2738,Z2738⟩⟩,⟨⟨Z386,(R (R (R Z4138 u32 32) u84 84) u96 96),Z386,Z386⟩,⟨Z1088,Z5378,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6942,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z543,(R Z4711 u120 120),Z543,Z543⟩,⟨(R u121 Z1279 121),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z7175,Z2206,Z2206⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z725 7),(R Z5039 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,Z6705,Z1592,Z1592⟩,⟨(R u109 Z2440 109),Z7371,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 Z302 7),Z3805,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z926,Z5198,Z926,Z926⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6852,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2770 u125 125),Z7639,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z436,(R (R Z4203 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1126 u94 94),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z6988,Z2044,Z2044⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z560 28),Z4804,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1341,(R Z5739 u114 114),Z1341,Z1341⟩,⟨Z2235,Z7216,Z2235,Z2235⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z779 u32 32),(R (R Z5085 u84 84) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1692 65),Z6751,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),Z7456,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3839,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z975 28),(R Z5265 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1920,Z6890,Z1920,Z1920⟩,⟨(R (R Z2821 u114 114) u120 120),Z7715,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z479,(R (R Z4435 u32 32) u96 96),Z479,Z479⟩,⟨(R u71 Z1163 71),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z7024,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩,⟨⟨Z590,Z4849,Z590,Z590⟩,⟨(R Z1389 u92 92),Z5785,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,Z7244,Z2272,Z2272⟩,Z3433⟩⟩,⟨⟨⟨Z155,Z3710,Z155,Z155⟩,⟨(R Z810 u96 96),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1739 100),Z6784,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2550 121),Z7535,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1058,(R Z5322 u115 115),Z1058,Z1058⟩,⟨Z1962,Z6912,Z1962,Z1962⟩,⟨(R (R Z2874 u115 115) u120 120),Z7795,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨Z503,Z4515,Z503,Z503⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z5614 u32 32) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2157,Z7056,Z2157,Z2157⟩,(R Z3233 u64 64)⟩,⟨⟨(R u109 Z635 109),(R Z4914 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1459,(R (R Z5857 u114 114) u120 120),Z1459,Z1459⟩,⟨(R u109 Z2334 109),Z7286,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4988 u32 32) u96 96) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),Z6581,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2423 u45 45),Z7336,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨Z268,Z3775,Z268,Z268⟩,⟨Z885,(R Z5164 u84 84),Z885,Z885⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6823,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2744,Z7609,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z401 1),(R Z4147 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1102,(R Z5397 u114 114),Z1102,Z1102⟩,⟨(R u71 Z2007 71),Z6962,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2948 57)⟩,⟨⟨Z547,(R Z4753 u84 84),Z547,Z547⟩,⟨(R u28 Z1289 28),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2215,Z7181,Z2215,Z2215⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u96 96),Z6723,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2452,Z7384,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z308 7),Z3822,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z941,(R (R Z5209 u32 32) u96 96),Z941,Z941⟩,⟨(R u100 Z1866 100),Z6866,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2777 62),Z7660,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z456,Z4251,Z456,Z456⟩,⟨(R u7 Z1132 7),Z5469,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z7004,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨Z564,Z4809,Z564,Z564⟩,⟨(R u28 Z1347 28),(R Z5755 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2239,Z7221,Z2239,Z2239⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z785,(R Z5093 u84 84),Z785,Z785⟩,⟨(R u65 Z1700 65),Z6756,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,Z7464,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z982,Z5276,Z982,Z982⟩,⟨Z1931,Z6895,Z1931,Z1931⟩,⟨Z2830,Z7729,Z2830,Z2830⟩⟩,⟨⟨Z483,(R (R (R Z4448 u32 32) u96 96) u114 114),Z483,Z483⟩,⟨(R u71 Z1171 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z596 u92 92),(R Z4862 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1396 28),(R Z5806 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u124 Z2278 124),Z7261,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3445⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3716,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u1 Z823 1),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z6793,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2582 u52 52),Z7573,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1070,(R (R Z5341 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1971 u110 110),Z6920,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2888,Z7823,Z2888,Z2888⟩⟩,⟨⟨Z518,(R Z4598 u114 114),Z518,Z518⟩,⟨(R u57 Z1239 57),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7069,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3246⟩,⟨⟨Z652,(R (R Z4924 u32 32) u96 96),Z652,Z652⟩,⟨Z1470,Z6017,Z1470,Z1470⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7293,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z710 7),(R Z5015 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1569,Z6633,Z1569,Z1569⟩,⟨(R u109 Z2428 109),Z7340,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,⟨(R Z911 u84 84),(R (R (R Z5180 u84 84) u114 114) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1851 100),Z6831,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2755,Z7615,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4166 u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,(R Z5412 u120 120),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6968,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z552 28),(R (R Z4765 u84 84) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1300 28),(R Z5714 u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,Z7193,Z2223,Z2223⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z748 71),(R (R Z5067 u84 84) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,Z6732,Z1605,Z1605⟩,⟨Z2461,Z7407,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z964 u84 84),(R (R Z5240 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u45 45),Z6880,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2786 62),Z7674,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z466,(R (R Z4317 u32 32) u96 96),Z466,Z466⟩,⟨(R u7 Z1141 7),(R Z5491 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z7013,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨Z573,(R (R Z4828 u32 32) u96 96),Z573,Z573⟩,⟨Z1358,Z5773,Z1358,Z1358⟩,⟨Z2243,Z7226,Z2243,Z2243⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R (R (R Z5102 u32 32) u84 84) u96 96),Z797,Z797⟩,⟨Z1706,Z6760,Z1706,Z1706⟩,⟨(R Z2502 u110 110),Z7485,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1032,Z5297,Z1032,Z1032⟩,⟨Z1948,Z6900,Z1948,Z1948⟩,⟨Z2836,Z7779,Z2836,Z2836⟩⟩,⟨⟨Z487,(R (R Z4455 u32 32) u96 96),Z487,Z487⟩,⟨Z1177,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7040,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u62 Z3192 62)⟩,⟨⟨Z620,(R (R Z4895 u115 115) u120 120),Z620,Z620⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5842 u114 114),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z7269,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3451⟩⟩,⟨⟨⟨Z194,Z3729,Z194,Z194⟩,⟨(R u65 Z847 65),(R Z5139 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨Z2629,Z7583,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3998 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1075,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1075,Z1075⟩,⟨(R Z1976 u110 110),Z6925,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7845,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z523,(R Z4610 u120 120),Z523,Z523⟩,⟨(R u57 Z1254 57),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7098,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z3258 u125 125)⟩,⟨⟨Z663,Z4933,Z663,Z663⟩,⟨Z1487,Z6089,Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z7314,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30506 ok30506)
