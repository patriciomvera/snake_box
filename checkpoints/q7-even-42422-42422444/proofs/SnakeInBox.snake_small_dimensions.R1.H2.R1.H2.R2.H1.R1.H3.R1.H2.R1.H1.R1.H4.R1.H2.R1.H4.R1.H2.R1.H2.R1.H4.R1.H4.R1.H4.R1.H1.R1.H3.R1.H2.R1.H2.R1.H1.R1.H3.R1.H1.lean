import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s45354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 8781505954281794551846) (lf 90117)) (node (lf 56628540137507) (lf 12483166266) (lf 56628540137507) (lf 56628540137507)) (node (lf 113812943986883) (lf 1035944470044786772) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025179345) (lf 1130514569895690302) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 15704506474) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 1130496974085505032) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644866248) (lf 6272568599774962565128) (lf 16644866248) (lf 16644866248))) (node (node (lf 14027202705) (lf 1035930178205564986) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 864791190053584950) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 138003608223764) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 7896161312436369653788) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299262110) (lf 105561572720704) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901719) (lf 1130511269750145062) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 6789149499130388987926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3260747) (lf 7305793459875714990136) (lf 1138823)) (node (lf 32438747488291) (lf 128656283091016) (lf 32438747488291) (lf 32438747488291)) (node (lf 48933166964745) (lf 8634112172065223917654) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333661712) (lf 8265096202707324796972) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8707854109071898132620) (lf 1103503963624030216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224435015574619766954) (lf 7305658325498614562824) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801187861) (lf 126452897726554) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1008906378532306998) (lf 1515577) (lf 1515577)) (node (lf 1531272257522515988) (lf 1103500666028621846) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 738672804676943892) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 98967589650476) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 8265096218100487585864) (lf 6644359235) (lf 6644359235)) (node (lf 136903762026697) (lf 1130507971483648042) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 7674674279463350894614) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 8781623057767711047736) (lf 1409392645)) (node (lf 24741897609229) (lf 126458065109076) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 128651317035098) (lf 13490512009) (lf 13490512009)) (node (lf 61029808365639) (lf 1130522267685158992) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 1138778) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 954862084565925940) (lf 12550856883) (lf 12550856883)) (node (lf 14966989007) (lf 1130507969470382092) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 7305793433487435923464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3825393673) (lf 94568469331996) (lf 3825393673) (lf 3825393673)) (node (lf 34638576115755) (lf 8633941019886220738618) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907527) (lf 1130534358689366042) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007277) (lf 972867685371379732) (lf 2007277) (lf 2007277))) (node (node (lf 123158188490896) (lf 105565196386356) (lf 123158188490896) (lf 123158188490896)) (node (lf 55531042054213) (lf 1008916276150272072) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1130507971886301232) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 8191264178321450680342) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 1062944631225090188) (lf 125359358771296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829979607107) (lf 126452293828710) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526567) (lf 7674476113383164837896) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 963869285632622644) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 1053941277307781172) (lf 134152566751396) (lf 134152566751396)) (node (lf 53331750363153) (lf 137999849668628) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211025) (lf 693631310173995020) (lf 7584211025) (lf 7584211025))) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 963872583295090746) (lf 35738356244511) (lf 35738356244511)) (node (lf 135804653068439) (lf 1130514568150859812) (lf 135804653068439) (lf 135804653068439)) (node (lf 925761) (lf 972881979022753812) (lf 925761) (lf 925761))) (node (node (lf 55528894275589) (lf 116560447045686) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182341) (lf 1008918475173527628) (lf 125908377182341) (lf 125908377182341)) (node (lf 105784551419033653416149022) (lf 1103489673193881656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 7674674287159932289060) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 8191327237512327004198) (lf 286727)) (node (lf 10847144912193109417990) (lf 117660629778496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 1117009263874408532) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101305041) (lf 1130525565012131902) (lf 15101305041) (lf 15101305041))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1130504670667014152) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 7231799291609604079624) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 7527172402059630149686) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7969669056758351577100) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 9150548916650155622428) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 1035933474928508992) (lf 35738356228145) (lf 35738356228145)) (node (lf 5973385289) (lf 1130514568285077542) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 8781397859094644441110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3457357) (lf 8191237175415384080440) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852041) (lf 9150639020528540401750) (lf 48933703852041) (lf 48933703852041)) (node (lf 195719848542244) (lf 1103500669249847366) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 1116987273641672748) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465227) (lf 134699569807372) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 7231889363602151653384) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838921751) (lf 8456454151) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 8634085132875273601078) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1130493676758532122) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 855766396733407252) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 954873080621727816) (lf 13624713411) (lf 13624713411)) (node (lf 1117012018962530504) (lf 1130512369530224682) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522841) (lf 7231979443291280621590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 97318390292621) (lf 14228111444) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 1026943867859796064) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400242012121219110) (lf 1130525566756962392) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 8265105214304626065460) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 1103496267310956556) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 8191237149027105013768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972860937) (lf 109961632350236) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629402) (lf 900822188511789114) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441748167) (lf 1130496975964553252) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735135) (lf 936842186350477332) (lf 8523735135) (lf 8523735135))) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 1035937873914544200) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8781650060673777647638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385788735498) (lf 1103458883646619656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 747672307484491784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 837769595577647158) (lf 3288473609) (lf 3288473609)) (node (lf 34638441930775) (lf 7084387493895012302902) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553901350691461298454544) (lf 134702522892308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 792710503452540940) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 7822230220953321111580) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 102262098313274) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798002144061571222) (lf 1103503965503078436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 972888576092618772) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 963886874530332756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162959) (lf 1103496270263746616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 6789194543922755797030) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 8781478934883053535274) (lf 286739)) (node (lf 127005875364007) (lf 128655746220096) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489772093574) (lf 1053959967663145046) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181475939) (lf 1130514570298343492) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 837764094731173932) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1103490769484300296) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900334283) (lf 7969669054559328321544) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 12013723795) (lf 918844284475113544) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 8633995060882726027318) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430150867) (lf 1130500273559961622) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 4228112407) (lf 8634112140179386712092) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 105561572900928) (lf 12953575609) (lf 12953575609)) (node (lf 8120901705) (lf 1130522264866586662) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 6789194535126662774806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3293521) (lf 7969885253729721565240) (lf 1597587)) (node (lf 6862972516324592599178) (lf 126457528238156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 1053965465221333082) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789637) (lf 1103512763877933126) (lf 15369789637) (lf 15369789637))) (node (node (lf 253963) (lf 12080734260) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 1008900882987483180) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 1103472078054785036) (lf 5302214727) (lf 5302214727)) (node (lf 1067481769849749676) (lf 7231952413996934955016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 819742003734659206) (lf 123154362925152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 8634112154473037873206) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098997070630109380) (lf 1130504671874973722) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 972859988789870612) (lf 2039929) (lf 2039929))) (node (node (lf 12953297041) (lf 123156845821996) (lf 12953297041) (lf 12953297041)) (node (lf 14161600707) (lf 9150548940839411433544) (lf 14161600707) (lf 14161600707)) (node (lf 52232909840411) (lf 1130522265135022122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3293535) (lf 8191291225207982391364) (lf 11074117765)) (node (lf 130303739125901) (lf 14362214486) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 1053965465624068192) (lf 14027399305) (lf 14027399305)) (node (lf 15504007335) (lf 630578715964833800) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695883) (lf 1138800) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869924) (lf 98964502954036) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8781650092566125297862) (lf 1103512759985618956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411994831) (lf 8191246156226359771144) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8633995063081749282874) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804250415303) (lf 1130504672546062372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040505) (lf 972874282441244692) (lf 1040505) (lf 1040505))) (node (node (lf 15235063971) (lf 126455917625396) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 1130517867491098672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 7305739400187512029210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3359083) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 15301738596) (lf 4228243499) (lf 4228243499)) (node (lf 8634004080183119200394) (lf 1103464381204840456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15504023753) (lf 855758700151996424) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187981) (lf 1053942377691824182) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 7896044233139708969014) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 138001863180308) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 891789696731086860) (lf 2023669) (lf 2023669))) (node (node (lf 711654513434574986) (lf 6863008536317934354460) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608588390430) (lf 1035930176393625658) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1777753) (lf 1103475378334548006) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 6125012669280108625942) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565637) (lf 12214845494) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 1008922871206723668) (lf 56630151028807) (lf 56630151028807)) (node (lf 123160269275294) (lf 1103503966845255736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 7453313359374526644262) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 7231979461982978293816) (lf 1138821)) (node (lf 1035927981531652230) (lf 112163608428616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1008923971792142422) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789635) (lf 1130522266879852612) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 8633977040986658373676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886822541) (lf 1103496267042521096) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411765419) (lf 6493992579054663139336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 945853788618670227) (lf 1035945568885194763) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925142) (lf 954863184077553718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 1130512368188047382) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 8191183108030599725068) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302679) (lf 1053928083168247836) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 8265060189303468556360) (lf 1597507) (lf 1597507)) (node (lf 136904298930391) (lf 1130534359494672422) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293455) (lf 8781442895090918227990) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3473749) (lf 8191264197013148352568) (lf 872488965)) (node (lf 8633913991695749628042) (lf 117661971955796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399367) (lf 1053968763756265562) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 1130522267282505802) (lf 15369543845) (lf 15369543845))) (node (node (lf 385031) (lf 13422911560) (lf 385031) (lf 385031)) (node (lf 12282405043) (lf 7822257255745224917044) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 1103478675124649996) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 7969822176946659196936) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026205551422750854) (lf 126452293746699) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 1053942376819408950) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232775721031) (lf 1130514567479771162) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056427) (lf 792723697592205332) (lf 2056427) (lf 2056427))) (node (node (lf 105563720745104) (lf 11543642156) (lf 105563720745104) (lf 105563720745104)) (node (lf 8338874188302428700867) (lf 1053952271081750600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558295504352788506) (lf 1130534359763107882) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 7674737329858134196246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3408225) (lf 7969930299621600002122) (lf 73735)) (node (lf 130303739076749) (lf 15435874394) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033081294923) (lf 123153758945376) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 6272523563778688778248) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433759) (lf 1138814) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 1008905281033994292) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53331750395977) (lf 137999044263956) (lf 53331750395977) (lf 53331750395977)) (node (lf 1076488969238724782) (lf 8191291192222633558024) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738724379) (lf 10469900316) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 8265096210403906191418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122609976631447) (lf 1130511269615927332) (lf 122609976631447) (lf 122609976631447)) (node (lf 991345) (lf 936849882931986452) (lf 991345) (lf 991345))) (node (node (lf 12013887651) (lf 12080627764) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 1008918473160212556) (lf 117111478853765) (lf 117111478853765)) (node (lf 69825364451415) (lf 1103512762401538096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 6789149506826970382372) (lf 3178801) (lf 3178801)))) (node (node (node (lf 109960827576454) (lf 3162479) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 15435956326) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 16644882660) (lf 936823494652624904) (lf 16644882660) (lf 16644882660))) (node (node (lf 11879456905) (lf 102263641817146) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 8633913996089433210934) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322191048) (lf 134704133701652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007219) (lf 999876089398591500) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 102263038017594) (lf 106115691372719) (lf 106115691372719)) (node (lf 5973401685) (lf 1103483074916057126) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 12482986042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 9150593983432754987092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 1103489673596534846) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 8781478932684030279718) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7305793449980110340134) (lf 155653)) (node (lf 10846928735012479320070) (lf 12483280954) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 1035944470984310868) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101321433) (lf 1103496270666399806) (lf 15101321433) (lf 15101321433))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 16643981424) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920104516) (lf 1103478674856214536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1925227) (lf 6493929528659879837704) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 1053944576715079738) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 134706147213332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 7231799293808627335180) (lf 2056419) (lf 2056419))) (node (node (lf 14832345243) (lf 954848890426392604) (lf 14832345243) (lf 14832345243)) (node (lf 864796144030826654) (lf 1008911877164236864) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287332425) (lf 1103490771497566246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 7010510428015306260502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3293515) (lf 7453367412465659838520) (lf 1204359)) (node (lf 58827831894059) (lf 13422690376) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 1035945569556414550) (lf 48933703852101) (lf 48933703852101)) (node (lf 8634112179769926238370) (lf 1130514570432561222) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 954857686519414828) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 1130525561388253192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444022773874507946) (lf 7674593206973476683784) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1237015) (lf 126450683035659) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1053942375477100598) (lf 3825655861) (lf 3825655861)) (node (lf 1531270608053633044) (lf 1130522263792844822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 765694402843820052) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 8634031099575349706824) (lf 5570650179) (lf 5570650179)) (node (lf 136904298930377) (lf 1103489672254357546) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 7969822184643240591382) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 8781650079365475319864) (lf 2483134469)) (node (lf 26941055082509) (lf 128657088397396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 136347495825498) (lf 14027399365) (lf 14027399365)) (node (lf 65428391780423) (lf 1130525566220091472) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 1103490769752735756) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833871) (lf 7453367386077380771848) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5972877321) (lf 98966515908636) (lf 5972877321) (lf 5972877321)) (node (lf 34638576115739) (lf 7527172404258653405242) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641372183) (lf 1103473179177041956) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 828753594659684372) (lf 2007261) (lf 2007261))) (node (node (lf 1335331) (lf 109963242962996) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1026930674659786824) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 1103489672657010736) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 7969930271034297679894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 126458870415456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99739700883462732043010058) (lf 128651317084266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 7969624018563054534664) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 98965375369268) (lf 1140957193) (lf 1140957193)) (node (lf 134152768102564) (lf 1116991671688364084) (lf 134152768102564) (lf 134152768102564)) (node (lf 101553310987325458780586000) (lf 138000118136852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210993) (lf 738667307118788620) (lf 7584210993) (lf 7584210993))) (node (node (lf 85232590831888008332066826) (lf 774704903854850076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1008908577555562554) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804116066455) (lf 1103496268921569316) (lf 135804116066455) (lf 135804116066455)) (node (lf 794689) (lf 972885277557686292) (lf 794689) (lf 794689))) (node (node (lf 10773132750418740527108) (lf 117659958689846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167502018) (lf 1026932872743518284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 105785658228184424664121374) (lf 1103490772705525816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 7674728330355460833316) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 7969786166841337839658) (lf 155659)) (node (lf 88859811120685952352403462) (lf 12885639232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 116556689178708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101272273) (lf 1130534361105285182) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 819749696221659180) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098538) (lf 7305586267904576503816) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3422773267) (lf 102263642112058) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107619411) (lf 1130494776001740822) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7969732107153134878732) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 963856090620674076) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 1053947873438023744) (lf 4362592305) (lf 4362592305)) (node (lf 8120901717) (lf 1103496269055787046) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3178833) (lf 8781532985775163473976) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 13690945612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101460473106039095364) (lf 1053959969005453398) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1603336999258325028) (lf 1130522267014070342) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 11543863340) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 8634085127377715462188) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436465223) (lf 137998104690700) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 7969759126551875895304) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 9060728922) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120705081) (lf 1008906379606097974) (lf 8120705081) (lf 8120705081)) (node (lf 121510599237829) (lf 1130494776270176282) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 882787994900283412) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953313437) (lf 116559775957036) (lf 12953313437) (lf 12953313437)) (node (lf 14161584323) (lf 963880277460566088) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454570696) (lf 1103492970789290026) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162395) (lf 7969849206241004863510) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7969885260326791331908) (lf 9463472261)) (node (lf 130304007577771) (lf 14362034262) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 1026943868799320160) (lf 13490495625) (lf 13490495625)) (node (lf 13208400238163494748198) (lf 1103512765085892696) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 15704612970) (lf 1695889) (lf 1695889)) (node (lf 6863008549520194945170) (lf 9150548929844295155764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972615) (lf 1130517865075179532) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 8781532959386884407304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5973155861) (lf 112160655638556) (lf 5973155861) (lf 5973155861)) (node (lf 105015911276715) (lf 7896125300132025040954) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441748119) (lf 1103478676735262756) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735103) (lf 972870983906312212) (lf 8523735103) (lf 8523735103))) (node (node (lf 11208532131) (lf 12080332852) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 9150639012831959007304) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034775) (lf 1103492971191943216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 6789149501329412243482) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899020805) (lf 3359079) (lf 4899020805) (lf 4899020805)) (node (lf 4228259887) (lf 15033417824) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 1130480481410842632) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 765686706262409224) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 918834388870463542) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 7379535399074901999670) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461164236816) (lf 138001057775636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 828739301008375820) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 810733702350274588) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705567) (lf 102263037837370) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076770979996205891734) (lf 1130525563267301412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 972891874627551252) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436579) (lf 126456051843126) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123160269340878) (lf 1130517868027969592) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 7010591501604692099110) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 8191327239711350259754) (lf 548883)) (node (lf 819750800901554310) (lf 12885819456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 117655261102166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 8633913990591875072044) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900137643) (lf 8781325793804024987656) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161207443) (lf 112159514902604) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 918834387058524214) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916739) (lf 1130504671606538262) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 7231952416195958210572) (lf 2007269) (lf 2007269))) (node (node (lf 6375596055) (lf 1035913683719208988) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1116998269160849472) (lf 12953575601) (lf 12953575601)) (node (lf 123709622509781) (lf 1103503965637296166) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 7231916392896497319958) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3342673) (lf 8191246182614638837816) (lf 1597603)) (node (lf 8633859947400709554314) (lf 128656551526476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 123152819290202) (lf 13490512069) (lf 13490512069)) (node (lf 15369789605) (lf 1130534361642156102) (lf 15369789605) (lf 15369789605))) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 1053936879261270060) (lf 3691421747) (lf 3691421747)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7305739390291907379208) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 123154631360608) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184567) (lf 1035927977370370102) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364932) (lf 1130507970409906202) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130777) (lf 1071939182068416532) (lf 16712130777) (lf 16712130777))) (node (node (lf 15100780689) (lf 125355869110316) (lf 15100780689) (lf 15100780689)) (node (lf 15235342531) (lf 963880279876485192) (lf 15235342531) (lf 15235342531)) (node (lf 50033349713947) (lf 1103503965905731626) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7453367393773962166294) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7969930297422576746566) (lf 13221601413)) (node (lf 97318390243469) (lf 14362329174) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270217) (lf 9150639026026098540640) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 5534653800828964536328) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302663) (lf 16644137080) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869908) (lf 8634085131775761973300) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 7674755336560062316552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 918836586081779770) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 119311441649815) (lf 1103486373316771876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040497) (lf 855785088431357972) (lf 1040497) (lf 1040497))) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 954875278705459276) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690001951) (lf 1103500667773452336) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 7674674281662374150170) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900799099506311300) (lf 3391851) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 1053955576194228362) (lf 1130485978969063432) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16711999689) (lf 882780298318872584) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879456909) (lf 918836587893719098) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 837769592289312822) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 134703462531092) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056437) (lf 909804095509004300) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759242) (lf 7084369465202851627036) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 96114251522628260181950494) (lf 1035930177333149754) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287348821) (lf 1130496976098770982) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 6789095455934860443670) (lf 3293443) (lf 3293443))) (node (node (lf 125906229436549) (lf 105565599039546) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 8412724220483030745172) (lf 56630687899719) (lf 56630687899719)) (node (lf 1008928926440472734) (lf 1130525564609478712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473723) (lf 7674674288259443916838) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7674701319752812838968) (lf 1204357)) (node (lf 8486322024707295297670) (lf 116561655005256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 1103503967650562116) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 918828888023990316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132676) (lf 1130517864806744072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129207851638955) (lf 6789140484234552836104) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3557007381) (lf 1053959969877868630) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 954863185017077814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7674737324360576057356) (lf 8523800663) (lf 8523800663))) (node (node (lf 1564831) (lf 1116978477548830748) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 918844282663174216) (lf 4765294659) (lf 4765294659)) (node (lf 136903762043081) (lf 1103478677137915946) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326223) (lf 7010591492808599076886) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 7969930289725995352120) (lf 1409359877)) (node (lf 1417261) (lf 14227816532) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 126451354222682) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497435301) (lf 1130525565817438282) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 14227767303) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 7822320306140008218676) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 1130500272888872972) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 8191183105831576469512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 128652189614186) (lf 1543675913) (lf 1543675913)) (node (lf 136352328261814) (lf 100064014762038) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775720983) (lf 1130517866014703642) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 828752495148040212) (lf 2056379) (lf 2056379))) (node (node (lf 123155906789520) (lf 136350985551916) (lf 123155906789520) (lf 123155906789520)) (node (lf 1613893) (lf 109959619231816) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 1103483075587145776) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 7969885235038023893014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3440993) (lf 8191291228506517274698) (lf 188423)) (node (lf 792728653582860428) (lf 15704342618) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50032947060803) (lf 1117015861346893920) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781927) (lf 6493884492663606050824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695903) (lf 837764092583575559) (lf 1695903) (lf 1695903)) (node (lf 101716973740197) (lf 1035926877858742324) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 134701180551188) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344681134) (lf 8781623031379431981064) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 50029859659795) (lf 10470015004) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227823600260169882) (lf 8634031091878768312378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 118211661586583) (lf 1103490771363348516) (lf 118211661586583) (lf 118211661586583)) (node (lf 991329) (lf 972878680487821332) (lf 991329) (lf 991329))) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 112158642487372) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364451407) (lf 1130534360165761072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 7969759141945038684196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 15436071014) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921925) (lf 1130493675550572552) (lf 44535388921925) (lf 44535388921925)) (node (lf 15436906696) (lf 972852292208459784) (lf 15436906696) (lf 15436906696))) (node (node (lf 14026940553) (lf 102263910252602) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 837769593765707830) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265082710607389065360) (lf 138002668584980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056439) (lf 1071933684510261260) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 900805693421453340) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 900825487046672448) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526963769431) (lf 1130504672680280102) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 123157785346106) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 1008922873220038740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338129) (lf 1130511271360757822) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 7305766428382346068006) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7674728331454972461094) (lf 286725)) (node (lf 10847144907794593103878) (lf 109964048269376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1053958868554301524) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321425) (lf 1130517868430622782) (lf 15101321425) (lf 15101321425))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1032304) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 1130500272620437512) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 6789077433839769534472) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 102262098051079) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 8633941017687197483062) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 138004682096660) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7453160222693544607756) (lf 2056403) (lf 2056403))) (node (node (lf 14832345229) (lf 9150539909450900865052) (lf 14832345229) (lf 14832345229)) (node (lf 860289795624386718) (lf 1008911878103760960) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526963769429) (lf 1130512369261789222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3342667) (lf 7674728341350577111096) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1035945570495938646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 963864884297777196) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 1103512759717183496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726117) (lf 7969741112153366380552) (lf 15906726117) (lf 15906726117))) (node (node (lf 3691241495) (lf 128652189450330) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 100063075057718) (lf 4362543159) (lf 4362543159)) (node (lf 1531272257522401300) (lf 1130525562327777302) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 792716001010696212) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 954873079682203720) (lf 6644392003) (lf 6644392003)) (node (lf 1008925627905638600) (lf 1130511270018580522) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326231) (lf 8191183113528157863958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7674728344649111994430) (lf 4630618117)) (node (lf 1351106279510458404) (lf 14227996756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455598217) (lf 8456634458) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 1103512764549021776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 954862085505450036) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 1130512367516958732) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324303) (lf 7674728314962298044424) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5973155863) (lf 100066027552796) (lf 5973155863) (lf 5973155863)) (node (lf 34638576050203) (lf 900822186095870010) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151174) (lf 1130494776941264932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 972868784883023892) (lf 1941725) (lf 1941725))) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 8634112164368642523208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 1130511270421233712) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8191327228716233981974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 1117021358905032810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 675614712372822024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 1116991672963498036) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 98964503134260) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 134701985955860) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 747674506507747340) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897477251082) (lf 7379508363183486566428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 1035930175722438714) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061571270) (lf 1130517866685792292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 972886377069330452) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 12214550582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1053954471447314508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 105785658228184424395685918) (lf 1130512370469748792) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 6789167522324991524902) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 7674674290458467172394) (lf 286731)) (node (lf 127005338427555) (lf 125357211287616) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1117009264277127252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764496) (lf 1103490773510832196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740152582149) (lf 3473779) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040583343) (lf 7379535393577343860780) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 1130507969201946632) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630361895557480490) (lf 7453160220494521352200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570256915) (lf 102263910547514) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 900819989488533558) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586627) (lf 1130496975025029142) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 6789149493632830849036) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 1008892086894460956) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047669808) (lf 1053947874377547840) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510288969) (lf 1130517866820010022) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 6789167513528898502678) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7453376419664914595896) (lf 1597579)) (node (lf 102816082665643) (lf 123158993305676) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101460469257547055112) (lf 117656200806486) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 195719848296484) (lf 1103503967784779846) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (node (lf 105564995960976) (lf 1008900882047959084) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376005711) (lf 1130485979237498892) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 7969786148149640167432) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 9329164378) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308769138242404404) (lf 1008906380545622070) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 909809593067159572) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100797085) (lf 117659287601196) (lf 15100797085) (lf 15100797085)) (node (lf 15235326147) (lf 8265105225299742343240) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454554312) (lf 1130514568553513002) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 8191210135125922136086) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 8191246189211708604484) (lf 11074084997)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 1035951067114553440) (lf 14564335817) (lf 14564335817)) (node (lf 16040911075) (lf 1130534362850115672) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302667) (lf 1106032) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 963869284760207412) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 1130522263121756172) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 7674737322161552801800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5973155849) (lf 116558702215196) (lf 5973155849) (lf 5973155849)) (node (lf 105015911276699) (lf 918836584605384762) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 1130500274499485732) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523604031) (lf 1071950177184858132) (lf 8523604031) (lf 8523604031))) (node (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1053952272424058952) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 1130514568956166192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899086345) (lf 3408231) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (node (lf 1053955576194228418) (lf 134699301371912) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076870067985174806694) (lf 792708304429285384) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 100064886997046) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 7527109351664846848054) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 138001460477972) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 855760899175251980) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 1026922978078392378) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076798002144061472918) (lf 1103512761596231716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 1071975465952673812) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 128655075131446) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 9150548947436481200212) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1008928926440472734) (lf 1103500668310323256) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 7231952430489609371686) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 7010591507102250238000) (lf 548899)) (node (lf 1035923583015338118) (lf 136352327729216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 117656200626262) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 1130517868833275972) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 837764096207568940) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 1103492968507588616) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962059) (lf 6789095448238279049224) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 963886877550231636) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 918834387998048310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 1130507970141470742) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 7453313345080875483148) (lf 2007253) (lf 2007253))) (node (node (lf 6375858207) (lf 1035913684658733084) (lf 6375858207) (lf 6375858207)) (node (lf 12953526449) (lf 7896125307828606435400) (lf 12953526449) (lf 12953526449)) (node (lf 136903762043093) (lf 1130525563401519142) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244303) (lf 7453277321781414592534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 8781541992974418231352) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 13691125836) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 110514274869385) (lf 123153758814298) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1103496271471706186) (lf 15906676933) (lf 15906676933))) (node (node (lf 647179) (lf 12214951990) (lf 647179) (lf 647179)) (node (lf 3959857203) (lf 94566456623148) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 7453313342881852227592) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870385950048390) (lf 125353654616164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184565) (lf 1035927978309894198) (lf 136902151184565) (lf 136902151184565)) (node (lf 1098999269854716100) (lf 1130511268944838682) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16711884985) (lf 747682203089190932) (lf 16711884985) (lf 16711884985))) (node (node (lf 15101075613) (lf 126455380754476) (lf 15101075613) (lf 15101075613)) (node (lf 14161633475) (lf 1008916274136957000) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224275530) (lf 1130525563669954602) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 7674728322658879438870) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 8191291226307494019142) (lf 13221798021)) (node (lf 130304007577765) (lf 15033172058) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 1053965466563592288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 6051162634893771505672) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433735) (lf 1106046) (lf 1433735) (lf 1433735)) (node (lf 11363446580124630417428) (lf 1008905280094470196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 44535523156041) (lf 134700240912404) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 7969903241739952013320) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 918836587021303866) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804250415255) (lf 1130507971080994852) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040481) (lf 882806686598234132) (lf 1040481) (lf 1040481))) (node (node (lf 12013854883) (lf 12080513076) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 8265105227498765598796) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825498701855) (lf 1130522265537675312) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 8191183115727181119514) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900799099506311300) (lf 3441003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 15301853284) (lf 4228243495) (lf 4228243495)) (node (lf 1053954476615417994) (lf 1103466580228128776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16711983305) (lf 891787497707831304) (lf 16711983305) (lf 16711983305))) (node (node (lf 14026940557) (lf 954865384912748602) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 8264979114614571089974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 138001997414420) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 936825693675880460) (lf 2007267) (lf 2007267))) (node (node (lf 837755303000948874) (lf 8633895967397272535068) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405495) (lf 1053944574903140410) (lf 106115691405495) (lf 106115691405495)) (node (lf 48934106603593) (lf 1103478676869480486) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 810742502000967812) (lf 116560715481146) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687883331) (lf 8634085149367948017748) (lf 56630687883331) (lf 56630687883331)) (node (lf 122609909481630) (lf 1103512762938409016) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162431) (lf 7969822193439333613606) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8191210153817619808312) (lf 1335429)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1008923972731666518) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772475619) (lf 1130525565414785092) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 1105931) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 8265060173910305767468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8117504253868195217548) (lf 1103500665089097736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234498250) (lf 6789149491433807593480) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5704491029) (lf 117656200593419) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 963870381855916086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 1103496267982045206) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 8781559983183671934988) (lf 8523800631) (lf 8523800631))) (node (node (lf 1826975) (lf 85770363600924) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 918844283602698312) (lf 5033730115) (lf 5033730115)) (node (lf 123709622493385) (lf 1130500274902138922) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162391) (lf 7231952421693516349462) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 8191291218610912624696) (lf 2483101701)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 126452293746778) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 1103512764146368586) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 14227767307) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 1103483073171226636) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897071) (lf 8781478916191355863048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3825393685) (lf 8456634375) (lf 3825393685) (lf 3825393685)) (node (lf 136352328261812) (lf 7527136375461634375738) (lf 136352328261812) (lf 136352328261812)) (node (lf 48934106488855) (lf 1130522264061280282) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 882795691481792532) (lf 2056429) (lf 2056429))) (node (node (lf 123158188507292) (lf 11543756844) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412161093) (lf 1008916275210747976) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 1130504673351368752) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 917594) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 58829979623499) (lf 125352782200932) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695919) (lf 864790093830291508) (lf 1695919) (lf 1695919)) (node (lf 1098979476296319140) (lf 1035926878798266420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62128917192781) (lf 137999715434516) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407076245678) (lf 8781650052977196253192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 50031738740763) (lf 6715389547731715719196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 954865383100809274) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 1130512369127571492) (lf 135804653068487) (lf 135804653068487)) (node (lf 991297) (lf 999900278654697492) (lf 991297) (lf 991297))) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8412724216084984234060) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825364451359) (lf 1103486374658949176) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 7969786163542802956324) (lf 3244337) (lf 3244337)))) (node (node (node (lf 221195) (lf 3260783) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 15704391786) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 136354878750920) (lf 1071931485487005704) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1450129) (lf 1008908580441292858) (lf 1450129) (lf 1450129)) (node (lf 105015777091751) (lf 837769594705231926) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 134704670638100) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651))) (node (node (lf 156132597514260) (lf 8265042150715703230492) (lf 156132597514260) (lf 156132597514260)) (node (lf 864796144299327662) (lf 1053947873035239488) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288983) (lf 1130507971215212582) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 7969732112650693017622) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049348) (lf 126456320278586) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768226848774) (lf 1026937270790029396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401457315920) (lf 1103490773108179006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309887) (lf 7969849215037097885734) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7674737338654227218470) (lf 548869)) (node (lf 10847144912192639614982) (lf 116561118134336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 9150639019429028773972) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101305049) (lf 1130522266477199422) (lf 15101305049) (lf 15101305049))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 16644030584) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1103483072902791176) (lf 130306155323595) (lf 130306155323595)) (node (lf 58830516477995) (lf 7010438362724686807048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812111379) (lf 102263910432826) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 864791192469504054) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839167571) (lf 1130488178931875862) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 7674521151578461880332) (lf 2056371) (lf 2056371))) (node (node (lf 120956816408716) (lf 954848891365916700) (lf 120956816408716) (lf 120956816408716)) (node (lf 1581121) (lf 8634112159970596012096) (lf 1581121) (lf 1581121)) (node (lf 6510288981) (lf 1103492970520854566) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3440973) (lf 7969876246530466807864) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 13422805064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1053959968065929302) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848542276) (lf 1130517868967493702) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046286980976582794) (lf 11543085063) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 1008900880974168108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 6494019600652427411464) (lf 15906726093) (lf 15906726093))) (node (node (lf 5838725143) (lf 9329049690) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 100064014581814) (lf 4362543157) (lf 4362543157)) (node (lf 121510599237843) (lf 1130534358420930582) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130775) (lf 828744798566531092) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454570708) (lf 1103490771766001706) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408153) (lf 8781478923887937257494) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8191327250706466537534) (lf 4630683653)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 136347898544218) (lf 14564270277) (lf 14564270277)) (node (lf 13208400242012121219142) (lf 1130534362313244752) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 963869282344288308) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 1130514566540247052) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291535) (lf 7969876220142187741192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3825377289) (lf 102265050841116) (lf 3825377289) (lf 3825377289)) (node (lf 1414164371814629418) (lf 8486403096093294919738) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511432038939215151126) (lf 1103475378200330276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 137455329968348) (lf 792726996127137812) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 1035937872975020104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008927826794610844) (lf 1103490772168654896) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 8781623039076013375510) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 15033303136) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385855918090) (lf 136347898544240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 738665108095533064) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 837769590141796359) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1116991672091082804) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901350691461298487312) (lf 138000520839188) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 765688905285664780) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957989897410068490) (lf 7527082315773431414812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 1053944574500356154) (lf 34638576148511) (lf 34638576148511)) (node (lf 8191327264458147414166) (lf 1103500666968145956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 936859778536783892) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 112158642667596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 105785658223678075989245982) (lf 1130514569493037112) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 8781415882289246978086) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8191183124523274141738) (lf 548875)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 1035945568885227606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 7527109346167288709164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 1103489669972656136) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407546245323) (lf 7674521149379438624776) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586579) (lf 1103478675795738646) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 7969759128750899150860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375596059) (lf 1026906485403975708) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1116998268758130752) (lf 106115691389105) (lf 106115691389105)) (node (lf 8120967257) (lf 1103500667102363686) (lf 8120967257) (lf 8120967257)) (node (lf 3326221) (lf 7969759134248457289750) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7674737348549831868472) (lf 1335443)) (node (lf 129205167038635) (lf 125358016593996) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 1035951066443415642) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676963) (lf 1130525565549002822) (lf 15906676963) (lf 15906676963))) (node (node (lf 647185) (lf 12080021515) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 9150593961442522431532) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449747535) (lf 1130488178260787212) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 7010591485112017682440) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782210711) (lf 1026943869671735392) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 8634103147273783115830) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854716114) (lf 1130500273828397082) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577650871) (lf 936831191234035732) (lf 16577650871) (lf 16577650871))) (node (node (lf 15101075615) (lf 11543461932) (lf 15101075615) (lf 15101075615)) (node (lf 13624729795) (lf 963880278936961096) (lf 13624729795) (lf 13624729795)) (node (lf 52232909905947) (lf 1130517867088445482) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8781505945485701529622) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 7969930296323065118788) (lf 13221568645)) (node (lf 130303739125925) (lf 126458199326806) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1035951068054077536) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007367) (lf 1130534363252768862) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433739) (lf 917515) (lf 1433739) (lf 1433739)) (node (lf 31339638464533) (lf 1008905279020679220) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040845519) (lf 1130525561656688652) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 7969885227341442498568) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1261056277933637652) (lf 10469720092) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105015911211163) (lf 8486421110491804434490) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881943) (lf 1103483074781839396) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826438225983) (lf 828759092217905172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 109959619412040) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690001999) (lf 1103496269726875696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 7231952423892539605018) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 927853687049044106) (lf 137997836255240) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999717) (lf 828737101985120264) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731940489) (lf 1026920779927552054) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 7822257256844736544822) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573321) (lf 134703328296980) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 882782497342128140) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6862900449933387776138) (lf 810733703289798684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 8634112156672061128762) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076798001593970114710) (lf 1130534359360454692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 1071978764487606292) (lf 3252619) (lf 3252619))) (node (node (lf 125906229502117) (lf 12214730806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 963886876946251860) (lf 1630279) (lf 1630279)) (node (lf 123160269340830) (lf 1130522266074546232) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277113) (lf 7305739406784581795878) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 7674674293757002055728) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 12885934144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 8634085150467459645526) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772459235) (lf 1103500669115629636) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 837764097147093036) (lf 62126769446929) (lf 62126769446929)) (node (lf 121509793800333) (lf 1130514566271811592) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411962027) (lf 6272631650169745866760) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 117657073041494) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8486457137089800208438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134467) (lf 1130511268676403222) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 7674674273965792755724) (lf 2007221) (lf 2007221))) (node (node (lf 1302683) (lf 1053928082228723740) (lf 1302683) (lf 1302683)) (node (lf 106115624272048) (lf 918844281186779208) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622509769) (lf 1103512761730449446) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260687) (lf 7969786155846221561878) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7674755362948341383224) (lf 1089541)) (node (lf 8633913990596238000266) (lf 13691240524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013063) (lf 125352782102618) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 1130517869235929162) (lf 15906676901) (lf 15906676901))) (node (node (lf 253959) (lf 12483387450) (lf 253959) (lf 253959)) (node (lf 3959873587) (lf 6863008549512073887796) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 7674674271766769500168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870386419851398) (lf 126452897923174) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 1053942375879884854) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 1130512368456482842) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 765702099425329172) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15101075601) (lf 128654404042796) (lf 15101075601) (lf 15101075601)) (node (lf 15235375299) (lf 1035937872303833160) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224275482) (lf 1103512761998884906) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 7969876227838769135638) (lf 3440925) (lf 3440925)))) (node (node (node (lf 882795696314450053) (lf 3375457) (lf 8781650087062056714310) (lf 882795696314450053)) (node (lf 130304007577741) (lf 15301640282) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1117015860944175200) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695879) (lf 1032203) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 9150593965840568942644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192783) (lf 137998775795732) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 7969930263337716285448) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 50029725442067) (lf 128653330300956) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 954865381624414266) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122609976631495) (lf 1103489671851704356) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040449) (lf 891813885987192852) (lf 1040449) (lf 1040449))) (node (node (lf 15235080355) (lf 136351522422836) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 963882477960216652) (lf 125908377215173) (lf 125908377215173)) (node (lf 52232909938767) (lf 1130525564072607792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 8191327230915257237530) (lf 3522861) (lf 3522861)))) (node (node (node (lf 109960357789828) (lf 3457387) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (node (lf 1053955576127045770) (lf 1130488177992351752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136354878750920) (lf 909801896485748744) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1187977) (lf 963872584167505978) (lf 1187977) (lf 1187977)) (node (lf 93696104703966975552176150) (lf 8486340043499488362550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 138002265882644) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007251) (lf 972854491231715340) (lf 2007251) (lf 2007251))) (node (node (lf 837756402512576650) (lf 7527172387765978988572) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 1053944575842664506) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426882133) (lf 1130500274633703462) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 7969687076654419230742) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682631049378) (lf 117660227125306) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1008922872280514644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 8191183122324250886182) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8781505964177399201848) (lf 1597573)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 1026938371241181270) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 10470121500) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 918828890439909420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707800064226900869260) (lf 1130522262853320712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234498218) (lf 7231871349203642138632) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5704687637) (lf 117657073336406) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 963870384271835190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522516036) (lf 1130517865746268182) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 693636807732150292) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 1116978477951549468) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7896161336625625464904) (lf 5033746499) (lf 5033746499)) (node (lf 136904298930389) (lf 1130504672948715562) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 7305739397988488773654) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 8781587028970692018232) (lf 4630585349)) (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125705) (lf 128650377511002) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 954862083089530932) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 1130504670935449612) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574767) (lf 7969849198544423469064) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972877333) (lf 9329164400) (lf 5972877333) (lf 5972877333)) (node (lf 1531963) (lf 864793389076840506) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1130525562596212762) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 936838887815544852) (lf 2056413) (lf 2056413))) (node (node (lf 123158188507280) (lf 100067638165556) (lf 123158188507280) (lf 123158188507280)) (node (lf 55530505183301) (lf 9150593976835685220424) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 1103486374122078256) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 7969903249436533407766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 1032282) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 58829979639883) (lf 1053968764158951526) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 7453115184498247565320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 954862086377865268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152768102578) (lf 1053941276368257076) (lf 134152768102578) (lf 134152768102578)) (node (lf 62128917192777) (lf 134701314785300) (lf 62128917192777) (lf 62128917192777)) (node (lf 1076488969238724782) (lf 675616911396077580) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738707987) (lf 6862963500321660567580) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 963872580879171642) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976533143) (lf 1103492970386636836) (lf 122609976533143) (lf 122609976533143)) (node (lf 925793) (lf 1071957873766367252) (lf 925793) (lf 925793))) (node (node (lf 55528894341157) (lf 112162400469046) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 1008918474234003532) (lf 125907840311429) (lf 125907840311429)) (node (lf 69825364418639) (lf 1130507972423172152) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 7305739405685070168100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644882632) (lf 6124994647185017716744) (lf 16644882632) (lf 16644882632))) (node (node (lf 1712273) (lf 1035930177937129530) (lf 1712273) (lf 1712273)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 138003205521428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635))) (node (node (lf 156132597465100) (lf 900805695837372444) (lf 156132597465100) (lf 156132597465100)) (node (lf 864796144299327646) (lf 105560633196608) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 5973401673) (lf 1103489671985922086) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 8191093041535610290198) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1026937271729553492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321437) (lf 1130512370872401982) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 8191210143922015158310) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p45354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a4727515784d2017439d80c1220a1e541c3876f06fa1f148a9c2e50405449689287c0a2a344048828e4721fe07f28a7d153229e329c68291511bee04ec17f8d26a2ab06048985153a29e329c39d837d072237dc8a8c1471a09453e8a4805100c24504038514d853242dc101514b912a1f028a4c0b7228f44d48a15145912e1eb28a1c73d0e761ce412f8263010e0a148875141816e1cf439d87390186031c0648381054a03c412f912984c6443e0e68238816f44546dc80b7226a376c11f8cd301e244546dc91351bb602dc11f8cd3047a35bc88790fb1bee34140288147225141ee23c87392176122c2448e331c42391c02f84ab0736105c89e8e4f098e17c42fa85f70a6e41ea89fc895101544f6255805f031e03043c887950ece1dbc415880f09c6172c1fb513b818244e63d69137912e1e4a89ac19b0e7609fc899c3930701438e8718798a2631cec897c08502e543ee38386fb00c6019418d90faa21f443c896c73b03360e441c0512b81de01c2890c1a121cd443e39d910f222a36e405b827f1bb608f46b7823f19a60bfc6938051224144a60388ca6a24f1e8443f87c6a243341484a9120a24b22543bd512383360e02890c13b194d447e38386f305bd44760268070a23704dc039843b0ac9446623c8462a22f226c44351158e761ce414bc087052d442e2448472a14b022485250e3840622a63ba87c8816f1ce438286fb137a26bc05b88a9035206847278d410bb216c44d68e3f217615ba454c9bd11521d5c4d348ab809601c2439c89910e522a68718739136e1cec4d288ab115236e4111910aa1c722ac39d89a5135e25040b990e2816f22ac0d29107016e3502889c2ff026144363e480c10eea1e62883c73b220d02de88881a50e7226dc39d89a5115622a46dc8223135e05644a0910b06fa0b9418680b71b3122a639d8739052f0a1411a40b7935e1cec4d28159128237dc45388a90e7226dc05b81c90446080c3e2876f0f2a442c4d3838101ba09fc6ed910d1c9e43fc06082971371443637d86f30be2180c39b832b1375442e45388a9135e26f405b8387072606d46ed89b1220217344b1ce4703fb41cc72740b78e7602dc05d8189221a35040c58d2712c6442c1c287d905ca0c343b38d990f82080c88481c31b7222ac86341f783ee00740fe51118e760bfc887c39106f944360c480b101561cec042817302f206046828cd3008202443c3876b0fb6442e0c480bb01561cec4b18381070e0e4c14c8ddaa21302ec05b8aa98392080a4b1c189017602dc05880ab0e76033c06e828904fe0a148848d991bb636e472781c90bea17c44b1837d05ca080c3e087c30ece1dac3ec87cf053208945548d4102ee043c6938d05027e180c7264aa98df61bcc0c5815d1a4e0bfc2a78df70e6e0cac5544963831202ec05880ab070e442c14c8d410fb21d9c3e681b5044a05740a98962a2171cec0da8172a2131cec0c9818f1a4e3504883c10f02ed441614c910381821f6444a8790a2031ce407682990fb21d9c3c880c1095212ac87e50ff8e7212dc25990fd9c6642ec71f50fb8e76034c06a8384a1f31cec0cd8384a1ef43bc6b750f58e76031c879c0c9070943c6032828921df072c10950ed80ca0a240e58214a1d7007c01981f4a1d303dc03850e78e7643960428176956b1d443ac8ab4a1c705646a0437f8e0a1bec206840f099615a21bec37f01b20df2870c71507a6170429650d3a1a61fc286fc7150b2a1cda86ec1d503ae1c3a04cc0990949436e0ac817c8fc722643f150d98e2e43622a2c71f07e6151286cc2b905bd435e394871106661cda86ac7110a22165429747ed91361fb2869c89b0fc14346284852085eb04a417a488b91161bba3dbc7b7106f224c41b484591362112867c835107f226c41f50cd82360b4a3f2c7b711261f92865c7230afa43260948546a18f0a14118450f850608ca281c5090a1e0f1400b8805112a1d9227cc4f90196140a2bac5750a0e147a862c01b00620f92861c35506b2021c0e68285046543062af8557023142fe03080f900e142f62dd90bc80ef01842298076a17b06f40dd819b072d15b61d7856ca177022426283af08ed42e614d90b78f8222543ec43598e760d623fac8950fe942d606580db037542ce03080f700e542c6408887f0f4142be20690ad8c9e196438750ab85760b72854c0d101ae00d20e7c1cf03a21c3a853c067098a102a852c4c708ed428e39a85aca143018407f844f00e5427e07b81990371427626780dea1371bf43848568a13306742f6509781ee06640dd509581ee424e0308070889303dc030844900e542468399070838316f425241bd8382031c0de508f80c2114403a508d8d5e1d1a845c6052113130428050878e721cec5bb50858d0219ec3928736a1070184840c44b00e941fe07e907d872a0ab283dc3f709c641e64059077912a20aa83ac2810db915b604484c508dd159e2b686ff0acd18263048746a0e3325c2d88ca28bdf02241d49070885f12fc033842f074e10322f5c5ef01b617aa839c19d0c0a13042f8444580c203ec2228072a0e3121425e846ea0df12fc21d840aa0db145c28c870d0dee0b74835c1f303d600d2834c5c50e8d419e0e9823090c3226443045b988ba16e2832c4ef09ee037a831c11702e1418628985150069417e0e98283043541762e5850b0b69) (q (ReplayFast.packedGroup 6 0x22ac65a51f5820604248fa52018a6e150c2fa8d94a3ff03b406051fd91361fc28fdc0ff23f3182c0df51f781d2039487c910b18d547d68908d2a9713036c1c244898e72022485d8473198a12247134b878e722e1c5c486bb17191dae04091711a5a03043c987950ed61dbc3d6879f02c604ac2d885370bea36d28f9d11501c203b407480e51b5e320465b819b072201840258073010602948f8c4f1037d2ace88a81a119c644c40bc805d04da1cec39c839122aa0df465b82e5008202443c287870ece1dac3e087db04120a6c35a86bb156547be29d8c10a3db08f465951eb8e761c1c37d819b225a0c6c1c251e99b1219147115185a30a02528f3c8970f0d479639d8c4516f2087c0ae9103a2060a6a8f1cd8d221632d28f0c2e51551477e39c8d2b1a72191485d8d36a3bb154c30651db81da41cc6c651d99c4e471c72151d7998a471c66751178dde445c42f47498e9231028eac6bb0d6a31028e9c0f523a3014405051cb8102472c02e81a5238e36d439d818f23a203048828795070e1dbc1be87c505ca08228e5c06301c203b407480e51b5e32048e58cb6a3a306948e38db50b62063c040805d220e08ec87a80c101c203b407480e51b5e320465b91c1087646ea87ac23b0102017439d87930f2a1dac3b787ad103a1f14104820505ca004400a90f5070a058c23180cf02f211e404780a7196d473e03f805d0392467c11387c3239b225c3e751cb809610ec0395149a2921f128e4c05d233d471e2659192a38b1adc61e50b99b12325c8cf80e92171470e3c888950f094706041804b014146fe35b8994a37b1cec39c8b730d6e2dba4c9c73b18762dc40ac8992a377018c03991b98e7e012c0c351b780721dd403782050ef600543b3880b07f1442e25e910aa36b12d425c8e22a2fb20543bcc0c10ef21e6a3bac7c10f921d9c3ba877b102645f28d9c76f23631e5406051afa1f209b439d91671a5a36a46d78c8109721b9461d8b7102ba46b606087910f2a1d9c3b7877b101e45f68be806ea35703041fc87952353224440751a7849a08d28d2c7c910a6204a8d1c05d00be361262fc07f04da1cec39c91a3095e1b9462f8c3b16e2087c14d87d90ece1e443e080c1233e057469551a39b1a389c8cf84b90f921dd440983f907fa0e7c29b8e37098e17d28d0c1c30471467e0e48204a33b0e7c1ff510b81061ce4885519b873e150c1ff5199805e08e28cbc05d0e761ce41018aa9038636748cac285047136f639d82e505d60df41c88dbca327157c2fa51918e7212d425c918f9b9a42ec6e451658d0a0e7c2d88468a20f02148834deb80fe08fc072800899bb42ec7174cbf99ba450c88a82890e7637ac65f8d9f03360e1418691651a19463625784bb1b5e41cc6da518b820604248908d2ca2df34dc85d8d38997f45bc05b8cdd1bd6450c144873b03360e14186918b197e4634656511d81ee4472847c04d211d460607684af23010a7614e80c0a31b04f4655518b847e462639c89b7137a1adc4dc518781220a648c2c7872307225c3ed516f9bd60a2439d819b070a0c348b75161811212f406f4deb851244b266ec28900ca33740e59161033637aa5c5c8910f3d2e2639c8b9117161b045c451798f3e452644887949bd70a240788cdd00a2020c8a48065016e1cec1c0838501be0e1c18691551bd608ec8bc518181821b9414ec799053a1f7e3ba87dea2f31cec39c917922e245cc8bf9073098e46040c58d1f1a361b943428b7502ba30fa8c0c7391a7634e4372868514f945fe8bd8d3f0326341a8bdc18b031e34928bcd17922f634428bec00707f145ee6de806500e205046425179a2ce129c00480ed01d245e4640908f1b5d45e607480650e7201c463b90f9097a424464b91778d0a296a004c26d0e720a6488287d90012016c02f87671a1a34643e690bb044e45d63428d1aa2cf01f403f8d2ca1f303b40748c9a9bd7072c02887070de60b7c0fa4cdd8512020c8a48065016e1cf439d87070e0a1bcc12e90f903360e041c2838705fa0c3416e80f101be455408c916719ba26848ba82cf1b3e344c6de8d3104e637aa8bac7070e0a04646738cd719b209b46f5c18b00fa129c04187050e06016c88280ed01d245dc09e8deb22ea32228bbc0830e0a1c0c6378cfb22eb012c25e84bf014a42a424983b8a2e734bc0c58d10a2e334b40c58d0ca2cf45bc8b38cdca2df34446de813d19cd459e11e916699bb34246a8813d19b91e7644a879ca2db0194038516b8a8604aa8b4c28900ca458617e82128f6321fc3d850f98e7a0a24041914904ba02dc87c82fd061a083c8ae916122be459e6868d9f22cb04f467151638336037a8b0c73914ee2a0435d8a7c9ab3356463d841b1ab9457e39d821f14061b044fe515d8e7226dc4de914f8d8226d287cc28921f1452639d873922b902de39e873b0e7202dc8a48083229e4504144913504ba45760e98238a2b718fc1ff5141a29e35bc6cc81c500ba02dc11d873d0e76450405580bb031244d46ed825d050a0e141c0915985ca0e1c8a65141a28244d46ed5141a29e35bc6cc81c52292020c8a080b704761cf439d87390e0e1c1437d829104ba0a1411c801d004a00bc8908d4100fa45648ab80ed01d2391c653819b225a41cc850838501be0c6c25f85650265456639d82850e7245240418239004a450425390ff01be) (ReplayFast.packedGroup 6 0x9340e681f4a51b1e4c0605139868a030489c8160a51736741a28dc0a513021c92a52878e721cec0438247046d45a60e59168a50b04ec6755283a4121e22940c345044916de28585cb0b6d49f639d927ca4ff0194919527d834209fc1c0527b80fe089293cc1490286335a93bc73d0e721cec131826124eb09ec11c52558e721cec92a520b8cae0a2c90552739a0e050c69e5271872a0c62937c395062d49b613e926b81fa0ab2934c83324cf1ffc3c752658faa1e36429878ca4c709f4156526181e6094c153525f810603cc12991d0a4bb44d4697525b809a42523bcc7791065496603092578e7e061c8dc912aa4ab074c1418238a4a71f5400b88530ee54946692874f1a4d493e13e8212a49b1b6c6a05247833204c2920c6db1a4d48ce13e90eea44f066c89a86f30e0e44848aa82df005e006c8a181f49a63195c10c4adf8e0e1bcc1704a7f8cba0862423c899108d274e3a98ade8fe348cc63241738e722a04913817313a634cc1c88d310fe204f466c41738e722a04465873b032e05cc0da924093a71fc409187390e7627fc54087070df60d741b489ed248e0c623f8c7390de61c1c3f889d314fe0b7a924c799018129fe39c87f113a61cec4ff8a8114fe44441c89226a22334cc8838d1494ff0d8c1b48a11065e27b23f8c7390e7627fc52d8a810e7e1bcc38282b50fe229fc19082d32492441c8888d33023e046c1b18a4312ae284429781b514ca173469f924b8a9e17aa924c7390e7627fc15a87f114fe0c8416881dd0e7a341c0cb9155195a49241ca8d1104c6090c4db52498e7248a654092278eae284253fc7390e76232c9228a7f1a0e065c0bb801b19ae1cfc37987390e0a047c0a581471486348c63984490a6529fe39c86f30df6441c1948a7f0e6e48a4521811f19b11fc639c873b13fe0ad454087070df61fac3f08803113620f43f89227069227b41ae924906324914883873914b61bcc37d832914fe1cdc2b892291486047c86852298e72296c540859f0b2a29942f59228a4931ce4540873b13fe0ad43f0889b0fe20d241b18a11244e27b4923c3332485491668991071a61490e3a88a7ea4831d54532523f856a0b4a91dc2b50691421e11c8da0960b0e1c39c873b160a48ec843523d8dca2dd25c6c05d0e721cec5548203234234b2582c739160a0d7c1b48b8c960b1ce459c8363160948ee1b28af8a47308ac3e888910f8a48de8cf92358c7e1b52919c75918c548c670084b51c1548b604287390e7648b2917c1a1070948b611b8235005e0364873522b838608da914c5cd1a7d441e0cf9106a44f0adc1b48348a4471ce4146918989861b6a058c0b1231202da838cd2d0d0a34e2453d07118ed02c688a819b0df61c1c146873b070a02c4911831b220e459c8fa8381070e1ce44de89a5135e229c36d84a70992130c2679225220a03b47218e370b6234ea912c15d0bba34fa911c28d24431ce432b86d6a43f130c06f51f584ce09a46b9518b899e17c28b5c05b1b6a36a48c5819322d502d61cf801681630a4405880b523e948769028384a40312dc2599200a43703bc8e0520f851a483639c86daa227018c0d29112a4171ce436b4ab3851a1ce40e48ab322ad481606d86da9567129c36d40b1816202d6146912c816302d40c480b100c22acc873915d803643a2559c189212a46e41c880f7037102c639c89b7016a02c405580b7222a44448ae8ab322e1457613481ff00ba1c0c37d87390d0a45744de863f0cda1adc85d90b8816b0a4405a51ed818244dc3e747cd912a1f328c6d20d23da32da03bc04d00ed424603080fb08a201e23b7c6010ad51dae39c8dad217636a23b3c05d04da03043ca876f0f8a1e443b387d90e761ce40e4919f1552455c31f82e522be0df454083870d760a7a05ad1f5016a02da363c087050a1cec39c8235047208ec0e19156816b482c888826d0e761ce40cd912d0722032406780dd050a0df40dc82e502f202d43b59143013e455423986c7241e03a487c8c8118ee42448bb46c7992e03a490740b5815e02d425784b5097612e48c692050d8e1d9c3c291f71c6e41cc71d51f78e7211cc24484790072024a3b5c73b07220df4172912d050a0374067805d04da1ce43b590bb08ee47dc018912122ce03043ca876f0f8a485a90cc1c90c8a082a90bc05d155208243228da88ed71cec1c8837d05ca44b4142805d04da1dac64b8dad01d201fc90ac0c12427452455451f391221f123b5c1790e760e441be82e5225a0a1406e819b22220174136921322aa1dac342920f0e7203a487c8c772122296a3b5cd0d231647cc3b5521381020174136921101821e543b787c5242601741368aa8a4273434671813b1901484607480e518d5483e8b3805d01821e543b787c5155234348c5876b1b594836121823f1a91482e030819b072203dc0dc80712372006c873520991221dfa363c05d04da1ce43c887c10182467c36186c71501481639c8c972176324a8fad11123e9480e3428d88a3eb32fc8fa8d73050a47aa8faccbf23ea342a900cd89217636128fac07f197e47d405b826d0e76066c89683910192035406e837d05ca480c900920522f2481e25784bb1b1a41cc6ca5205832636542f8860319c204fc6c8517980b603048bc812aa4031ce429b92010bea36146ca90bb1b121a1452d85d91501480e07480e518fe))) (q (ReplayFast.packedGroup 6 0x18fc3228d190ee7104c206843d0ad11d26886820485e706b406d80d90e7249040d68d0b033a349495781971a0e1ce41798d1b074b16c41d1c6850e910bce17781971a0e01f406d80cd00b21ce485d84771a320e641d486451a2e00fc20d83f9101a225c3b48017020e335a177c0d9019a1ce439d81c3039208e468641ad8e0e1bec091920105de0bcc1ae82f1063e0e943b981ad01c6067417883a302821e321d1c10905e209d406d80d9019a016439c873b07460d145758209040618fc0e181c50dbe08e48878d491b7232dc3a7925f03562c1a575c1890f921f1442988910f461fe409583710ba2176458081af164106b617883a5021201f413a818900b205040ce878d035a071410187c90f8a214c44887990f461fe4060812b0bbe0dc23c6c73b1be6375c1ca8b010f1a2ba23b9d20105de0bcc17881230e0e1bec1ae831f074a016407492eb0ee60674727807d04ea1cec5758db5068a276a575c18901b6036406687390e7608e411a8033047611dc88284b51c751dce02c827505e203a497583a500fa065c0c480d9019a0e8c3b9874f09764aea4b9d2b901811dce39c873b22a24a7c11d8234874b09d40cb818901b60364066873925e62e343e288910ff20dc43a7924c835b03641d18345221e0e941ca8b01160e05642e68973035a2c0a1d2cd9f250e35421d1c73b15d62bca179c19725fa34cc90081230e0e1bec18f80d9033a4bec17792ff05d6377c17983a325d6382a1d1c1971a6601f484381230312036402c873904ee12ec1d192ad0ee608143e488530f32204c06083a501c6380466085b104922df4400c6851b411dce39c86451bfe42ec70085b114150e8e13b805901d203043c88795112a22443ec87c5053e081435a863f170d0bce0cb8d3300fa062406380d9019a016439c873b03560e5495680e904d24bac70584bb220a08ec11a8da11bd608f466091d11aa90bbe091819701b24be40ce82ef23d634ca177c0d902464be497d920101b61c1c37d873925fa0c7c96e9087021201f40c480db01b2034c02c873905de381407584ad01821e443c98795112a225c448877b0ed21eb440e87c5040a18fc36f8e0b0c8a37fc85d8e010b62058c0bc82f30732001c1c6c40d082a01ba179c0c7019a016400b8463006e00e423c80a319810bbe97f82eb1bbe0bcc17790870212048c02c83a3040a1f244298813074a380425985b107190e9606d80cd0e7242ec23b8dff0732150c25b83fe8747036c06c80d30e7e1bcc37d87390e0a18fc36f8e0b0c8a37fc21c842f082215a4305853321450e3603e818900b21e643b987b30182058c074817925ce0e3400b880107460e94980c8991113222437752ffa10e042403e818900b21ce497f82030f92214c3cc87a30256050c2a18e071bfe42ec70084b30b62030459380eb0ba238143058b20a5ff036c06c873925bb09dc96e52fd824603648f552fba3d6382297cd20102461c1c37d835d05e20c7c97c478d80fa09d406c80cd00b21ce439d834502b236d411c82350492070c11d8ccf0406038c01c80910f1a1f2297cc73b13e24bde1b189daa5eb07241a2823b04494bce0ce8d3ea5e322443e2820295eb182c21b850095d7042403e85c90246062437d873b0e0a2bf42ed85cd0bb245e457a8af10ad2165c0368aeaa403048c0cb80db01b2033438386fb0e721cec3828d2b23d6067418f8d7d1b2a480495f85b11b1242ec23b8d850ade00cc2a182391ae60d14578836516c14afe39d92bf06be0d945b5520181b2036c39c920125e12c0639d8b0117020da459f5201833a365406c812323d635f438386fb063e065c69587390e761c143a792011ae60d1457e8b6b0b62362409490bb0ade2d82900c19d1b2a036409191eb1afa1d3c13c92010e0e1bec18f81971a5601f40c480db019a016439c873b047208d4019823b08ee36242d88b81164e0ba46bd83951aee03a488252f18db63662977cb350d6e2cca976c34506d94bae06d80d924194ba690487dca5cf031c0668037007200fc66092e71bf5421e06c80cd0e721cec0e181c9210d4b9e24980a2a5cb14dc2fb85eaa5c718fc36f52e19b724a1c6b752df84e2099c6e052dd8db6382a96dc0db01b21ce425884b51c5e393c96cc6690dbd4b5e3428e3aa4031ce490052d584f236e2969cda105d2367a968ce0105d2379a6acc0db019a016403487391ac242ec23b8d5d07320ea42a18d5907ed456e06d80d901a6033439c8e01217611dc6ff80330732150c8ad821aa59f150c5b050ef81b2034c87750f785ca036406990f6a59b106c1fc52cb8c7e0852964c371258f0e1c15652c581b6036439c92c38cae1b7a960c4bb21fd45268a48208a57f1cec593836315e54af63a78370a57703041b892b98f2e4ade43f87faa56b031c06c82aca56708ec15352b1849232b2957c739096612dc68d90bb1a314ab66e082f11a2148be39d827f245d4aae5828b40a26f005c06091370ed14aa63cc82250fab214c3ea52a7a26a3682887c7390e7635346ce8087221d4a7e94f8d40a50f073494352a584f61b6a951c80f07ed4a8603181a70a9e04ca94fc3451b714a76688813b19cd4a4e0c6807d252520264488808a537073412f529984f635ca94bc7ff1029092604187390e76092411a529585021b6a949c36d02c21ff442987b2a523470c060528f80a2) (q (ReplayFast.packedGroup 6 0x1d3c96b53158f3603028adcaeb032e06b494491670312036c06c80d3019a016439c819b033a4b9c98592b925b603043cb879910fe214c3fd88812146456c85d9311068a493471d874f06de0dcc1728761043218fc366524d868a1ce439d924ca62734942d88d1aa623393c2d890fca2b74a2495c83450e7238cc71785b10e9e388c1b9847705ca456a987cd27096a346a986d2891b524804983530ba61609c41398dff2402382a985d2891b4236a49008d16a60f1dac25a8db8a2df345c8b752db81b6036439c920d258238bc96d9240a1fb1ce487e52e78e7237fc70490bb0b62380295cc76b0b6236d2575c197035a4a248b3818900b2428c95c8aeb1a8234b4983827301814b163428e00a2cb1adc5b44aeba2ca2bac85183ef035a4a2437d87390e0a066c0ce90f71b42382c9628d150ade150c70086850b6230428b7cda104e6382a8b2caeb2572428c0cb81ad2512459c0c48059024606948b78da11c1609cc0608793112e207496291651c014b160cb81ad2512459c95c818900b22bac8518e0b1b4209cc06080db01b2034c06687391ab311dc95d83a91bf52bae95c90a3032e06b494491670312016468b80c10f261e543cb8897112221fc3d6880f109e2bac9838199033a49446ac92c502c2041c0848cd6a58b06740cc81ad2512065c06d80cd00b21ce494f8345258a36bc6868db51b5a107c2a1847707320fda928d1670e764b9c5b5816702124942973d29f068a34346da874f0a86179a6acc179032e06b494491672572062402c90a31a2e0304983819d03322bac3cb887f0ff61e54448880f0f26225c3e787ad0012034c0ac930b261a4c3c9739311047608946ac81c71a114c4606d80c7019a1cfc39e87390142029c00f805308ee126a973c7050df60fbc2b7873b25ce334c8778caca61f4a2468b925f24664b9c66982e50e9e0dca986c7050df60fbc2b7873b011605ec9738d0521de335a6acc197035a4a248b382250452071c6b78d6b0d0a3562985c7050df60fbc2b7873b1b7234348778db4a61341fc18c5307a572428c0d6819701b6036406980cd0e724b5423b92bb075234d2982c47908e54c0e23c84e295d7065c0d6928922ce4ae40c480592146345c060879710fe213c57592d5260636e49628daca607428c57592d5032e06b494491672572062402c8d1701821e4c44b87cf068a4c14112823b26054c168518aeb25aa0d140cb81ad2512459c95c818900b2345c060879710fe1fec00480c701b2034c0e192891a2e084c17292c706d94c0e00492ff818e4bf606c82aaa5f7086415382e5070e0db297cc01d04294b9e6928d01199e04240bd8160a5bb1c142e486fb07de15bc39d8b6b16c216c496cc5431a354b560d69289032e4b3e0b990711a814b363428468a58b06240cc819d1a1a36d42a1874f0b62179a68bc27125a92bae95c90a3032e06b494491670312036c06c80d3019a016439c845708e611dc2428aeb1b72369413c92bb01812bae01992b92146065c0d6928922ce062406c80d300b209c40608aeb2576388469a874f068a06642e483ef0df61cec382856f259e345a95dc7951122203c1cc803300b2106c96583f895d7065c0d6928922ce4ae40c4805904e203043ca8891101e0364069819d25962baa95cd0a3097212dc0ce8e4ea56311dc6d650f7833a066c7044009835a002487b8dc1258a32fa87bc1ad251200246ce81971a5e0d1406d80d90e721cec87b8dc9217637349008ddb249b1a143a58b76a4031ce496c51ad84e20d14009801502ce118411550f7832e002469781ad251236741a292c521ee376a8adc033042543de1f786fb0e761c140cc819d1a2215bc6eb90ef8a861d3c5b04009835a4b1400443a580b246b2004c197035a4a248b380590e7232fc6f58009033a34cc7058da11c12066468a8109074a456a004d201035a4a2465f8deb21ee002425a924c801306740d68cbf251237ac90090f7032e459c0c4805901821e443cb889510fe1f643fd80090e9e4bcc6da834506da0b9487792b11ad500260cb81ad2512459c65f8deb03120164060879710fe1fec0cc920106de002468683451a0d00260cb81ad2512459c65f8deb03120164060879710fe1fec900836f033243dc00490ff8276338a004c197035a4a248b38189068a05cc10f8008a1ef065c0d6928922ce062402c8db9253e067472790ff01821e443cb889510fe1f643fd836d21ee4ac611e8298a40301640cb81ad197e4a246f5838b24012bae06d80cd00b21ce471d90bb08ee38bc1cc83a915d5493639c84bb24994abe11e8a96a49b12e40ce8b02a48342ec71d5201a512459c39c819d1a66382c6d08e0903323454084915b0d0a16c43ab8c40a2b706245c380c10f2a224440787391c02456c85d82e51bfe47462a19178a36b46d471984b11c7d45be70481a71a2945463c880c0a21b442c70050a3a58a06b26f5d2df04d636826a8d1671a5a33760e48748971b1ce425984b722dd2e1e39c84b3096e380485d8dfe960f2c1c13b82791af92c1e6cc82751c152c0e66e8e3a95d74b3470e438d8ef60e323c6cda11b5a1d3c2d88c3c85e7191496642ef8d0a2d9a0d6c199033a06b40cb818901b2033402c87390e76341c6858d2500fa0bbc95782f31a1a08e401992eb1a4e09dc3c6874901d2038c9588d108f1b036c06986fb0e0a) (ReplayFast.packedGroup 6 0x1640e1801503920fe49658d88a27b05e439f873d047644f405080a700a6126a89ece37095a1cfc39e873b0942331c0478b550b9a138a877c5b1031e01f405a9327044343bc3b540b58e721cec71b8dad095a021c92a823916c2070c992402182ba057c1108021227a0a3405a8e08a27b349405a8e09225a05046f9402182b2057403e8059004244f4269933304ca0a041468287221a36845c38dc101c600e411f929101214cde01380dea63b130c906513d804201f439f873d0e724c7404484c908e611dc23c839907521294045933304ca0a34886913d25cd4cce39c9335263b00842d8822126263804146912d256305046f340218b621ce439d8345263a0094010802701aa035c11c92b08443057c0ae80090e721cec11080b51c120a341c2830d1b2a4624004828d0e760e1417280590e72390c0759215266a38ea90ace4300fa12a499992151b694cce72184a900fa1b1c8abd1351bad02d603e87390e760d146da808724aa0a1c99382391b2a38ec0e181cd04ea35ac01e80b52312390a05ac0590e7203ac2548749018218fc3c986df112e13343b480b51c5d0886031931d04424b9c9118063263a0884973828d0b62057403e873922ae4cd4998ce37095a4cca8abc22100c64c742d8815d22ae4ae425693271c6d0886031931d0b62057c0ac815d00fa016439c84b726624cdc26984c32446443470080e300720224239847708f20e6404987890f0e224444b876d0f26005c11080c0a66f05742d88063263a12dc998807d0e7e1cf439c933301121324239847708f20e641d484a501164cdc132828d23de443299bc73900fa05742d884b726664cd626486daa667002402c873b1c0238dc14680eb070a0b941868d89242b09bc90a50e3a1c60302998c73922ae130c9628da1265f0a3436d515780c6002439f873d0e72455c04484c908e64c9c23b8da107520a34252932d81e2037a8abc07d0e721cec6d68e011c6e021c1429255046a03ac11c8d890476070c8ab932ba26a373298ec5b102ba01f439c873b068a4c7495c808724aa0a1c11c81c3264e388c99284bf0db54ca607a8262a64f1cec0438739050e08e401984c908ed4c9602c87391c4638dc6c484cd01d612b413a86df264718fc3a4531d868a16c40ac815d00fa002402c8739096e43bc26980ff09864b146d6915b011211cc071803901be11e40498265252143be25b85b100fa002439f873d0e722d8404484c908e611dc23c803307320ea425290ef01e247bc06f82871b5d2d8602c87390e7636b471b808724aa0a1c0758b60a5ab099436d52c589861ce4929c2870db547be03e913d81d6107c89e50ef8e721cec132826b01be08e40798d9c96c308e420f8d89039a09d46b081ad818200f4056c795241201ba004c73901b2036c0cb800901c603ac0568caf1a76442c36d92d4815b002407580e301b6036439c873b03360674056848916c248340d690ef1c1238ec727834505dd43be0d68b610012038c07580db015a12240cd87390e7643bc5b38b6b23de1d3c96251ef96c21cec8778b6b01b2036c00480eb241a06646938e4723de2d7c29d85d11c9a182c5b151ef96c2066406c80db001203ac056920d1c8e38cc0ce86fb0e761c142b4843700da2d12877c1ad01b2036c00480eb015a48345b080e3091206740cd81990df61ce438283451a2a382c700868521de15a48f78e06a1df066c06d800901d602b40d683451c0a43bc6ff41ad81b2036c0d6800901d602b49068b61033a066c0cc928901a636846d48d0d1b6a36e46d7874f24a6305429d8db1086e4b7632e8410a4a7036406d81ad001203ac056920d251236e40cd8da1033a36d43a781991b5e36a45b086fb0e0a15a421b806d17752d8600480e301d6036c0568489033a066c0cc81ad2512036437d873b0e0a4b9c95c9253068a483498892dd1c761d3c98e85691c7214ec5b0531d815a036c00480e301d6122496e8e3721de388a96ec0ad033a002407180eb0332494c2d88e2f25ba050c72452dd801203ac0ce8e4301b643be0638af4a147182c28040ad833a066c0cc800901d6038c0d692890df61ce439d870507de15bc85180ad25b64b741a28b6716be2dac98586850e9e2bac8778d24a617393c2a18d26a5bb1c1437d83ef0ade1ce47048d151c163814660854322164b1460852db8e0a1bec1f7856f1b4234346da8db90a861d3c60a40ada1461c140ce86fb03320fbc2b7819b001203ac07180e9035a4a248ad9253221a0d148778aeb0b6202b46eb50efa4c243bc969cccf2216390a877c73b21dd4986669910b1c8d2bae71f8e3b0e9e4b72056c1ad2512002407180eb033a456c0cd910d068a06649298109214602b40cb916701b20e7c2d88e4f199e1a145758d6b24be06ac930510d9c12381466085b12219494e9898cad2216347a8adcdb5196e36bc2d8910b1b592bae02c803d038e494c1154009835a065c06d80d90e722bac0048d372176480496a400995d600240cb81ad2512459c0c480db01b201648ad81990336067498592db01821e4c3cb889710fe1eb43e7881d0ff6213c98e92010e724c7485d92d326364c5c0848167068a4c86704931f8746380298dcd272636382a969cda11a1a36d46dc874f0bc61d8c1b88b81072a4b4a98ecd191b5237fc98dc10926330d140b353179a2a346c8d692cca5af)))) (q (q (ReplayFast.packedGroup 6 0x384421c803f0822103403785370732109c00b8e390402154c8bc9312921703043cc885311021b8c36640b582b600842d88e3f2582063c03e800900b202d46d6827315d6242c700932b01821e543cb889110fe1f143fd935324714cae074932a921736b439d83450e9e2434485935181fe037a575c0210b6238fc05a8dad04e64b040c7807d00b21cec57580c101d2373489a8e01068a1d3c5014aeb804216c471f80b51b5a09cc0ad80090e761e5444887c515d638041c282e523ba4d4c6c44aeb8f2e21fc3fd84bf1c46032c06b8e3f04e6063c37d8705068a1d3c1b9836f15d60b941c38137037e182c2b2513d81960ab253fce3f0e061bec39d9350816b00842d88e3f2582063c03e8a7f016a0e3253fc0e901c637341248cc682b700842d88e3f2582063c03e800900b238dc0758a7f04ca03043cb887f0ff644f46d6815b1c020a2413f934f9b121d9c6e6415b819203542d88e371c7e1cec1a2874f02b609f49a7415b8b6238fc3a783450e061bec39d815b26a319b48f48b72a27b4b0403e818f1c6e03ac02c826501821e4444a87d91c7e0a1413d8e011b9a1b9489e4a7f8b6238dc07580211c7e4b040c7807d0012016453f838d1b5a09cc06087950f2e224443f87c50ff648e403293511c024d4e89a8cbea6a338dc71f873b068a1d3c48680df01fa4d3e6e692b18dca2de291cc27300121cec6c492391c020e1417291dca47309cc0c7873b068a1d3c486890b06de037c07e838b1b990e3602c87390e76021c92a82391b12009401981c3039a09dc6b080c1007a1e443a488950c7e0e348f44a7f8b6238dc07580211c7e4b040c7807d0012016439d80d7019613441f780b51b5a09cc06087950f2e224443f87c50ff629fc973838505ca47746c4830d05fa4ac498951dd80b22aa253fc5b11c7e09cc0c783450e9e0dcc1728a7f02b70d140c782730e9e0dcc172836f070e16c439f8d8905e24c4c09b91dd037d02d606b80d1004216c471f92c1031e01f400480590e721cec92a82391b1200bc0e1827701821e5444887c504060b94098838526260bc4700402180fa016439c8021016a056c04490bb09924c9c23b8e2f1b6a0ea470e803f083648e4721910b199e038c9a4826505020a2c6eb8d95047e0724112806f24121f429a4c4c9241948e603e805901d612ac9068265051a38240c680ac82b702d4010807d00b21ce471d815b09864d24132828105160a341438dd71b2a38246da80e9039206349a7845f24714d3e261934d80b24d2e39c9188a6934c740adc0b51c7601f402c87391c8603ac254815b01ba0994145828d050e36547048db5039206348c453478fb244f20adc73902b61b6a9a2c29f216e2aa26b5c4a900b20e7c6b5532980b235ae20f83f882b702d471d8e43095203ac00480590e721cec06884cd1c5e0e7c20f93451c120e14172815b1b6a35ac05d917b061a365490acaa9052a1dd26b5c41f016a38ec1cf84a900b21ce49948e3b095203ac03e8059101e22443ca80c104ce455a0adc0090e760e141728e4301d601f402c873924aa08e46ca81c3039a35ac01e806f0ef622543b2801702b648529a2c0b5099a38bc20f839f01a212a4075807d00b21ce40c682211b6a09c406087951122203c994c3f9052b18fc36b422180b21ce439d9255047236540e68275035a35aa05ac07d0e72063c2d880b5019e0374132828105160a341438221052a36849738e011b8211cc242847701d20e6491a9342852b088426980b5050e0a2c140826501ba033c2d8818f004201f439c9329217611cc885848508ee0e6499e934100b21ce436a863f2686361414a8dc8a687016425b91b3267d4d0607480e319754cfe02c880f0f8a0fe420d919f1b014cf62d8818f00fa01648ad876b1b4a038c01c84b726794ca6143828b0502099406e80591b5a37346c480e9052b072439c873b0daa18fc10287490f8a176c4488b790fa21fe4112829506dd088605a828d04ca037406785b10e7208849738e011c0a3376239847708f20e648f74221816a0a2c140826501ba033c2d8818f00fa1ce41109329217611cc23b847907320ea491a8cdca67b106c056c0ad01814ce641584e499bb063c03e8cdd1ba2389c70a80e9096e4cc620d83a499bb063c03e805901d612b48f78cdd1b094ca602c87391c6e362407584ad0392462691a8748a27b0e2c14f4221816a0a1c06a85b1031e088205ac73923121ce436d80b5227a16c40c7807d00121cec25384cd0992388c70093311c6e0e1498980eb05ca04242a1917904ce4caa89ec5b1031e1ce436d807d01a2129c2648e011c6e36b407592551b121b1c99540b58e72462405a50ef8e721cec0438239004a4ca205ac739266a02d413893390b62063c010807d00b21ce49898e37021203ac25680c10f221e4c3ca8895112e224441587ad0f9e203c0b086db1c6e12b407580d101ae032c2668e23083e4b2c89e8224816b16c40c7807d0e7202d487780890992009c23b53398e72462499c53298e7a1ce439d8087046a08e406f81cd26514ce603180210e7243bc13893350e724ce436d533b895a03ac02c841f09d2172c1fe533980fa16c471b80eb031e016425680c10f2a22444078793112e1f3c3d68791112a20ac031800901a2032c2668e23083e4b2c112913d02c2040c009933387ee4c9629b8132a597) (q (ReplayFast.packedGroup 6 0xbcc07480e301d6443413f8cdc85e7008405a815b09ea2dcc53f80890e72037423b83a90732099485d92c1031e01f402c80c10f221e5444a88910ef6203c179827f267a4d0c32286431b010bce0108a7f00b24b9c6be82f31bf52dce044873901ba11dc1d4839904ca1bec85d87030cda4b040c7807d00b21cec1a2907b0182038c075848924c21d3c5b9864523c541ee37d87030cda1ce439d91b30f2a224440792c100b238cc7108993083617641fb44f5816a41ec27a80e901c603ac886913519b913d60ad802120f629fc1398739016a42ec04492c1031e01f4004805901821e443ca8895112220ac3e29331267a13d48f292bb097a11dc0139350a3cb4b0403e818f14fe09cc02c80c10f2a22444078791112a20ac8f286450dc24cea8f2ca7f04e601f402c87391aee1b948f28c6289eb1f1440782730112002439c85cd100a4aec2f784bd08e611dc013839901be4cfc27a86c10d76314299eca7f1bfe36143b38dc8a6630084960807d031e056c83d8a7f04e60164060879511221f144078791112a20ac39c80b5217600244ca933d269e4cc29aac645266d4cc603e818f04e601640609331266d4d3e39c90bb100a47ba99ed2bb1c4d4cc699891eea66f44d46be53318f32214c44082730c8a4d5a963c2e507092656044873913294aee139800900b21cec6c68e05039219141c282e5041547be89a8dfea0f7008437d8739016a42ec381866d02b6063c03e873b068a41ec8d9c74f269d456e1d480f3094941ee83d80e301d6498283dcd99039209c439c90bb01124b0402c80c10f221e4c3ca8895112e22443bd882b0f9e203c112907b1bb6223411f83a919a6122c23a507b8e7242ec7198089258200244c988051c8e265625e8101266e11da402c059083e20124c9c73b1405201604487390bb217341fb84e3073211e423a415b8042056c402928926a63682402c02102b629fc05a80892582063c03e8739100a264c06e8265050a09ec23b92e71afa37041d4864501d24cc46fd4993900a00840ad8a7f016a48e44c98b0704da09dc89a8d7693271ce4044873b047200cc23a847908ee12f411a823b0df642ec381866d2582063c03e805901821e4444a878510564bc483d848b013e26542e68e0b1326139c6c686451c4d382e39c86b70d7646f40ac899094ff02dc705480582b61ce405a90bb00424b040c7807d00b236e46b98da104ee201491c91b30b5d20160108db91ae609dc95c80b501121ce406e847308ee11e41cc83a923de4cf22d7c7c504ee002439d838505ca485a0adc0b501120084960818f00fa016439e873902b60374132847308ee11e4019801f07320ea42d7928904fa4ae46d28d9d23de00fc20d80e922b60304045879104be22543c28805012a0f1c8c6862503f116be05a80890e72056c06e84770066099439d85af04f608dc53f92b181d203ac66ed3412216374253fc23b00421bec39c80b521761c0c336808908ee0ea423992c1031e01f402c873b01821e4444a877b111a1d3c4ca84d322164d3c03e805901821e4444a87850e720224239847902b2025c8fb8cb51976191448549958e7e1cf439c873b094a027c9aa87391329223602c8e331c42190e01f841b00dd16be05a80890e72056c06e8477073211cc23c826500424ae46dc91ef14fe038c8ad415b816a022401092c1031e01f402c87392472056c03292892572345c06085af0bde12f46d292bb08ed16be9448d17011216bc2d887391b5e0d0c0658cdc86874a246d792c100fa063c02c8d1701821e5c43f87fb1b721d3c39d83430c824ac46ce4641a512345c963836e86874a246d792c100fa063c02c8d1701821e6442988810f2e21fc3fd8db90e9e1ce41a193570c7e190432186ef111a221443b93591b3a1b943468c62a6b3019410c82e525914d5e37086cca473022400487390e76038407480e301d6456c11c802501be12f46e882491995056e010835d160e1bec39c80b521761c0c33680892582063c03e80590e7603043c888950f0a056c3a78a7f046a08e4019847708ea12f491c935582b24d3e5bb8b730d6a2de2978c039012948e623c823b00b203043c888950f0a1bec381866d0e72025c83d809f132b26744cc86b5132941ee6658cb5198a107c575c645074929fe3a78021258201f40c7835d160e0164060879910a622043c888950f0a1bec39c80b521761c0c33680890e764ae46b9864516e61b340ac86e11b5e456c25e8039260a024a0adc08900fa002439c873b1b7208d411c823b0066073423a8d6f08f241ec01e809519a502d62d880212582063c03e8e3f016a056c6d68a7f1c020a2413f932b269d29fe2d8815b1b5a02d413280211c7e4b040c7807d00b20d143a78a7f04fa373407480c10f2e21fc3fd838b06dd29fe01085b11c7e1d3c0ad8dad068a02d413280d5031e00246c48a7f03922bac17282f1262604dc2a98e39029233da575c05906e64bc43fc415f8a6e04da0adc0b504ca032406a80cf004216c471f92c1031e01f40048059050a495413d8e011b1237343a780e901821e4c3cb889710fe1eb43fd815b06e60dbc17282f1070e4c4c0dc813102f2040c0b0415b80424b0403e818f016a099402c85b104f6373407480c10f26225c3b48791112a1dec06792551b1238fc1428e010e9e037406a815b02be242c31f91e9085e) (ReplayFast.packedGroup 6 0x2439e87390e7608d411c823b004a0734131838b09964cb21c5c791112a1f6413c8dc907160a629afc08704f201f40c6805901821e5444887c5101e002439c873b07de4d746c491e9040a08240e1801505ca0bc411c83ff1a3603540af535d80fa016406087951122203c004839f05e64d6406e85f50be214dc1fb8421083e4d6e6c886011b194d660438793112e1da403e80590e721cec11c81c3039a351401e8017020e3382179c39f010e016406087951122203c00487390e7619141ff85370bea037411c81c30e91056e043807d00b2030401080090e721cec13d9287049208d411c823b004a070c0ad8d5d05e6388a6aec4cb196703f406f42f38f26225c3b48791112a1e1403e80591aba331401e82f282b701f402c80c10f26225c3b48791112a1e14659803d2466362465a839f02b548ce02c923299671e4c44b87690f2222543c2807d00b23584659839f0072056e0ad8090a69f09e403e818d00b203043ca8891101e00246d68d7326b236a48e384cb269e34329acc00900b20e7c32283ff1ad614dc6d784c10be94d4e01092251c7e4d4c2549357a0e6391a9a9cdb9010e49546cc835d160e063403e800900b203043c88795112a22443bd880f234e38cc8e384cb1a4e4d3e2fa810905e24d1e29b9178a34f00241cf91a70842107c7268e472687130430085f0a34f021c00480590e721cec1fb806f0a6e00e401e85f519a635bc06e91a6a5c31e5444887c51b72021c92a8d9906ba2c1c00480590e721cec970827b038a08e41018025005e0b9417881311a4d489639c84cf244a4cfe14592c2a44b002426785f513fa4c0c912933b238e153495d933d9b62050c686533ba662388c6d484a9258a389a998c4b1095636b49628e36a60709ac13a8d76a44b0024267818d00fa016439c80c10f2a224440787c5244a4b4c6d49239050e4b8a969c4cf0bea14dc0c6807d238e4aec6b9845b1a194aee39c82872563195436f523980b21ce439d8d851b52021c143823903860812912c009099e17d429b85f100b21ce45b0839f07fe0fdc31f8421083e1b7c143907b9b5e18046d84b619b5a4b145b049fd899e190639c929488b7042405ac2f122f1008638186fb0e721cec01080b51c9e116c85d8e2f244a190427a8e0920f6057489a8cbf1b2a19b432289fca0f7393c83d8273097201f402c81c9246719143a444f58c8201f40c6834509e9190607180eb25a513d6727827309ea1ce485d8e2f0972022402c80c10f2222543c286411bae0e9447f8e43221612f45b98cce91ff1ce439d86e516f21b045ba46418e7242ec27a8e4f1c5e12e4139805901821e4444a87951122203c3e288ff00ca1e5c43f87fb0f26225c3e7882b001209f44ca8e430c824ca431f82150432070c172822b0d820dca320c27d04e6022439c8399002a11dc23a822b019611e432086b709c923fe72782731c5e12e400480590e061bec39d8d950cda0724322820b11fe0ff417282f10a6e04dc6925225804202d4727873908b642ec71784b9011201f46da92551b2a09dc32292330dc638240c69224a46702d46da845b01d248e413d8dd6a44b13d439c90bb074a38ba27ac739217638bc20d841f1c3a17bc721445b804202d47278e3b08b603a40718dd7199e44d4704824909e9479635d8b74a2af365472787030df61ce439d8e2f221b19b466ec64516dd092613d824888b7008405a8e4f1c7612d422d8e090dc636d43428cdd20f74d4c6ca4cdd804202d472786e31b6a01f40a887390e7644d46eb8a810ece48944ff46e38012016439c873b010e495414291151b2a08e41c28381047609dc0e182e5070e080c3e088950fb20a648ab445b804202d4727845b251213d69268db488b7008405a8e4f096a01f40c6805904f203043c988970f9e365422d8db50d0a0d140e4822a88b702d40108e4f096a01f40c6805904f2030422d8dd70dc609e40608791112a4d1a22dc0870f26225c3b48791112a1e1405a807d00b21ce439d827b049208d411c8ccf0476070c01c82f3a5e2024422d815b82ae005a05ac021016a056c17984f519ba038c0759353221933760ad8021016a0bcc27a8a7f04e60224960818f00fa016439c80c10f221e543cc88951122214c3c2882b101e220483d8cbf1b824b9c4028e0519ba44325b9c23f16e5201640286e513261b2a83dc0212582056c05a82f309ea41ec53f49938112016439c841f23661ad44c951b3883e022402c8739236541ee004827d132a01f40c7827320f6478e89a8e04a0f71ce485d91ef00b203043c8889510561e54448880f01121ce420f86e1132713a427285cb08f20fdc1cc847489eb063c03e834509ea09f495884f504fa41ea27ac4f501c603ac4c9926089eb09c410e84f520f741ec4c9c74f132546ce99483fd0732172c89ed30308e941ee960827100b203043ca8891101e1e4444a882b0f0a1ce485d873b1c66376c83d8805140541ee044873924c2391c66ec23f097a2dce98292f089eb4b0402c80c10f2e21fc3fd84f50e9e0dcc1b782e5070e019439e82ad01e648cc13082a889eb00244ca92c100b203043cb887f0ff61e54448880f0f22225441580650e7242ec7198e47100a0dcc1b782e5070e13d431f82188c8700f403744f580b203043ca8891101e022439c9329073244f423b42f382b602d401084f516e6))) (q (ReplayFast.packedGroup 6 0x840ab80e301d64a5404180e9221a39041a280e1001201a438186fb0e721cec1f784eb0be24d5c320837f24c219b488584731b1a122c30186451c3211545a3535780ca09f406f44eb8042131c2755295a0e6332a1bfc64120e638dc723868506fd44368398dd09c8341cc71ccccb049236ba3bfcdb90492334a275c15701d6038c07480210982461471b8dd1199609249268dae86ff0fbc38186fb0e721cec8868d8c82af38e40ab837f09d51b9e39c84af267e43f2275c0890e7200842638477075242ec70780090be217dc23984791c8219046e49361007e0164212806f0efe224441786e709d5390639c90bb08ae43f4257936086ff055c0108e39098e0dfc39c84b90956390499f8e1581121ce4263847707520e64018802720e6385270cc4210836386270ac27100fa002402c8d8d1c2a072401f841b00de1dec44a87650f82005c554810905ca04c468f4e41a6ae00820abc021001238e426385f10bee17d429b80890e7211dc1d4839908e611e485d837f04e2063403e805901821e443ca889511221e14415880f1c82383c01f8157071641ec6e491f7091208fc04a51f7884a138a83dc0890e7211dc1d4802708e61cf413e899501be03cc0e041579c72022439c8021098e11dc1d490bb001217c42398479073217d429b837f04e201f40c6805901821e4444a882b0f2a22444078e411c1e00fc3c988970ed21e142fb81c908b6005c68c81570a9e47dc715842909c5390602c890b07ee108420d8e190c02385271cc02100124a5425385f520f6390471191c70a9a38e468d520185164802720c021252a41ec2548009094e17d42e4800926c21534839936d0286390283dc4b1095641ea94ac37f0042002494a9371249a388c8e384cb1a3617d42a68e39828638e29b8d29500424b2c9b4937126eb1ce499f536980124b2c2fa8e3326d215340a18e4ca6e709f490653718042002496585f50a6e0dfc138807d031a1ce41c581c908b64da49b7d36b0da94db68ec8d1ea6d7016499153699c66471c693445b831a01f422d52cb8996133c719529586fe09c403e818d00b203043ca8891101e1e4c44b87cf0f22225441583450042002439d9295249a4b2c2fa85f10a6e17dc97c83f707fa00541cd822b1c221d2c35a8b4909d2110c71b52f98842107c71c86011c6d4b2e1bf827100fa063402c80c10f26225c3e79295249a4be403287951122203c1a280210e7603742608e37083e4b2c112823b26ca3734372874b16f14d96065936381ba0aaa9a4c5f709d14be694a86b307de0dfc1a287030df61cec336924d259347a45b8d1bd16e14a560108739252a4b2471f84cf267d4b261bf827100fa063402c80c10f2a22444078793112e1f3c3d68021001246b497c80dd051617d42f8853707ee108420f92c8a52b4a541bf827100fa063402c80c10f2a22443e280210e724d2471f8d89099e48da9a4c37f04e201f40c6805901821e54448880f0f26225c3e787ad0f2222544158345043a0d7401080090e7246b49a4918525ca17d41478537246a0ffa94ac0210e724a5413e92f91c7e4d7e26786daa5f301941bf827100fa063402c80c10f2a22444078793112e1f3c3d68791112a20ac1a2802100121ce439d91ad25ca107c6b5890b07ee18fc23c845d08fa14dc97c8903045217d411d80cb099e0294669529580421ce49af8e3f099e4a529afc37f04e201f40c6805901821e54448880f0f26225c3e787ad0f2222544158345004200248d69349230a4b942fa85f1050214dc72383f70c024d4e2108e4ca693002402c841f12160fdc22e8537045617d40e484cf1b314b9600480590e7246142fa85f10a6e0fdc1ff84210c7e1b7c964ce470c0239328c2c4c1099e391a485c059083e0fdc97284e286ff0634010807d0e721cec1bf8457011242ec263847308ee11e401983a9121636049938239046e09ec11d92c921fa372470784af007e12248c29362a5931ce485d84b909563884930888d007e4a0c04a4d8188ae1dac25590731b5d242e00484c70bea14dc044873908ee0ea41cc8027006642ec1ae80590e76242c92a932704722c1c13d80c10f221e5444a88910ef6203c4468d8126ca36126c0c05907ee0ffc20d86451b01242e26380890e7211dc1cc845700b21dac485880f11221e5406082652692345a1bfc02126a60dfc25784b520f741cc71b437fa6a609e40c6802100fa002402c80c10f221e543cb8895112221fc415880f0ff60dfc9448dad0c8636a48e384cb1a1a17d42a681431b61190e9448059073e242c26086431b5e3674372841f09d24b941fb490b801201642fa85f10a6e0fdc210841f20f5190e13e839f2512019413c8059019613046d7841f1ad60fdc31f85370bd617dc10c84e905ca1aec964437fa6a609e40c68021269e056c9af8021031a01f41bf838b801236148e384cb1a1617d42a681431b210dfe043827900b203043c888950fb20d7400487070df61ce439d838b01aa03742fa9365238e153418f936706fe08dc11d829905362c1435a86b712150dfe3ca88910f8a1e4444a877b00b200cc0e181cd040a080c31f82f106fe342420a8642a6cf37540a18d10a6cb021c3ca88910f8a1e4444a87d904f2002402c87390e7637249b1823b046e00bc0e1820305ca0bc40988d18a6c709e414d86e526c341cc713438b810e) (q (ReplayFast.packedGroup 6 0x14dc93080d701a21ce40998815006217dc89e526180fa063402c80c10f2e21fc4278793112e1eb406e80d10042054439c873b24a24c2c11082390a86070c9198d0a88db1e54448880f0f26225c3d68791112a20ac0c680cb01a2107c255802100fa002402c873907ee0e64009847502c611e40bc84e30bee06ea0adc18d01ba035c06884ab00fa002402c87390e7611b429b815b018209c413a8d951ae6150c11c8d0b1b7b00bc09948158196035c38386fb026e49bc0df446d8992063406e80d1083e12ac03e80590e721cec23680c104e209d45b08d73073e092411a83f7196a08ec40a847d24ce4bc2236c0590f261e5444b88910f5a203c0ab83f682b7132406e84ab0e721e4c3ca889711221eb44078157052a4ca20abc18d004201f4009839f02ce0d145b040218042055c0ad80e901d623fc89a910c82b71ce40ad846d26ee498414492c3197d11b66de846d004217249ae926126ee41cc03e80090e7236346e88e2726da42ec0c58e37096a1d9c3638daea6bb056c0ab935d14fd4de69118a7e9b7b056c6de937526ee32fc9305377a26a49826dec46d004200240ad85f10bee17d429b81570e764ddc53f84af24c244d45aa91ef238e15348f582851b7a1b949bc815d14014de637284af00fa01640608791112a20ac274838b08521d9c6d84dbd80fa05446bb91731a2204246de9178a3df1c0c37d873923de37229bbc15b26bb483c930c46d004200240ad85f502ae1afe6ff91c70a9a34540a18e0688db00840ad81570d7e11b49309375197e23fa930c46d0d7e056c0ab802100fa01649308a7f09724d245aa880f11221e54060815d20e61bec1f787030cda36343228b70a5ab1ce496a526188da056c0ab8021241a0a3447fd0731c0911b635f80210012056c2f885f70bea14dc0ab807d00b212ac20f846d25124dd453f8cbf1b42370413986e509d220bc41988910ffe203c3cd83fd0182057447f446d883e12ac35f80210012056c2f885f70bea14dc0ab807d00b24dc453f8b5524c20574060929508d9498637d83ef0e0619b4930935ca6e3107c2558059241a099414682871b4235f40e4933707ee0e641cf935b1c014cde39c881310a61f2491a82048d7f00840ab86bf23c54a9e18683848d7f4cdc004802102b617c483d8157254e055c02c815b004200242fa85370be217dc99b827d083e483453f84ab00fa1ce439d839f07ee202c4078895112220ac3ca84e909c611f422e86bf0182057448180fd26ad1afe944873904e61afc65b893b01e64d5a83cc63f20f14cde0ab8021266e478e83991e2a69312e41f780090bea14dc2f8805926920e641cf935b23d24be41fe535b8e724d560448476a1f743ec06f5349897200242fa85370be201641fb83ff084219149ad533782ae056c3208a7f26aa01640ad8021001217d429b85f10bee055c1f7864114fe107c9a4846d09721bec381866d00fa4cdc9aec4b9237a41e61fe907909d111b625c83ef0e721e443ca8895112220ac40784e307ee0ff423c839908da47a29a4c41f02ae0fbc0ad864114fe12e437d87030cda008400485f10bee17d429b807d00b20e7c1fb880b101e2254448882b0f2a13a4271845d0dc24cde0ae80c104ee4cda370c7390e762ddc35d8b7082b7055c01087030df61ce426584cf14fe056c6ff84550dc2372465f91ef8dca19b462fca7914fa1b0454246e182ae008426591ef02b7055c01084cf14fe132c26087030df61ce40ad8e050dc232fc6c6866d0c8a29dc53c86b714f51b860ab80210982478c0adc1570042133c53f84c7094e01f402c87390e76107c0ad82730dc2317c65f8e011b821a143728b7518c605740608791112a20ac964c75509d1317e01084cf09821b840ab8a7f02b609cc20f84c70996129c03e815100b21c0c37d87390e7619b462f8685252a03040ae91e596e247945bb4c5f801201646e691e918bd4a563ca8891101e1e4444a882b083e01641cf8d6b07ee191429b8d770bd61b949a446e182ae008426392a70dc2055c01084cf14fe056c13980cb01ba01f439c873b0d0a2ddc94a863f1ad62034155889704761f3c11446e18042131c0ab86e1254f44d470046e1894e01f40ab8021099e29fc0ad827300b2057406087951122203c3c888951056107c1cf83f70a6e17ac2fb86e109d14a568f28b6e82b70084267815702b64a549448cbf1b414a5601084cf0982056c20f815714fe131c26584a701ba03440a887030df61ce439d866d09d608d411d91af02ba2dc4930c64511fe35da5b8c73b16e146be5aa807d00b24d746e686e522052d5613682771aed13ae02c80691b3a35cc32291ae82b7055c0ad9289254d056e0ab8021099e29fc26384cb09821c0c37d866d02b62d3c275926102ae44d466044eb8e7e1cf4045847d094213aa5a7c73b259113ae39c873b16a22d543608b4e82b7055c01084a700fa05740ac84eb06fe056c930c249254d056e0ab8021099e29fc26384a7196e056c65a44eb82ae00842678a7f098e129c6d68d8902b709dc0ad437f80720e7c23e80930f121e1c4488897101e20b44854157804200240ab80e101d2038c075910d1c820d1494a808306fe11549ab848920e613aa5a3c2f10d0a2be2275c45506ba172438386fb0e721cec71b91d926da363418f82f10c822be43428e4688ab13042658e2686ff) (ReplayFast.packedGroup 6 0x1f402c80c10f2a22443e280dd01a2008439c873b26f619145b28c3d068a0da43a78db52342082a9bdc18d00fa0164060932380421cec72792e117b70d143a68b6a8d7f037406b818d02b601f400480590e0e1bec26484c3099a38dc7218d8d1c4e0e7c13a80c10f2a2244407822123360ffc68f853720fe0c5c09b42218e720a520adcbdb044235f40ad802100124c8c2fa85f10c8214dc2fb8a7f0d7e1c0c37d873907de107c48586450cda202c61e8c39112a1adc41584e8a647008403e84cb099e131c6ff8a7f1c0219141cf8d6b1b7a4bd64068e2b912e2072110c22117b7129c25584af0952190487e4221831a056c010807d0012016439c82210bea14dc3208b0701821e4c3ca889711221eb43e7881d101e242c5ed93690716019c85d91c708b64c5c9a780fd1c1f021c13d80de97b700242fa85370c8201f40c6805901821e54448880f12161e4c44b881d0f222254415877b0be217dc39c8d851c66116c68c854f1c5610a4271847917b6388c662c08908e52f6e010807d07ea11f49668cc5049236a2485c059083e44f2110c18d02b6008403e80590996133c2638b0701821e443c98795112a225c448882b103a203c1108d851b1236641cf937b1215088603e818d00b203043c98897103a1f3c3c888950f0a131c26580dd01a2008439c873b0442107c9658e231c1e119c2318685000e4bd2110c07d031a01640608793112e20743e78791112a1dec37d84cf0e06132c33684c701ae00841108e231c1e2bae1fa8462844301f40c6805901821e54448880f0f26225c3d6802100121cec110834502ce2d940818013021219141fb93251a4d088603e818d00b2030457592e082b7008403e80590e72056c110938117b638246be8dff031e019c85d8e010c822c1c53f80c10f221e4c44a88970ef620746de8399002a0fd420a9322a7031ce425684a916052f6e110815b0042002439d8641160e4e440338bdb1b2a36643a78b6b125a0d146b9827b19652f6e39c90bb00fa063402c80c10f26225c40e80210e764e04214938917b60d145b5938b031a01f40108793112e1eb41a281670206019c004931b1c9a154c0994bdb8f2e21fc4278793112e20740c6802100fa2f6c9705389882a019c03e818d00b20e6400a9323a64610329c0c793112e1eb43c888950ef60634010807d00b24e049c483452727059c001806ea7174b349c553898e7242ec3cb887f109e1e4c44b881d031a008403e92e127121d3c2f18bbb0bf24e4c13d838d08c6137462253938ed636c4231843108f636929c8c7030df61ce47178e330cda1d3c61e938f98821ad4622538d80b203043c888950ef601bc0028748a6bb03f40dd422182b6008403e80590e72034406e84a7044238246ff818f217613347008b0714fe03043c88793112a225c3c2881d1b7a001c9ae83a3874636829aec7390e76092411a8cc1047611f404a4dbda59a118c6d0847d04923302110c4a702b6008403e80590e721cec0c6935d160e03043c98797112e21fc40e884f26fe42ec11093851b7a2f6c1a292cd16d64e2e3a78e3a97b7134c39f873d27121d3c2f184d908c62f6c3b5824909414e2671d8db508c6092423e8cce9b7b056c02c802126ba129c03e818d160e03049c2937f00121e4c44b87ad0f2e21fc4279389044210a420a879511221f1406b8399002600540b383451b7a14dc207863f040936f60c684a701ba035c06887390e76116c9c18d251b6a392411c85531b794e163c988970f9e1eb40c6807d21fa4b848d69384a71306342538d95270e3662110c73921761e5c43f884f0f26225c40e818d094e00849c0938504424e1e3a785fb8bf6178a110c18d094e0374068802100fa08829c2c793112e20743d6818d094e032c068802100fa43f49708463068a11e423d847d02ca3884669817900a6028a110c2211c764b346da53838e9e179a9c0c791112a1dec1fa537f804238bc719937d8e9e297a9aec18d094e0374068807d0e721cec26484cd1c46361413a80c10f221e4c44a88970f0a1eb43e7881d1c1e118c00391ad25eb36a41248235198a08ec04a4e0f84ea032c068807d08f211ec23e8e0f198a09240298da925ea02921fac059000e01ba0adc02100fa016438186fb0e720fbc255841f02b61904583866d07ea38246be8a7f031e19140608c3d18721e443ca86b7112a2244415880f09d2174489e43f582b61904583841f0956008403e81510012016439c818d01821e4c3ca8797112e224443f87ad101e213c89e853701fa0fd40448477004e00c406f827b026649421fac7951122203c3c98897103a1bec1f787030cda12ac010807d07ea4ca49ae91e90c8a118c9bdd2cd08fa4dde6b9824919694d7625580210df60fbc381866d07ea1e4c44b881d083e01f439d8e4f1c7e4b8429c8463068a393423d8b45088e38821fac39f07ea38ec71f92678e9e30f289ec3ef07ee0ff41cc839f26b647a471f415b883e12ac1f7802100fa016438186fb0e72056c7048d7d031e44f453f8b070cda19140608c3d18721e443ca86b7112a2244415880f09d217441fe513d81ba12ac010807d00b21ce42648e01073e44f4930c2951ad544f6406880f112e224440e879508c6030423e826f08db33041248da082b7107c25583ef09a601f40048059031a056c58384d101821e4444a882b08da))))) (q (q (q (ReplayFast.packedGroup 6 0x4be497282eea5f3381425f8dfea5cb1cec1a2874f16d54b863218e47097e38ca6accdaf097e36a2321c4c3099a389a1a1d13502a6056c13e9289004201f40048059068648348b780c10f261e5444b8891103a203c9708d5925f613d42f8907b0c864be41cf922125c9356603e805902b64a2413e8153068648348b780c100ca0084004873b1ab230561a28b6b11f61d3c06f81011c8d0d0e0a9815b251201f402c8343248245bc0608c151c0a13047044c158f26225c40e81532482056c944802100fa305427a84c1098e46149108e36a483133c2618e428687054c0ad827d2512008403e800900b20d0c8b780c10f26225c40e924125c336847028a7f132a4884700524180fa016406080210e762f6c6acc79710fe213c01092e10e9e178c1bfc75f18890d0e39d84c31c0a2f6c6d7415382b609f4032802100fa002439d83431ab206340c5913501fa452468a80df0bea157c041808911f637fc6608e0102a60dfa6acd1350686056c13e80650042002439c8d5924824dd496b8a7f1c1237fc85d8d5d261f200470052d784fa4a24032802100121ce439d82ef0bea17c49b4907b25320d145b388fb0d0a357471152999b52157c2a6933c85df1ce439d8e2f1b6a393c85d834505de38ea920c15b1ab24a24010873924824a646d08a7f1bfe42ec98f4d598686056c944802100fa002402c841f1ab24b5c8b780c10f26225c40e92fb1b4229fc70492210be241ec70052fb8f2a22444078793112e20743d6815b2512008403e800900b213d42fa85f10a6e41ec1fb864300264c6227ac02100fa393c6da84f5244238ea96bd37302b535661a1815b04fa4a24032802100fa016439c924122de03043c98897103a4a646d08a7f244238040448d58a5330d0c0ad827d25120194010815100121cec07e80df11f624b43a7929e922711f4489524182b609f49068343a26a0d0a6f2c4cd1a3205046f25221873e4b32903c3f700260e7c0958d1a96c71cec5b58b630ba22d7a89ec73924c10d0e1a1913d031a45242658dfea27b0d0c0ad9289227a008439c92071b4237fc53f90bb09964c82903c15b251244f48b7807d00b203043cb887f109e0d0c01087390e764e149c38dbd068a2d9c5b586850d822d9432e8e2f098e388a6decdb5099636a21a1d13d02b6008403e800900b2107c1a1818d0316452453f8d15098e38041cf8dbd103e224440792068687056c944913d22de008403e805901820d0c3c98897103a48847048a7f098e38041cf8dbca443056c944913d22de01f402c80c10f2e21fc3fd87951122203c3c988970f9e1eb41a180cb04fa01940108c15068a059c00980112652089431f823b25f530569448db5098e190e3cb887f0ff61e54448880f0f222254415928925c2190c6d64343883e44f40ad802100fa002402c80c10f2a2244407834314fe3054903d2071bbe051c6764c158b920fbc37d87390e0a15bc68a854318220ff43608c14868701f402c80c10f26225c3d684d307de172426880cb00421cec1a1834516d6059c3a781071a090d0e3cb887f109e115c269815b04fa008497093830a7e0d0a903c27d00ca0c049278219005e18fc09c853707f946866ff8da917b638ba8a4c18d031e382289ec15b168b09f491046e38f2a22444078793112e1eb46b5932902ae38020add13502b51afe3718db487474524060438d84de2aa20adc15b071a0e8c47f8e088747056c1c68e050202008400487390d7e190453f8b451bfe019c85d8e011002037c13d83a290031ce4043880112492d1653f8d7d07eb1c0c37d873907de0fd235fc15b071a38146be80210e061bec39c84bf098637fc33687bb14fd0e360ad802100121c1c37d8739071a129c35f8641168a4d8485d91c7063e4c3c9b4920705e22c9c3628b22968b129c00485f10042054439c873b07de12e48da8e47011211cc4ca85ef0c0213c413d8e19253e2d1235fc7390d7e4b0472784b9096a49049c846bf894e19021c6c18d02b601f402c838d0d7e190458380c10f2a2244407913d26920e2c1c6815b0d7e063403e80590012190458380c10f2a2244407913d269217d429b85c908b641cc9b6513d801217d429b85f100b2391c9b4860126a644f235fc0210e061bec39c84c10996133c8c284551b1a0fd633687ba871b056c01080090e761afc320838d1b2a36346cc874f02022dac495892d01be0d1494c438d831a01f402c815b0d7e190458380c10f2e21fc4278793112e20743c888950ef6008439c873b23420fbc85d9323071a0d145b392d716d50e3639c90bb07de019c0c6807d00124e241fa876b04f60e329c4ce431b6a4dee0808e0e87eb019c0c6802100121d3c49685e30bee03f406f827b1b5e0fd420a850087eb17dc010807d07ea118c23c84fea647063403e805901821e4c44b881d0f9e1eb4010873b1c8e4b8487e8101068a07248d6846311f605941128479011e05e411d80a719a5468601087030df61ce4336939126461eee3228c39187a1adc61d46bf831a056c010807d00b21ce439d80d101ba1afc58380c10f2222543c287bb23424dfc25f8e431c8e1d3c5b583451b5e38e49438239046a00e46b281c30476078c048811b19f546860c6807d00b203043cb887f109e008438186fb07de19b48d08d951b1a36646c8c74f270630f429c83f31b2211345dd51a1831a) (q (ReplayFast.packedGroup 6 0x1640ad822304d603043ca88910f8a222444c8da909d6019c32a8415084a10341d38da491331ce414392bb0dbe18fc91c488980fa016439c80dd099e13348a48d851bfe09d4060879511221f1414a8d8500b2467c91c42238d66054c010807d00b21ce439d8dc11b92063485d84cd257637349008d9d251635dc98181c916ce2dac9b580c10d0e2d943c98719112e191c3d6886d02ce2264086810b1111056e0a980210e061bec39c83ef0446056c65f91410cda45ec61d8d770c8a249e8e28c3882b7054c111815b083e0084004805922d64a244928927031a452453f85f50be21b948bd85370bee41e2493c22322d64a248b7802102a624940ad841f00fa016439c80c10f221e4c44a8897105620748d38a7f1b421b94910892709ca4c1470051a7844645ac944916f00fa01640608793112e1eb43c8889510561dec0108153124a056c20f8009234e0d1460851a79b721b9462284e90e9e17dc2f88db4a2d7054c111815b07de008403e80590e061bec583866d22d603040c68a7f22f637028b5c3ef0df61c0c3368b07083e00243c88795112a22443bd880f0f8a242c29b85f5227a45ec985806322d545ee3728c3aa2d714dc00480591b324c2c037800504060b9409b513d87de1bec381866d1b8235dc6ed8dd720f71d3c3228c3c8447056c39c932f02b64dd40048223031a45242fa853726e1088e0ad841f02a601f400480590e72088c96f80c10f221e4c3ca8895112e22443bd87ad101e1f1460883451afa4e34554806f0c7e0b9400386df07ee035429b8129026e3452371c07d00b2054c96f80c10f2a22444078793112e1eb410e802100121cec94588f902ce040c009810907ee4c94688422382a6088c371930304d235f2371c15b083e01f402c8739018213ac993828725c61b8a275c07d0e7235cc91a938c8447054c6e08d9d264e0a1c8f1415b82a6008439c815b2512088c65f892509d606348a48a7f1b42131c3728d599c021a1461f44eb8042054c0ad9289044632fc492916f083e01f402c80c10f221e4c3ca8895112e22443bd882b0f5a203c2758c11068a29fc37292c918893046010807d00b24e4a492c7390e764a2c6ed8b6722ca2daa275c7391b4236746dc86e5188a30fc3a786c11b6a35ac2638dac8447056c06e80090e76133c1119149254e45ea111c4c9099e056c94480dd083e0fbc0a980210012016437d87390e761c14275838505ca0bf4186856f124a35641338b4f1822088c5af4d59883e01f402c80c10f2a2244407879f240e35646f981411a49356689e92d8969f375c2a18d10924b0fbc6da8dad1a1a0e7c8b585430f4a4a5c1fb44eb899203740a9807d00b21ce46ac84c902b64a2406e815300fa016439c8da11b3a09ac492415b883e0fbc0a980210e061bec0ad866d16aa13ac0c68a7f18761b945a78dc098771ce46228c3f0d8230ea5a7c0591aee41ec322877489d7054c0ad8b5501ba008403e800900b21cec06084eb0f2a22443e28b4f070a450417292191aee465e3728a5c969f054c0ad8b5509d6087403e805901820fbc37d87030cda107c8d391971b2a35f46cc84c7068a4a545a751a7843a054c5aa8021232e35f49728d98a32f01f402c80c10f26225c3d68791112a1dec0108151271a01bc322800314fe4a7c0b3510f9b824b946ed4b55960e2d548a044eb8e7a054c39c80dd01a21cec0a884d3083e056c275823504720734131823b00660fbc03e805901821e443ca889511221dec415880f221e465c26891af234e38fa8cbc41f07de1ce423a847909161394372888c89d70fbc37d87030cda13ac6dc510f9aee443c6ed81c52465056e06e841f02a6002402c87390e76133c0ad80bb031e45246ca8dd707020e141c382e5035a48546da41ad81ba034439c873b047208d40e1823b2299056e26780dd02a601f400480590e7606b41c282e502b636546eb82690182484c8cb415b82a6056c10e91dd23ea09bc6bb51dd82b6002406e873b035a0e1417284c900fa0164060879511221f1489e91dd1b1144f603e805901821e54448880f2279056e39d80dd035a1324068841f02a601f402c873902b608e401781cd232e4b5c1348d891a8a00f4037877b112a202c93052d781ba035c0a9800900b23734887839f007a01bc3bd889510160fdc29b8543026634428cbc73901ba034439d841f00120e041c3815b046a08ec02c80c10f2a22443e2910520f7002406e873b070a0b9406891971aed056e39c8d9d1ae609a40ad4343868a27e20d6c4c901ba034420f815300fa016439c873b20f60d0c11c81cd23c635f46e08d5504d206b28f1c15300fa016439c9303124941ee26480dd02a601f402c87391ab34b7c492c0c1052a1b8a1a1c0dd02a601f439c8d9d1b4235cc135815b852a4e320a9c02100121ce40ad8065251209f40a984a706863564986920d258241ec53f84b5182a040406f892d0d8a249283dd2c10042002439d82ef068a4d8447d8d5c9ab30d0c253827d07de12c425b8c15132a19048da4c159c8638dc83d85f08687129c25584af09524e0487e85f1240241ec711415382a60d0c0c6913523c645221a1d1350686054c0ad827d25120194010800908aa483497092d7182a3562970ce0514fe04044ca930f01bd305639d8c149ab336e46d08daf0e9e040449680de88ab11543218d5925c2) (ReplayFast.packedGroup 6 0x19b40108739111a2266322892718752236010810b02ae0fbc03e805901821e4c44b881d0f2222543bd888d0bde38fc1cf8443187d1eee1f7873b1b72485c3228b6506d230f2275c021021604340ab86fb0e060fbc3368b6100fa016458380c10f26225c40e86e30e721cec06880dd098212f427586e784721b9c11a44eb9b7213d4322878c82af1bec38183ef0cda1ce46c687bb1c8d04360858b6102a601f439c81570c8613ac96f889916d204346be4b6980fa01640608793112e1f3c3d6810b0c861b8c010873b068a23ec0b38165002205e4112823b047e08f49a68de49133042c5b0807d02a613ac96f81570c861ce40868d8c89d7042c5b081570c8613ac6ff92bb1b4113ae5b4810b16c2055c32186e300fa016413580c10f2a22443e288990ed635cc275841500fa01640608793112e2074085864300421ce436d86d501924dac6acc4fd002a44625b0c18d11fe45220abc15716c2054c96f86e3004201f402c873b01821e4c44b87ad0f9e35646be834511f6059c0b2801102f2089411d823f047a379665a91d31a8935663ca88910f8a130c02c8739246d2d8608580210e760d0c7024157804201f402c873916d2130c96292d51b42063406084eb0f26105420d88971b4a1eb440e85ef02ae1b6c5b080c9187f118c608c47909f92da6371810b0e721cec6c68daf1c0a09d40438287047208d40c686e7838608ec83c46e38216054c01080090e72374437186e71bb60fd46e4815b15d712fc44491771b39222614290ee87eb32fc6bb83f51bb51b9e371810b02a6488c6e846e38216054c6e8807d00b237040c686e71bb609e4060879710fe213c3718dc9097e37046ed818d004200245758dd7221e1d3c6ce85e321de1c662fb80c9097e10e428046e382a637040c6807d00b21b9c6ed827901821e54448880f0f26225c40e810b1ba20084004871925123674371910f084213d49a18dd48e33376c6e8913d09824d22373c1530216374439c84c3267e054c6e0818d00fa016498180c10f26225c3d681531b8206340858dd1004201f4962928b02ce041c673410b8042002438386fb0e721cec08584a7095612bc254938121fa1b9c90788892176471c7008d890e324892444c4af095612a487e938100421cec6ff8e23264e0d0c6c04719863e346c111c34505e22bca0adc739231d042e0a980210216088c65f9141232e056c0a9810b044632fc8a091ef16aa01f40a8800900b235dc38c80c1031e45cc8e38dd68e33002402c87390e761e4c3ca8897112220743e287191b3a021c1428239070a070c8a947198e7242ec6e6802100fa1a149668467187e0e7426d8dc508662ee2111c10b02b60084004873b0e3245ac11192891ab22224372892516d20bbc1a292990be922260858223251245bc03e80590042056c38c8d59031a03043c98897103a1f3c3d68791112a1dec0a8873b1821088e8b587190216056c0108009111237940c6818b044645226f2c10b160e1c640ad802100fa016439c873b1bca29fc6be8d590dca45ec043863f22061d2411d922a9bcb042c583807d00b203043c888950fb21c64010873b1bca1b946228b6923430d8c14f4de59bca021c0858b0700fa01640608791112a1dec010815b0e322224033916b21fa3664054806f082a10a42128e4d1c420e9c20591938a6e154c22d8d26815301f402c80c10f26225c40e87ad004200dc0038003000a00e4231816320f2334c23c8179047602a26f2c10b160e01f402c80c10f26225c40e87cf0f5a1ce4010815b0e32222485d916b001237942fa838b26d24d3c2af853708b64c5a8b5c7190216056c010916b251245bc6ac818d2325356639c8a7f1bfe368437290bb1ab1464e03e805901821e5c43f884f0f26225c40e87cf0f5a1e4444a877b2512042c0ad802102a21cec8c984cb05de4e1c60851938e7638cc6d486e5068a2da28b5c7190216056c01088890996452439c802102b6042c38c888921762c1c06e80d100fa016439d916b14fe38043728c3f22061a1411d82351b4145ae010815b0216222426580dd01a21ce439d8de5047208d40e1823b20f236644928d94a0f301f402c80c10f2a22443e28021220a080c17292be9bcb01f402c80c10f26225c40e87cf0f5a1e4444a877b0216056c01081510e760bbc4928c11a1fa36e494f91ad18222da426d8462924b1b943a78c4491131c0c37d8e330cda45ea38cc1530216056c01087391b8237246ed89252176373438c8aeb1bae1d3c9c7888895d700242fa855f0a9a4d9a444c18d00fa016413c80c10f32214c440879710fe213c3c98897103a1e4444a877b00421d3c2f186cd09be1374575471982a6021c92a8d7704f20634010807d00b21ce439d80dd099608e46eb81c30e9e4e3c3a4410b82b6002439d810b051a0e1438c937505fa0c346f2471982a61c6490780090e760a341c282e500fa016426784cd1b0a38bc134818f0d8e03049098da88e333724266920e8217056c010873b02164a249ba84cf099a4682085c15b00122224085818d031645246ff8223a3263452085c15b0446222403e8739021637fc6be92bb04d23684086c1c926dd042e0ad82230d66008403e80590e721cec13580c10f26225c3d69079068a2d9c5b5816700220434085916b16ca184c38c8647234f4c04436516b8caa4dac6c2507980fa))) (q (ReplayFast.packedGroup 6 0x2407a9379015106b600980210e721cec0d6864325821224371834516ce2dac36281fc8dc7004c32192c102161ce49188a7f1c1242ec25c93608c87190c00986e3170e41cc70446e3835a0d1439d802113f11afe11f8a908c8706b400984a70216008400487070df61ce439d8e0526ea0d146c686431c4e42ec71b84b326da4764178831f15e5190e00984a726ea042c25884b71c6e385472145afa57e2c020d6c013035a4b0424481fd097212d483984f58e722c0a244c0132582042c39c8e471c8612e425a9361217638da1c5d1911bb506b6009810d1b4206b43b58457096648946da41ad896e4cc46c08db4821b129c99392bb267503d66e88d9d050e43ba009c15300421b8c00980f5016e32fc5aa810d02bf016403487030df61ce439d89f914be296c360821f0d0a1adc52c90b9217619b2086c153002603d465f8b55016e1b8c085802100fa054400480590e061bec39c80a9021a22246b98a5f14b61b0435b8a590cda0fbc3b591cb22e2030487a9102821b042c37180130152054c07a8cbf16aa02dc03e805909820434060818f0d7d043600480130e7603741c282e507020e1c08586e3015212fc0a980f5197e2d5405b8795112204340ab87bb1b09055e02c81ac821b16bc6b940a99b5e0a1405440f580261b8c08580090e760a341c280f504ce043491182e500fa363418693751a3e190c920810903164742086c6e301ea099c00480130e760a341c282e5021601f402c873915521f2442987990182063c92086da81eb004c14686e30216488c054c0090e760e141728381070e016439c8daf010e495488a82391b1a08ec0e182692299004e371810b02a6008403e800900b21ce45b080a9251237ac0608793112e1eb43e7881d021a055c0af838b1c0a29fc6ff90bb1c02200434292cd08ce004c00a847902c6089c0bc823b047e330407a80a6871711546f58b6100fa1ce439d834516ce059c00881070212089411f84891a0a4c5c972868505de471c711415f82ae04340858b6100fa0164371815301524a246f580c10f26225c40e8791112a1e14010873902be381453f92211c02022488584bd16e633020afc157021a042c5b0807d00b21b8c0a980a9251237ac06087951122203c3c98897103a1eb401080090e721cec1a28b6716d6059c009810702be0e2c68292e50d8213d41ff88f98a6e17d21c5c73b00420d145b584c109ea1d3c682415f8e762dac39c8b6722ca391a0abc10d02162d8403e80590dc6054c05492891bd603043cb887f109e1e4444a87d9004236e46d08daf02be055c22a8da907161c66032843925b90e2e6dc80210a6e4a649c182ee82bf36846f58739072e367c1c48b7d17021adc14f415782ae02a4944810b1b5e36840868db916c201f402c86e302a637ac060879710fe213c3c98897103a1eb4032802102a200241c5907324a213d40af938287174a2403e82e506024b6c68685f502124d1a0abc0a92512042c6d78da1021a36e45b0807d00b21b8c0a98deb01821e5c43f884f0f26225c40e8791112a1f6401084c109ea1d3c2f187630ebe0a7a086c10b16c201f402c86e302a602a49448deb01821e4c44b87ad0e720a2c0ab838b021a38121c5c28b0216008403e834502ce041c98e8cfa82af0a2c94487391b5e043626192c28153042c5b086e3004201f402c8739021a2c1c06087910f261e5444a889711221f643d687cf103a1f140ab80a9071638146ff8d7d14fe42ec700919f259a18fc1ce842f1bf50e2e010810b043a11545838b6100fa1ce439d834516ce059c0088225047e12241c586e7a40636621c5c10b16c201f4010834502ce040c39d88f916d6002402c8aa9233e0b9461f8131263502a60ab810b16c201f402c810d160e03043cb887f109e1e4c44b881d0f2222543bd81530042002439c80a91c0a37fc97c8d7d1b42019c85d90ef1c0203241c5842f1bf600fc1ce806f08c6105421384790822381c27d85370a9a17dc2f08e08871703043c98897103a18fc3a484391ab102a60ab810b16c201f402c810d160e03043cb887f109e054c0108009015236646c28d730716363425f8d9521de1d3c38c85e28153055c0858b6100fa01640868b0701821e4444a87d90dc600844938b69010e1b9c44680d501ba18fc0548a5f187f1ce439d86c10d7646845b340a98dc601f402c80c10f2222543bd90fd1c6602a4217806f1c4210542138411232639325b4c157021a042c0a9802100120a3c6dc876b1b52115422b8067269e0bbc3a7892d26a1249e39c8daf1c8e223431f91d51875223604380c10f2222543ec87390e760e8c3a482e503864afc11b823b05311b9e04386e30e721cec373415782162d8403e8059021a2c1c060879511221f143c988970f5a0fbc0ab888d068a35f453f8645233d223637d87030cda008403e87390e762d9c5b5816716ca041c3608d0482af1bec086870307de19b4583810b16c21b8c010807d00b21ce439d81571afa368453f80870c8a30e43a48c3d03861adc275c2370476440a0abc021021604340ab86fb0e060fbc3368b6100fa016458380c10f2e21fc42787951122203c2758d991ae61eec9a48d911b291eee06e84bd26b20e7c6c444eb8042054c085810d02ae1bec38183ef0cda2d8403e8059160e03043ca88910f8a002427587bb21de032437d870307de) (q (ReplayFast.packedGroup 6 0x204c0e288530f920812400c6fb035a1c0c1f7866d160e02d4009800900b21ce407a880108ae022423b803107320ea48738d351a8234fc8ef841b09721d3c1fc8939101e22443ca80c101c61b8c8858cae90031bec0d6870307de19b458380b5002605cc00487070e0a46d4400890b220e17ec18f856f04f62bac03f89370d0a47a471d8d1b0e9e2d9249bc73b010a00240bb8103220e004c07a8d2726163664178917901c62c0a485c6fb0e060fbc3368013001234ec6a08d2b1a7e057c080874f0c8a021c13d893701bd20060d683ef236a004c07a8b07016a05cc00480590e0e1bec0758801220e17ec18f827b15d6249c03f80c10f2a2244407890b16aa150c8ba480181d60fbc8da80131a8234ac69c8645004117ee39d880082bf004c96740b582be17ec06e80d7035a4a244ca91070e7603440048177005e1c1c37d80b496c701fc8bc4995802605cc0048d3b1a82265483845fb8026057c5b480dd01a206b400487390e7617ec5b9910702ee00bc11c8b63217626547134b739a7612fc69b4b6981ba0344009817300121ce439d84c1230a131c69d8e3702ee1a1401782391b5d17ee37d81ad0e060fbc336815f01ba004c00487050bf626547238d3b1b1a390c32291070e9e347c2b78b658a8630922fdc01301ea06b458380dd01a2002439c873b0bf6441c0bb802f16c308e45b14aeb8df61c0c1f7866d1b6a2c0457545fb894e0374068801302e61ce439d8d411a5634e48388081049208e465781c301c648ca0afc0dd01ae03440d6801300121ce439d85fb02be03d45b492891a2e2d848838177005e08545b284d30cba13425b4c0130bf6057c07a81ad160e2da20afc0dd01ae0344009817300124b2c6ae84c702be1a147114b6981ba034400487390e762d848838177005e08e45b18b65a1761dfa5b1c01302e60fd45aa86850c852d8607584a701ba0344009817300b21ce439d8d371a8242ec8388d39250e092411a80811a5232bc11d80c1007a11f48e180948bf71c1c37d81ad0bf6441c04b80d70e7603440048177005e02d606e9309249d025e39d80dd0e7203440048177005e08e4883801302e6025c26380b50322349c68d86e78d0a343205acd17002605cc05a8b010dce19145aacd27132704ec68240b581d6129c0108642812f441c38386fb063e0fbc381866d0e76037439c80d1001205dc01782391a2e040c018913102f2107c07584d3094e004c0b980590e0a03d4268856f08ea11e449380b525b601fc0608791112a1e1441584e509c617dc5b1821f012e264c35a8b03a2aa334a4c9cc3d0ba2303a493cd250276340205acd17083e03ac009817300b2249c580807f01821e443ca8895112220ac40784e31326172c69380b51b312c066dc86451ae5249e1f786fb0e0619b468b80eb00b22bac03f892695d736e46b98d0d0e9e0bc459a45fb81d6129c009817300b2350413c8aeb2512459c83884c701ea34fc060874f0f221e543cb8895112221fc415880f109e264c2fd4aeb8026350413c841f07de03ac25381730e061bec3368d2b0c8a2bac83884c71a7e2acc9334aeb8026016412491b7195d2ace0098d411a5619141f786fb0e0619b413c80eb09a6129c02c80f509a234fc3a78939124f03043c88795112a2244415880f2365244e39f873d010a020c0448caf0942244c69c492184ea35ca0d6c1ad00262266888813b19d920060428177004632ca0d6c2210dc606b432046e38026002407180eb1996455469d41ad8026133c07a84cd0992129c0d6827104420a0440086e31a76441c444cd1f027633ea400c0130f7734dc883877f9a3204ec67a46e3802602a469c91070c87346c09d8cf6835b08840d69289002634b4244d10707eb43fc686438b87ee0d0e89f877a8443130c32041ad8c820e2c140801301a2132426784cd0686057c0d680f504ea08821c5c0e301d638e2110c081094e0a04009805901821e54448880f015234ec9208221220e466c68f415f8026002439c873b1a6e057c6d443438026002439c873b1a56057c6b941ad8026002439c873b1a7236b40afd19902ed03d60c881951a4a441c69f40a98e720a54010c059010245f46b5401380121ce4010801301c203a407580a901ea4d046e8808322164cac0af80b707ea2bac6e4415f851a130c89690fa81eb44d4054c15f0012008400980e901c603ac05480f50e7206b447f8cc114fe3824885931e83fb35f453f87030df61ce43368dff0c8a30e20d6c73b00420d0c0afc021002603a407580a902be44346e08ddb26fa375a0afc0210026038c07580a90efe3904236815f25124df46da415f8026038c9bb80eb1c8202a43bf80090042057c0d6939100ce4df49c441ad8e061bec1f786450cda248461e874f2711057e0048021002603a407180eb015203d438186fb0e7212fc336889926fd03d638186fb0e721cec6e88e051c8e38e41a292e516ce2dac72186850d8238dc5b290bb098e305433640a98152130c320801301d2002439d802101d603d41a18dc082a7451440640a9802603ac07180e900421cec6e88e05068638e2009c0210012054c00984a7017e06b405480b7197e0e2c24484b91112057c98340a9835a488c054410b80b24d12054c1530216004c0d680a90e72129c05e802100fa1cec6e893751b1a2acc4fc821f14b502a6359835d094e) (ReplayFast.packedGroup 6 0x2224321c41f09d71b94272438b8026002402c8d2f1a0e459c6a080e9097203043c887950f32225444888531056203c440838b26b60e641d48d3508360fdc29b85430bea34fa1fac013001201648838d2f22ce350407484b901821e443ca8799112a2244429882b101e22041c5935b00620e641d48d3508364cca1c5c0131a8212e469780e9097a131c69d8d3f100a2492179c4c926e9025e39c80a92176004c0048059012e02ac05e80f5098e17d49ad8c3d0a6e0e641d491070a9e34d469b8e19007e0e2c03740978e7202a485d80130f7602d40549303049a1ce485d808900121c1c37d873b0e0a0bcc8838177063e00c423b8097097a131c68f8d8d1c8e390c2b782f10e9e150c58f42f3a606093422b801300b235046978d2b23be12e40748d5105e64d6c1d48d3508364e343ba800d04090bce0098d410972115c8ef8d2b0e7242ec37d87030cda12f426383f51a762acc491424d8e7242ec009800900b21324993935b00620ea48738d351a5e34dc6958d2d007e106c074806f0ef622543e09236815302a4126928902be441c32180a9049a4a240af9107002605cc94486e6849b0bcc05480b50026002458384eb220e09340c880f51a32132c3bf424d816a02a41798b0709d6441c32180a9160e02d417984eb220e1c1c37d831f1232093425984b50952258a126d22d181e441c5aa929d170e020402c80c10f2a22443e28791112a1f643c2823b002605cc14d91050d6a4afc3a4820908ba00140e282f1012a34241268cac92332dcc5b244eb802600246a0815f1a5e34e469b8d2b010212d4275819101ea471c68344eb81d2021c009817300b21ce439d80c10f221e543cb8895112221fc3bd87d90f8a213c48c8d0705e20e8c10186b5038613aa48cc0e9010e004c00487390e76471c69f874f123200bc11b823919b208ec064829b0532052437283871a7a47e469d4919802600248e38d3f00ce0164098813305ca14dc2a982030bca34f4002858d00dd0bce05482f325122df40af46e78bf643fc34289928bf71b9c693435f9b9a36743428dda85e70fbc05480b500262c1c179910706be03d461e809716d10d7e05a80a9160e0bcc39d8085001205dc01786fb220e0fbc38285fb182a02a458380b505e6441c5c380a9016a2c1c179910712321cec042800902ee040c38386fb063e303c1f791b5124e2bac916823b06bd246638286fb07de15bc381866d010238fc68d8e3b23d2150c48c435f87de1bec381866d00b224dc88291030c8a46f41af83a295d737349568d11169e02048bc492785e6441c60783ef236a01645818aeb16ca01fc0e491e90e9117ee39c873b01ba2d82179c3ef0df61c0c33691b5002635040af8d2f1a7234ac32282f301ea41cc69d8b710dca0dac63042f38c8a02040098d2f01d20bcc69f874f14f50fd6043801300b21ce439d80dd0472070c3a4820501ea1dd420f8b68815302a49ba85fb015202d40098009187e441c1fa819101ea30f43bfc5f50a9a49e469143f5816a02a42fd8c3f220e2e1c054873907ea1b523b9c9a7134a0d8c4de43f5815200243b985f50a6e02d42fd8c3f010a441c607873b02ee338414381032606016431f83f5233e01fc0e487c926d6214c3d1877f1a360bc4095477f895241cc4444773816a02a42fd8c3f010a441c004873b02ee008c018877f1b0a19543b9477f816a02a42fd8c3f010a441c0048c0f0e7605dc0118ce1050e00c498183f50efe1dcc49386428ee71bec3828772924f072403f936b0966249a670c7390dbe19543bf4c3fa606004c0048d391a6e34ac61f85f50abe15349394c3f802634dc95d8d2d0392020469780e90e7203d469f8b8d26dd17ee054937501520fbc2fd9107187a02d4607920d050e2c0c3214c3d8026002437d870501ea30562fa89390be1303e004915526812c0e1cf84b101024c0c883805901821e4c3ca889711221da43e2848916062e1e685813b19c12c0e39d8085001205dc081910700b2072400b803b19ae0bc455445fb8152004c69c9375073e12c405a80131a5e09ac0048d2b241a0a1c69681c90bf617c458186031a792c0e00485f50a6e01642108995a66e0fda2fdc0131a5648341438d2d039212c4040826b01d2016439c80f5231102a605a84cd0bf6441c3bf80b50e76037406880090bf605dc01780d70152200632b82148dc74b7c6f58d9c815302d42fd91070986222432184a7016a4c0c00984cf01ea130c37180dd015117ee00984cf01ea130c37184cd094e03746978d391a7634dc13580a8835b0e1c0df40b5802622640d680090e7e1cf439c80b510024a2413e85fb132a057c269808908e611dc8ad9356900302d400980090e721cec4008b03011242ec23b8d37006205da581c801035a2c1c05a8009160617ec13d8b7da20e2d943218b73a20e004c0b9868507e92d968838b549607004c0b9800900b234dc6a08d2b1a72057c0338081096a021c943824904f635746948caf01ea34fc0e280e30e9e1d24485c6b5150920060d68b07016a004c00480590e721cec40085f50a6e242c22b808908ee00cc018839921ce350469591df09720ffc40988530f9249d40098059233e34b2485c0b5001220042fa85370be20fbc0d68b070df61c1448591071273180c2b5490b87de46d400980591a8234ac69c815f0c8a0e7c94383ff1a52)))) (q (q (ReplayFast.packedGroup 6 0x2bcc5af83950252342c1738d1289eb1c1437d856f0e7e1cf439c873b262616c46ca8e2f05e22be4578845d0a7a2bb472484a10936012c22442238e0e1bec18f80090e7631fc6398c8d114e088a0adc22105021c1c37d831f00121cfc39e8739190236846d68d731a1a018407c82f102b6133406f808311e223b421fc4a108ba23aa0adcd0d0df61c144fe8da90ade36d42a185b1163902d605a815b259e0934031843f09c3495c84f443f80c61c1c37d843e89132dbc0ac899108ef46e403844739b320b9c6fb44558d0a455a126c0090e061bec39c873b18fe323464b8ca7068a1a145b388a7238e19b466e8c9282b7190407e806300121c1c37d8705099e13340ad845518ed056e26684cf01fa02d4031809700121bcc38386fb0e761c14239815b1c123654651834507ea15941268387072a0c5c6f9813105ce040c9498d0105be046c55b447381fa018c00487070df61c1464b845587ea1594126843f872a0c5c21dd15d026109360df909f0b2e46ea0adc4cd2346129c05a8063012e459c2d8815b112e1e4c406884d018209341fa85370bc217dc92b909687eb018c8ae8132849b16c426691a3094e03f4110828100c6002438386fb0e76323464d8c93068a0e7c5b5824d0bc214dc09b907d062d09362e8824c82b716c426684a70442018c40e838b02b638146ff839f08c611f40ab8cc0871716c4004873b17b63232126c4e107ed056e2d8873b17b502d6031809722ce00246408dad1a5a35cc07c805d016a36e425a824d02be03040ad8009190203e469680630e7e36d417990e900f246e421d843f0c1a425a0afcdad1b7212d46b9805d0f2a1e5c448887f101e213c1c5815f1b690e2e0048c811b5a36e425a8d2d1b421d3c2d882f30bc6179c2fb857d212e36c421f91ba849b00246408dad1b7212d46b9805d00c6025c12680c10716056e839815b1b5d0e2e0048c8101f236b4031873f1b6a16c417983ef097e11540738cb7009601cc21f84030c1a2052179cdb90e061bec6d4866d16021e32126c009190236e425a8d7300ba03e46d080630f2a1e5c448887f101e213c1268dbd073e2c041fc83ff082a14dc039801b0265093625a874f0b62178c2f385f70a6e20520afd1c70bea36a429b839f16020ffa05ac0630c8236b41108daf095235cc02e80091902025c8b384cf099a02d4060815b81ce32dc0abc04b225502d66d68da9073e34b46da85b10952002464091670f26225c40e846308f611f46d28cb7009e44aa04bc09704e209bc6be409792423682034c2810559004e11280110392059c6c485b11b29002604b91350012004c17980968013025c00980090e760a241c282fd2512055c05a9155228601a40589227231901a60098097016a32fc0048157010a0a2403291310e760e041c281b101be133c18680691a22064c6eb4157812e004c004873b05120e14186928900d245fc054815e8027025c00487390e76056c0448013220e05dc018847701ba47aa009c15b011202d403480ab0176025c00980090e721cec6958d2f049a34b41428381070a08e41c382e50066055c23b424d816a004c695873902b642ec69b845700d202f405580bb012e05cc02c87030df6093405b866d23be457c4da919f22861dd4885841f1a75093604b8739051a4cd20adc09700121ce439d815b010a05dc017919502b6002405a8097002605cc12680b706be45548a180b109121a1411f8cc6849b025c883828d23d5056e05a8069015602ec04b80130012016439c873b1a5634bc0ad8087222a0a1411c823b07020e140e1915882b7004c69c8069012e002439c873b02be34b4146838505ca44243e486db0dae214c26184cd0c7e204c69d8d6b1a6d01a604b806902b6093405a82f385e632fa0adc09702b644d4607424d80d2022400487390e7609340bb803108ee03741c5424d80d202d439c90bb012e004c02c87030df634ac69b8d2f04d2093405b866d097219146a888c70d8d01a6034809700121cec144838505fa0fd40a0928487eb025c004873b05120e1418682fd0026335c0a3924480d3025c38386fb00d2056c8838c0f24fa48bc1c7831a82b703a404b801324b901a604b806904ca056c88391ea82b7025c0098d2b04d24972034c09700121ce439d815b010a05dc017919507ea02d404b801302e60164034873b08e602dc1af84b9096a1b0c35c86c50ed6280c10f90b888e70fd4253920f012d0fd60ad809707160a141fa807f010236b21fac01302e602d404b815b07160a14146835f016e122434287671b110e2e88391eb012d056e05a809706ba004c6978d391a56056c25a84a926f234ea0adc0131a72020404b800900b21cec06086c70f2a057c6968891051a1f148f08384816b44d404bc013012e2262054c4cf26e9025e05a80130012016439c80a9011242ec04b806525121b8c179815b015602f407a84c70bea17c49ad8473187a14dc1cc83a908f2441c2a78d2f1a6e350470c860507ee34ec40590770c85056e39c90bb0112115c009800900b21bec39d8705071643f40ad8d370ed603a4883817700fe00c423b8475094e12f426384790182389c27a856f0f221b94492874f112a30b441585cb09cd0e2e39c80890012016439d83f5071605dc607803108ee11d425384bd08f24a745aa86e7018201fc03d9155196d1b9e3c888951056) (q (ReplayFast.packedGroup 6 0x134271841500e51b0e26785f50a6e4c0c0c6807d1b3a32dc6d78db101ca12a406092d30f2a36a44488641873e107495145fb849207f227ac23b238205e46808455820e0582124c04b00c244aa0fec73f0e7a1cec12f84a103fa0d1417782491ba2390c11f85b115210bbe39e825f0e7632ec66785b102b62a42124c73b08fa2a3c5a6823f0b62375a0fec73d04be367465b8db51b5e16c423e8a9b02b7496c8c64097a606063403e800918fe326c6408c8500ba03b42548345039203043c988970f5a1f3c112823b047e08f46358c7b010601440788c6f0142041c0bc8160811b002438386fb0e721cec382808d019a03640c480971a6634e463b8d2b0102017413a92eb259e35049438249046a08e425a8d29195e08ec00e804303fa056c0738d3b25e617243a7819921420c7c6838d3d0ad20bc429d8b1e83fb002463b847f08fa34d42228d3a812f023406c80cd00121ce439d81fd05de323422a80971b411156177845514fe02346be8e0103fa0fbc38386fb0d0a066418f819d1a2a002464680c701a61bcc383873925ce2c8c1758ddf072a01c419b804d05c10bce02690be85df07f404680d9019a002438386fb0e721cec22a82ef192e3624179831f1a360bc427a8dad012f025c11c44f59c7e1ce439d834515fa2be435b8afa85df02340ce82ee89131a1495542ef8e0e1bec179831f08aa07f41f7808d01b2033439c873b05de08e404b846d801231fc6398ca7114e328c17884f485df12241a282ef08d912266dc8d731a1a0bc4361446d8e721cec57c8af30d0a4c4222ad2eb011910fe39c873b15f22bcc22e8aec83fb01f404680db234619048da843f1c0235f453f8dff210e0e7c32281991a2a04240fe86851b4211b49438d550086005c3b48897101a466c87b41fd81b619040fe85b1033a382221fc6fb011a036c32087030cda1c1c39c843f011a0674179808d01b6190406380d901a6033439c873b08aa1b1405a8473047110fe6c48e3f23d2066418f8d1b05e24bbc59842f38332023205ac2f31b6902360468009091231da046c08d00121224646408d80fa02d439d808d0e72021c13d8239004a08d411d8249250e06342fd86c7091210fa04bc0f9004a007404b443f801210fc64b46c7820212fc06f4489811a021c39d873904f6122411c443f8012329c25a8c7f00ba10fa2fdc07d031a02d48da91a30e76023439c808704f608e401282350476092494386c70e9612242fd474b82021b9e26080de8d8f02d439d808d0e72021c13d82390d8a122607c84888d8b1bec381866d001231fc6538c93114e41ec65140b58e76023439c808704f608e400486c5019602d42448c76816b023436284cd01961cec39c808704f608e400480b509123232362c739254902d603e80b504421ce4046808704f61cec11a823b04924a1c10e91a3267617ec32080cb0e761ce4043827b091208e22fdc009087e325a244c02508e70074038443f801231fc64d8c7b18d609d4021847d01ce056e9488094811b1c0c37d87390e76023405a92cf031a062c8a48e011afa368453f8d15238e1a143368dff03fa19140ae8b6e816b02d469989fd01e902d64fe9148811b459c00487070df602d418f815b259e10fc2448067011a32347008d7d14fe345407c868508e60bac6ef80f9072a179e23b81b888e7002464680670e721cec57c8b2302b225d48dc8097888201d2046c7070df60c7c04b87390e760d140468d891a3638fc02e81c902120bc457e8af90e9e1b0471d820b099617d43e4853710a61e8c095408d8e0e1bec18f809707de0d142f380f9011a1b1c178924d1a4d0bbe23082ef0b5e4b941ca847288c316c498982f11b2902361a287390e76239c4748af315f2117c2d885fb0d0a11840848d991c9e4b2c0e485f50a6e116c09587a10f3e21fc44887710fa61ebc00b822502c200dc046823b02f202846694489887e056c96786fb00121c0c39c873b0cda1b146468e011afa37fc53f806101f21914342848903f91b1637d815b0e0619b421f92cf0e0e02d418f873b068a1b146c48d1b1c7e47a41788af68d8b10fc0ad92cf068a1c1c37d80b5063e11542f386e709821b12373c0f900c21bec38285f10bea15ac2cb80788d8b0d142f3873b0dce1b1457946e78df61c0c33687390e761b9c6cc8d0b0d0a0ba45828d7b072a2d02373c7390e760bc468c8d270bf63372363d24d1b311b1606580d70e7e1cf439c873b15f2117457684a10936012c84045e780121ce439d8c7f18e62d1c6534455868a1c1c37d831f0e0a15bc2f385b108aa393a21fc15b259e1c1c37d80b5063e025c6d08dad1ae634346dc82f1096a10fc1f786c3099617d429b845b20e6002464080f900c21cfc39e8daf01ce32dc02586c5093610d403a46c58096020c07c925901451b0e6da92b909eb1d3c593443f9b721c0c37d8da90cda2c043a58b3482b71c1c37d80b5063e002439f873d050208840ad81731a6634e463b8d2b1a0e34ec03080f905e213d426680df010610fc48944f59a56341c17886fb0e0a27f469b856f1a7e150c3a68b1e82b70a0405a873902b613d426692b089eb0a0438386fb063e1c144fe856f044613d47008d7d1bfe382468a85430b622c74175907f1bbd13d638286fb13fa15bc110873b068a179c98984f51b12388c71d82f10a862bc22f3c73b0b5e) (ReplayFast.packedGroup 6 0xd7e839819d02b60934177c0f700c2179a0add303031a01f46ed8d991c8e017425480ed01821e4c44b87ad0f9e056c0048223194d0896039841509d1056e0048ca701ee063403e8db9253e0724112823b047e334c8e0817908aa341205ad0732606063403e8387016a12d40ad815f052a01840ab925b01ee0184043873d0e721cec2394295801231fc87c8c9b00ba0a4e06086e50f2222543ec829e82b701f40c69303016a1cf4839873b02b6093492d825d052635cc6a28d8d068a08f43728a94852741cc126925b00c212d41c3818d00fa055c02e918d2302332c27a8d64849b002439c873b1902326c1a286852479056e147819d00121c0c37d87390e7632141af928b00c203dc4818b7501be1b84265866c816b0e1c839819d0012329c6ed8d991c8e03dc92d84a901da35bc230845f19a608ec11e91c11b7206d414985f08027009404680090026325c71f8e3b0e9e088c0048c9724b611b2009c15b004a023400484d5088a004c05a8ca3044703dc03080870e721cec92d824d00e102d625a9303031a1c1c37d85b10e9e16bc495831f0332138403e8009016a03c40dc81bf02f217dc63785e3020e21540b187ff0f6902d649482232422032406081bf0f2e17dc43f884f0bc5004e0468025088a056c26a87070df61ce439d85db016a36d42fd83450d0a0bbc14a8b67160a178400940b5811a00940ad84d50e0e1bec2d892e50b5e35cc05a85e183320c7a2edc0091902229c9728ca2888b057c22244d5a606063403e80090e0e1bec6538d991c9e018407b805d258216c42d7925b05ca0c7c6b78199213e07140df8179040617dc3e488530f6621440b185e102064c920adc025011a4c0c0c6807d00120e1c0ad8c971b12373471d806124b601749608d6109ea055c663446d9ac2373439e873b1b5a09741a292ae82b702341c380250012056c26a85db18fe365403085b10e9e24a40ab846c8bb713541c3805d08da092400488a726fa328a236c4b502be021c981818d00fa1cf439c873b0446035406480d908da496c239c26308e608da27ac24301ca4412236c009114e328c908874f01821e5c43f87fb109e0dc49c182e50a6e04dc23644d582be0e1c981818d00fa00246538e4f00c2496c960846102ae334a230cd6f01ca090c22f415f810e002439c873b190a03dc92d815f049b00740259277046d057e00490931909056e046802500121114230815b016a31fc6b98d950bf60bbc00992e482b7023401287070df61cf4063819903560c7c0ad846d24b609748e040b5811a00942228461096a1c1c37d815f016a0c7c124846c816b12d40af80f101060094046828f0e721cec03180df016a09341a286850bf6004c5b340b58012320405a84bf0bf5057e02e808d088a0094981818d00fa00240ad82ef196e320405a80e501ee17ec25f815f01811186004873d0e76329c6dc929f1c9e496c2d8825d1ade08f45484445801232146ce84450bf5117e6cc805d2209116639c873b06be4a2c95542958e721cec59f8b410b621a14727429380ba021c39c873b01ba461411a823b2201088e043873d0e721cec8948234821b0d1403e87cf249a089411f8cd2812f36749268dda804b009439c8097050e4812012c73d011a1ce404b8087050e1cec11a8239039a098c0788025003a0874981818d00fa043406f84c3099e13348d1822322560a1c39c800918fe229c87c82951119088e004912b1909025e39c809703fb036c06c86da82b702340ad82ef044611140fe415b8e7a097c38386fb063e00246408d9d1ae636d468685b105e2056c5454097811a4c0c0c6807d0012025c64b8d891b5a01740e4834504920a4a1c5c38915d10a4e6d68dcd0012325c39f873d0e76097c663823f01ca2a441128a970f9e225c3c980c10bb638ec8398e37094212ac5478e2309aa120454684351c21025e046809720e61b1422282ef04920e2a009c04b088a0d1407f90732606063403e873d0e7616c46ca805d0026225c3c987c30fee1164060845f08c20a4c554925b06ca097454b446180c20d1407f87390e762d0422e8b3d23e201ca22fd0a100c203fc8399303031a1bec382838725da0b9488d846088b3012c85090731c921cfc37987390e761c1422f845916a2124c70e85331a0214745ad401380fa1eb43e784f500250e2e83980090716328a177c345011a4c0c0c6807d0e7a1ce439d825f0d7e0bbc11f80e51522236c54985b108be365406081c925511afe004873b114e1afc6354445868a03fc83980090e7a1cec3828c851bae01842d888fb24b609746a68a91048232ec02580a500e6111485090e119ce37146ea851d16ad1b168399303031a00246408d9d1ae636d402e84b30b6209240048c8100c241cc6da80ff00fa32dc07280c10f2e21fc4279259037617dc30585e11b6214dc29d85391a1a36a4099803120dd19063cb80c0812f023404b86411ae60d141248d771ae6363439f873d0e76097c2508cb508fa08fc5474641811a025c2fd82490c811b0e25491fe8c83133c2fa85370be2180c2fb85c900ba4c0c39f873d0e721cec12f84a10d860d143208dd1199608fc5498a9108ba2a3a320c05d031a01f425486c51976333407680c108b61e5465688910c82475a362c4a9068a03dc02e8061031a01f439d80e708fa03045478791047e090444a8d4d1056))) (q (q (ReplayFast.packedGroup 6 0x20c05040a78106029a09ac063026904ce03181328bc31c4c31e45358e2a14d2298c7150a6114b638a852c8a671c5429945db8e721a8a2ebc7390d3901d6030807485bf1c5c16f42e38e2e0b8a16ec71705b916be388873686b71cec1ad43578e760d5a1a9c73b06a513d6042906282e302140b8416f810a05ba0bac08502e9103e033840e8823019c208440b80ce102a086c457021901c6043807089c31c5c85544d5875e429a244c0fb211d1126027844888ef019482f40098012327a239c009192d11b60048c8888c30024642445f8012320222cc00918dd11560048c6a888b002463b443f8012323221dc28d243d104e35387468717018c923435fa3061f3a177c063033210ea167c5d90bae25cc1b9429582923efa126c6070e8d08960ce86030375088e30181bc8443019c2094177833a17d20b9c8530ff9055e3e288910ff1043689a8012816b02d40b940c18ba22a9205ac739016a043439c81590181043639c873b23c903064cc8e0b132d02d66208c3b0d7630e2054c7ff1049025e3c288950f55009603d80e50486010c0484013804a004c04280090e76065c0bb8023003643a464b8c8d0102065c898817922aa441c0048c8518e648446358c6f04d6016c0c88041012e02443c388970f261b0c0608c9b096641cc6514097801208ec11f922d19010096012827d00ca004c88380850e0e1bec39d819701fa05dc017924f20fa0c62012c013010a1cec0cb8177005e0094038c7390e7649d2012c73b002602140cb81770036008c07e91070e0e1bec18f8009004a01c464640258e7602140cb81770036008c07e915502a205cc883802500e200246398c6f027a3222012c0fd072a01c42d780090e7e1cf463f8c9718e63204178845d0d0a00946538221094100961af8afe8027004c944802524164b3a012c097002600946e08009191a03dc9448da11c02019439f873d24b601c46aa825d009646e4027823d19da330405a8dfa804b002464680f72512019439e8024812f055c1a2809700264a2403287070df61cec054810d0446138418c824d08b20a5422282251a350a5639d8df71a4e0e241748ae8849b0a2c03287070df60c6469842259bce4b441c5422381ee1cfc379870724b601e403891b905c206f40dc833d0b460674228860c821b02a407b8157068a004c94480970dc6063403286f30e0e1cf439d8387072e496c03c807104ba007402591b905c2088c11282e525da1fdc44b810d1b9a33dc663918d02f6257a086d24d1bb635bc0e3810c844b019419c8673042d088e054801302bf019407b8071003a0a2c40040a982ae0d1404b801325121cec0af89f9001202a4453415f8012321464b8ca70bb641cc126415b80ca20020abc097002601949448009190203dc6d68d9d0e7e1cf492d807104ba012c8dc804f19c632dc8c68da5016b128c0bd847f12c1025e009928900ca1cf407e815b012e055c012c0b5004a03f413e82aa82af002464b924d194d025e07e8013251201940048c811156004c0049289190202d407e827d0e7a055c0099289196e00246408dad0e7e1bcc383873d072a367c05a8d4905ba025c8dc804f19c63694251817b059e11fc4b3415b968a004a0abc261054d03d60cc80de816b019488e409781fa45b2046d1ed045500964558260802702340098d39012e00949678009044631da012cd2f20e634ec0048c7701ee34ac02e8061010234cc98180b5004a1b0c0c88d0708ee427a012d0731a7612a4695805d004902d60ce84cf0be2180c69e85f50a6e34bc8398d3b01da12a40048c7701ee01740408d33070e06d492d8d29038a02d40c88d07238e056c69b40b5801231dc88284f5047647046574097802634e4040808d1a6634ac98180971a5e002463b873d0e76496c1118d291a5a097411e8772812f34cc07a8d2f00ba34fc5c6800918ee01841c3925b1a5213d40ab8cae804b1e54448880f099e1ce436d86d501b218fc32a85f5004a34da009c08d00fa004c7008d7d1b8202d453f9231012e067447f80ed0dca057c53f8d7d0e061bec0c58d15238e19b46ff917b0c8a05745b8415f8012323492d8d5504d20174881823d0446368205acd7d1b8200246468061012e067426788ff0be2180c70380b5223a355205ac4cf0bea14dc254826900ba01f40e280b5031634548e38dff02b70e7c20e8994816b071407684a904d201749a540979c1216c40048c8d24b6088c6e08d550e7a368412e823d135d01ce030804d00e9009629b919c802701f40468009031a4c0c0128013033a41cc0398c971b12373471f8e3700ba12bc07686e501821e4444a87d91056025c07b8061037206fc8dc85f70449025e6e68387053d01ce04680250026067483980b502b6025c0af84b52606063403e80090e760a541778c7f23b6363403080f70dca06e40df91b90bee01cc20a84e910661ffc3cd86c3120a0d8c49e42ef80fa06340469303004a004c83980b5033a056c25a809702be0a54177805d096a41cc00487070df61cec87c8c9b01821b943ca8891101e10fc0788455063e31cc1788afb06c62cea22ac00920e6326c02e84b5033a471c64981bf073e19141fc8603083a327a21fc00919361cfc39e873b18d6128423e8b5306c62f9a14ac22305290d7e21f83631629025e0468025002602d41af8096888b1ce439d83450911) (ReplayFast.packedGroup 6 0x49ea334c669043532b63428f2c994f4a0c0484ca3810e0a1406f4c9fa17615b4353863c8dc71b8c3be4c9b80aa00d264bc14502863d3c736839124b60cdc17082bb06f9324e30f8c8d8e5a1c3a36dc0cb01921b6a1afc26705320d7c93d4c8984ce071c11e8226990b1b9414f4c81833e043c09c4c7f8a9a31ee265841097b713145ed4c7783420d3c142837a98e70d3c34f4c6f8e520cc42d74c6b84ae0abe07980a485530abc06482a898c30dd41608352987f3fd41748f84987b183c3144c3b8b761d1a61cc5bb0a5930561e98534981f0a141c14bdb875e103243ac62707db1ef443a43e387c6007c1f64ba380a6122c1d483e4971b1eac1684b878e1617825bec2bb06b12dd60f782e096e70aec1704b7187b614ca5b7c72f06312dae1eb853496d314442974b67a1a648fa5b2c6170bad2d86142838096bf1d944164b5b8c36186401a4b57839a08ca5aac05d102646a445491b1001a08125a9c081096a1eea5a8c083265907d600d81f4969f0e9c218840a8c93469c3244b4d80a6028a1b9c34506e52d1e6629355075207025a2d1e710192d061fc8b3f868601ba59ec19d01fe1b9a593c05b0a861fac858812a96471c5c38981fa963f18742eb4b1d8096028a58ac10f07152c1e35784a2960b03e4581c04f21052c060fb81f9057a0b7a57fc3a70abe22aa421c26f0392210a57ec0e7008a120404a48c78d4a231a428d1e7239a214257dc04d08a601d257cc0f915212bde03e805d04ea0634871480784de07241a282f1100d2bce0cc8393037d113e227807895e304041554aed807a01ba575c65f0cca1c3a574c5c10e2a1d1a14acae902760a52574cf2d02863da255bc083030d2ace2e1874695530ecc1d8870e954b4a5c1fb4a9b80fe09c489c408d80fe09c41a2808c952f44941024a9587560f92489c42712252a4e25f840c9523114403c4a8f886e10423e0c7c1109216d2403c80704550a9e13f80fd07260a9a546d12504052a2e15c82dc94ff040415649fd899608824cac4330819264e2578f1c932300a4098497580c6069406f4973834e04c24b3c01b212521c613781c900fe01748d8924923e61f54438496385020aaa07ac06301e9258606c81b892bf09543a34929872603f4494493d81fa13f249bc345031a0582495c393055924a613f82ac83a309542f3870b03a2185c16f81fa924f09fc0d4874a91b706a446d49258c3a179a491c39b07ed248629b813292331aa413049138a3a2e8a21dc1a500c610ea482c1330062102a47fc3ab07d1239e267888291b70a3484e48c78c2e179a455c4cb08151d9e3b387c6914f18cc387489b8902024a44cc23f1085225e39a833a912b12fc205489385b607ea448c7350d01223e31d8746911b1eec98a877b252e01bc445c00707ed22263888746910f150c09548858f764ce2441c28d0db922063b686ca90ff153c09b4879874e088243bc1c922961f34438c20304560b94437c33f06f521ae19f816090cb482403748638e6e1f82403c8070fa121761cd83f890ab0e9c21983e890a71e7c377485181220014113484f874e0fa2426c7d5044d210e0489265044d2106354825e907703fc0dd4833830a1d1a1d5c3ad07561c3a414c05104b21264052482584b21d1a40ec0e50086090c3a4481b888201ca40cc0ff09f5205631b8746901f0c74099480b887a1042403d1f307190c763978316862b0c54380831c900b46941fc474980f6461a286c05d0e910e8e02e83a28a071434281480380ce42ba321c0ed0c8500862588020821709a4085477580be1dd2400c07f25011ffe07591f68ffb020491047fb89764e0a22dc27508b51fbe02f92188fd712cc8cd47d78b8642f23e9c73b21851b1e03386c68f9f12ac99447c980f64bc23e2c26f239d01be02c806e82c301f40b0420380ba080a04ac07b0129089e03f822682c701f40b1416780fa059a1fdc05f07f50fe602f83f8812301ec0484465810211921fbc05f07ed0ffe02f83fe87fb017c1fe416580fa0592103c05d040d082e02e820a840b0174102420980ba0822095c05b0255118e040846288cf0204233409380f6024a115c07f045511a60408468845301fc11447c19126222a3dfc89310811ef644988628e33224438c47bb912a4542370c8950dc11ee644a88788f5b225440d47ab90061faa3d4c8030fad1e8640187a88f3f2174421479b90ba20ea3ccc85d10311e5e42e87b88f2b221443b4793910a21ba3c8c88510511e3644288648e6f226c39b4787913621c23bfc89b10d51dde3ff88828ee71ffc42a47718ffe20ca3b6c85311011dae42987be8ed321fc427476790fe1fba371c8970dc51d9644b88068e9b225c3de46ef911e1bba39bc8870ddd005e3bb80168e331db400b46e38ed2005a370c765002d1b161a2818d04e20db21c6c05d07191b0e25f87188d7f019492746a38b864352350c72721bd143e043850e8d3f021c863469d81fe422a237c08908dd029604180a485c31c5c170421380ca084a238c08908e111d604484748c7b1ce434f421b80ca086a10bc065042d085603282148433019410c4239810e08e2118c087046108ce0438232846b021c11a45fb810e419a11bc087046d0d5639d83548a5f1c5429745e78e721a82206c067081904c60318130826f018c09b413980c604e203cc06100f1028e04180a28143)) (q (ReplayFast.packedGroup 6 0x243603181330052037a376c065042a00ac06f462b8e761d1a16ac3c10a4a20e441e878d0f5618ac37682d492130f04483c6110c4d24061df862691fb066c65148f18e7202dc14686d691b31cbc2b248758d6e184443a868891a30afc17048c58c22217c3c3868891871abc04f825e916b022404389249147228c1a4893b01a2033c066893f11a222d446488c31a2a0e1436f88d911e20da435d901f05d63eba461c349127e16bc45a88c91a5a234406880cf01860224041802d0032021c46188c5118e1ab447a86750db2232c13088b100ea103445c86b50c720c8c47e48c38c4a19ec2d1875f118523f68158ebd083640d2478c0d1019e1b641a488a3127e234401582131276033401680870e4e08841c28733120223c447e86b51fcd24067c190011ff63ff435a853d123523f60428369068a30fc48f8f710a7a3f3247dcfe51fe21a147fc46298c2218a447bcb8d10d123d604180870d5a07bc13048a3920e1d6448488a30ebe23f2474ca9700dd20fe7c88fe905e2405241ac835107e151a451c8e9069224ec0448085036a346c45188f71202167c47a8507023a04a46868f1f1e5a16c447d49018692346c47b8d2511d224ec06880cf019a16bc3928d1512021b7c1c2890d12061b040948faf1f4e0b9c7c44d31828e3e7268ac0d1019e022404386fd0e4a3452697c11d1a2134b61a480cf019a030c1c28d2b85560e5a2cdc59b19e934a66948f0708f63c0a694c47d08fe3ed2693d01d1f5a0bac7ff4d25819e347e01582129a37166467a4d198f36147a68bc79b0ddd12862e284a09a2b1b742ed4349869224fe46987590ea224fa689c78d0fcd245e15990cc91db0acc16946918b761a4246fc6cd0eda49221a4c349036a230c3af88d0914b11742da43498692227c19a811b11610d2644f88b7018603340dd834911692286450811d0236237a450c8a1023e2292470c0cd018606ea1a4c93b06420cd4067802b04260d2406180192126166447048e388721032470c93b019e03340438085070a23844718f2891c3021447082f11a2623b2470ce7102863d821a4c2b7010e021447082d30fc20d24471812905e2245c689c1591e69238e79183451e3d238604288e311c205640948f1e86930adc3f691fd0692056448b82f58e460bd2688c5070af21482686c723025215e408e8547219e1482685c5090b0e047c684c5211a0f0b4c4c8c7ab107924ee06689908c9b1934387492d964609823f9c7950fe523c64788369127523b6496836911d9341630886289a03033c06182aa99f71c5c3a34cf78a02128267ac7270b5d33b614181d30429339e13e8cdc99c7014c0524a1b947e28a41df8a1a83b707640ed870e99c301fc133924899bb072c10a4cd98c0617ca4cac3a71329335e25a839f0c8a0ffa669c08109661eea667c275032a46c2666c1c503c5332e2fc85e4997f06841a7816e992f03f48b14c0f872a0aa25c9c0fd033a037a5c7d027084a40ea597c4cd08212a6625f84fc932709ec12381cd0461244e3ac8751179d1d763ae89130ea61d5c5c7491398ce1d845c9475d8eb21d443ae8b9090a3018c66546918b262da219dc47d08f63bba00bc33b033606fc393859906fa16bc65f8016820b183c3098b2e802f303c393837d0e76066c0df81b90b7e1c443a3833f0b3216bc29b8359010a06040b6838b0706035406e8265051209fc14680170ad6159c38485170c464d543488851153204147928c971ea121460cd81bf0c0a0e0c146828904ca06e40bc8851052a244c73b8ed5027e3a32489c2951226264c73586851cf9264e09f8cd692273a043428e92852b0a54489813b02923f1c3428f8e9227244c0a18f230d0a3cca489cf4b0d0a3db2428c851199a00e401d88999dee050c76f485190a2335c09f8e531d0201046674851913239d47288e6b1cfa39e473480070956039411f864507fe21444064691a4b60b8419b46238bb61a9c23740178e4e06fc2cc85af071606e42df87110e8e05e4489860d0aae1c3c327862f07660cdc20682e1088210cc0e780350c4600dc3418691002e264c666cccd027605247848ccf1f1d333666681431dbe333c7914ccd9dee333c7a54993999a041609d81491f2d005e54c889919ae334c7308e5f132639647298e571cba020423d839d08ca016c08281c90152005a669cccf027e3a02667c0e5047e02449328228913339447358e6901ca072444c4913837e06e42df87110e8e1c9c2cc81790c0a10e484d856909fa327c28b851108f21a9c3578491081a18fc03c89131532334c7288e6b1cfa39dc7348e7301ca08fc0228cce99a7335c09f8e531d0239fc7498cd31d19335e7318ea51db63aac76a8cd381ca010411f8ccf8d0a210a54cce831cda04fc75649139532333409d8f8b1f323e5c7ca8f930d0a244a666cf2502863d4254cc0e9199a2a646678eef1dca3bdc77c8ee71de6109c0c984b300fe4e32667c0e90072024c3c491f302863d148e48f4a95333b7c7918f311e663cac796823f084e1a1454c4ccd827633340a48f8503923e3a666c03b01d23334049878923e605241028f84999b05247844c0f8336303a665c0670acd331e07f80f11de92cfe255841f167e0ff2660c39105ca0df465fc2bb066d32ee01c847d012532be11f8cae996f10a42128fb6932712a44c94cb58f0a0242657c09124ca) (ReplayFast.packedGroup 6 0x143e1608c6106ea1ca4199850f062d42e63948333062d42c61e18626a15f0b5c61ec7e70f1a30f2855c2b30e421cda168c2b305a1429e6838d10a1431c44315509f907a1e840a7509d8e5610142b2509b8f1a241a84bc2c106ea0d52847c0510145422e3cd8524a10f1c9433650838e5619b2840d355097a129283ec0db070541ee0189354a0f317041ee8532a0ef41dc3a98751181141de6058759181941c683887530eaa2fda838cc0b0ebe2fea837cc6720cf417c3a990638ea2315a82fcc6718b21d6462d4c678eaa1d7c3ad8c66a0af036c0984f8995ca3e2281cc75318a92b963aa875f18c52b565728ad50ea62b62572c7550ebe2b9280fc27b0471407607d8074a02b007c0fd44f389e6037a800c5bd11113ffe2918ffd8f36219a7fdc4c9050e08e401993549fcf043c0b84fcd81fe14027d7c5d907e6415a5e3c6b70d822f1a7c8c6b70d8231325f4c6b70d8230025c8c5cd0ba22fa25c7c03505922e1628c870e87db18441f6890890af03b44424845971e3ae2346c5fd108a215a1f6c3ed0d192e0e35a8c028c8f0fcc323476397061d843b18f9097072e143aa875317052e165c8875f17093eb60e685e08aeb0f042ba4f9f8cda19cc2054f9d87e63d927ccc7ab05a53e561ef81f10bc11fc692187f09edb3db43a9875915cd3e4e625875318913e4662c875717053e2662a875318a13e0e0e9828304713dc621c866d0cf13db6572875115c53da60e681fa9e9f1d445fd4d4181d63502001c26b00052a6e0c68a9a811b0634046474981ca1d22496c741125937de07b8078990b03b46424ccf80ba333a665c4ad19952cfe0758b3e964f064c593437384e20dca321c4af0c8500860758020821703a40854af381fa2bca021c0431bed32be0c78cae90970cac4254ccd807a333244dc0e711352a660808a98992f09fc64b4d0d8a0e343266cc19d19b1200613888008ffb12c43fe47fb832a1fea3f7c2730fdd1fae02f87ea9d0307547404e4d89523932721c27d1c85068e0d18e409e6b068c0b84db58b8a36d2796c28120fd3cae0cc81329aab043c6aa4669851619a23e4c0e30f91068639d817500621ce489780db26aa06840094f2585760d4a5b2c6a516c9395e0d18e569c77194471d4f1f834613d22fdc2830bf53c761d485329da719146ac48cf9da6233a783c4cb0a9a2d3a781c1cb04253b4e3a988d69d7b0b0418b4d11823e3442752c7451d493ab62cf85ae9d4b14b437f85ae9d1b09f410c4e83805e006c0fd4e8185f2085a73fc1cb042d188e311863c9cef03a46ac4e758e1a0c6a00bc391002d39ce15d83549cdb0e6c1fd4e6b89920a1c34c86d89ab336b46ac4e69899e06a42f8491f8392247a732c5bb0a5d2f260a58e64978b2f145e486b517992f1635d86b71789398e1ac82470fa539861e183c11431395e08b90e490a3012c2288850963b071413a820281df03bc58e4e53839a07e2727c621006939361ce847b08c539261ac83849c8f195469d450f83a6143a6b0c0f71ac1390e32b82189c83131c2f84e3f821e444a36bc94112a6077c4a146d58daa037436b4e3b8dfa1bd4381870921ba38e613e82149c6f1d343e14b5f9cf6050479843c58846120402280e709560e6c5af8d51101a46a43b2882f078a161c2714b5f8846120402280e70af215f41e28b5f09c5042603e8109031644da717c5790afa16045fc4e2781f235826a4c6451a91388e2e085329c43105c76c4e1d8a12147a70cc1c51ab9385645482049c2318042f64e0ba4f61f546704e0985ca31da703c7130e8d38162cf868096d3410c81c8685201d025e2e18b68808f011c04b4e018b5a16ac2e085110a6537fe20b8e8e9bf71cac2b74df784860252273c77909cd37ce20a86809bd707141014d658c1635926f3c6910a0137966f28eb3084e40826f2c42108323ac26efc39514fd376e0e4850c9baf077c16c8d130c59375613791c89ba3423415547db8e9a1f6a6e6c243220511ce8f98204821b04342394dc99da611fc7304dc58e261aac8344dc18d0219fc30a85e09b7b17045b44db9883640925b8c5110b822dc26dac6af013e12926d8c391037d36be6d28eb29b5b00540028b409b53183c3134da5883e10948104d31884a04ec6984da19f3e04ec7ab4d9f9b223e026cec77b227e0fda6cccb45012536563b884e30ebe13926c8c13b1e85363635687469b13218c16848f791ee30f2069c0d311ab03140df48cd91aa1d4c4664d858416449c0954d819d763e9409d8f5c9afb047c91f87e90f3634426bbc991247d35ce5c382dc9adf07bc1714d6581ae03142804d6188a601e26aec2690a1935663ba82049aab067c68ac5530265025e073818f02f616c444d80971a2935461cd841907ed35360e28d4984ee08126a2c3f9017e08126a0c4e310ca20ba69fc04b10a1009e00f8027005a00cc83085309a7b202440f4d3b899a103269cc61d0bb534de06d80cb037d34d6141824b055534ce06580c90dbd34961d4846e9a2b041c0bd8162987f43741094003868a08fc68a81610006004461f4d158f661ec43ea878b100200140484caf8b62059a61fc267195d2e360c5810902552a5e02d8193249124fe1c88352924b03c40c080a0923f09bc105491b832204aa428c0ef00e9212e19389d68b2f165c306885120c90ede2648695076e11c23cac7951095)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1401a436586ca0da44f94bf1851608525d0c58b0b1e2e825c8cb9117e124c649890fd17f1432646882e1057a00d284dcbe108ba30d2250c09f0941236646c872f0e1a0c5a75fcebf1f55419e19389d897e32fac2ec8bf09d7f04ec75f4a1590962852831c72920a141562df8888a0a30b1418b4ffd8b8a2c1a7e0c3691a4d3ec639a90249f3316fc3a34bb19f3216245d84f9997de15fc5d44bb18af22eca5d3cba70b1215e45d84f93975e3e463a98bb2974f2fb42bf8ba69e4b2d5c7924e899f6a3a2420f8fb092e715ac4b985649eff1cc4340460d898e1832727c0c9018e0e0a705c3a7081d1a26308868895c317645704d8982523e8a570c50b2191274e4e98ae08c8f1ad43234c47988e1d4c6214c31836a034a60bce2b10592f9e06585f497032e045dfc7570ec231125c0cb8116ff1d4c5bf4b2d8b8614ba595d0a71f812ca6395870f0c3f187c7274ae5a1de00d2569c3bb21f52aae02a83e70a1f00cc0fc40d381a6419c0698c6685ab099c70542c981da1b94136910281a70b240698f930592034c3aa875f18b90b2616a85c321aa1d8c82c8ae50a1e034c16485eb16562aac60b8ad3165230c462a81df025217647bf4b2b8ec6143c82c8ae50c222b548848f9103be2efc2858be7165a1d4c5954be785660c8c5f38d88977f2efc60e4f9195621d4c5564be78e3a1c8c60e4aa79322148a16acf890ec64164572850f0c220b548388ad50a12047c5538753155a2cac0ef871d0566218c16b4aa795622cb468581df06460acc5e088f70ce6313a16ac2d5154d2efe3a98c1895cb3e445f3876320b2143c5724b3b83be26f2572c75f0eaa2b545728c2d1676311430887230b96142c1598bbe9f231d8c28790590ebe1d5456a8c0b16762b346224e1d8362037a5cdc3c307822e6a617c2b306463db2590c33105bd0b565678b2105aa077c159832311ee19cc61742d5959e2c845da8bf103be0c8c08f82d49a170f042c4909a99ef17645ea4c8d9f2233dc62c4be78e22034c2e1862b0d62171486a4bdf8f32219a164cc81026a00bc16490e8977f214c86547e38b9a174460940c18b9a03023d3c1df0c51151e3f187a689e704a4391850b0b9616dc828854689db13b427947958f2a1a22483c5231ffa241a566c2b30646342a41bc50b0b9641542db45b9878638742c1cffd0c59034e5f3906701a641c4883858302a219d45f390f715aa3e2488485b90a12047c42488371599160e06990f717ce1d8c33a906320e244242848ad50a1e047c7cc8bbf0e8a160c15882d30fd21e6c566c5210a461624566875317792efe5f387630a1e418c56a80d321ee19d483891090a123e6408f8c8d21d21c34158870105922efc16987e903561e6c09885210ae22f7a7ccc32313cd2f7e2b4856b099617c25dfc701056244042d285210b5e20f41908f988b7344245df85b90ea62f7a646c01d1919442661a87531865418e15d833520c5342615985091a112f9e069907121ee41bc33a875f0eaa2f9c6228ae50a3e2f3a883d0590ec520d62838834a20316242bc8baca1ff032c2f950fd8b1a2e9a87cc1130269434e828905ca14f131c66250818a2e1c3a831c7d305b9416615d833505bd3eb628585cb21953db608f90a699ef1ad46274bbf97c216e461a4791898e11c22c1c35906aa0a145df451f8a1211742c183bd09b2147c2418791107132360c380f1014916e628485b8977f3eb411983e5803a00cc1f24ad18e2618546464acd97c20ef45e04ac7879e1782498c5870b122efa0abc15706d9235604180890186034467b488f9f463ae409d8f5a82d704cc18a40d38b86034c1e883e1111e24c415d82df156e0b8419a81eb0fa641640b588d4911f034c2e187130e763db415d888f05c1035630986b50d15034e2e180d512620aec16f8533156e0b8419a85130a2a034c835493192622b5249fc93f15a2172c566493f8ba2173456340d58b8614cc55b870d0a2614543ae8f6d05c20b7c83581eb01aa08cc49f4f6d92623db282fc35506ae021c82b505b810a021c1ab5059a0ae00d40b690e8a0af0b1c1648034956f021455b4fc1a176331482b856e9e3b42042514933875211c2498c9311266417c49889330ea61d5483149338d4617aa498cf1d21ee3e243b1893120be143c7e083d709f224cc3af8c4517ce2f3c351845d09b230b42e5905a92670f5c35189329f83417c2e190f90cea13e4499875f188a2f9c6168bcf08ba172c87e493397c230d45968c1d08ba0c8c5e0857f18b22f845e084f909b640dc39a905892631c4c39d85c30e8e43dc3a987550ea230cc62b8bdf08ba18d42878b2b126624c42e190f9183217640948fc1026e04d406c80c701b600bc16490d2a1fb136482d50fb8a0a14b287cc5110b2a14b278ec5c321ee11d41da8f1ca1ef1c4c35590cca0ab21243df90ca9eff07dc7bf50518f7e212276cd05120aa106c76c50f583be26c2877c72d0c421c3a107c7090dfe083a874c35906aa0a1411950e783be26ba107c20f0cd9438e395870ea1c3015429950df8e221cec16087290e1d3eb67d68232a1a7037c119837706a5433e0ef8a3e9a330f044848d1910cd269e0ef89a68133171404c4fad8c363eb2866c73b20d1431e02a83e8a1870f0c84dd09b1072147a85fc0f1014142f6098856e85ab162416a4d079a0e1492845d08b10cd) (q (ReplayFast.packedGroup 6 0x2daa195c329065623723cac59d1cc916d622e87950b692df6120823f1e7122d635488b4957f1abc8344abd8112021c69c474980721d2255cc50b215525a64b48ab91caa08f472d4ab9847e090474c4981810e02145be41538fd6054c65749699cb23a5c1218ea6925b168460a4915810e022446340a381e6028a28ec7130e2e1472039c0f700e5228638987110d0100ae37c802b010e00640418fdb125a34b22f4c0eb01d2373a103c1c5040d15a687a8a608a3b094c0fb41b383661c544d541b38e261c54867414b8ae214742c589150b1e05240a588a10e8217a4124925b01ee01e44b4896d036626042b485970372037455c914104c52ae638987150e2e1b5c51ec11b138d06ce07b807904921c4438b81b503660cf465e8451088226166f483c51bc525b638a8a3c92d303dc03c8985157917a628e858b0b1e05240a587110e2a1c5c643833d0bd206d47a745e9829204fc638814b190e14742c581990e2e1c4419e87150bd225a455f8fe7225a31d40ac8ab88bd31c5408d8751130d14760a4814b0e221c544b6851d0bd2291a55ed09324b6013c6ab49858492496c65884510882358c1e28d5a8a3b1c4438a81b30a3a291a4b6c96d130906ce3888717036a0cf46f08c8703662c0a48ac71523b624524c4d1170c4d165e3a1859701bd25b638887170b16047c08e896c93031c5438b89890b16260408d8abca3db1c448374bef8ea62fba70ac813038a09a470a51e984ee09a46ec51e5838a478e1348204a3c3122c1f54d998c1e42aa56bc0e722ae11f46cc49898e221c5c4c44acb839a3c3a4c4cacb0e221c545f68121131117a638887170b0e047c56b45698de21bdc0ce81990ad1165e2f48596930b1c4438a87171586046c4c251df930a047c4b648a18e861c5438b88a0a3bb04c4017821aa3b71bc437b806300ce15aa8ecc12112a1228655b88a0852703b4149415784ea0bc40ab8208a107420c2028680a3af1aa430e863ca3ab170459051d3832e4d72559c71515650c1e33691cb060e1c3a8e8c28921e2084c0ea82dca39f153426a51cb851230fa8e4c35d068d471e07b81ba8a5b17041ed852ca273133c89c51c5899e131c58f47db81d2099c0e3803d047a0a643ed81e2a3871d1412f4d3d873a119469e83c6a3830da415b8346914b142c45251bd8b8614ca8dbc2e7236d46ee04382870fc946de13a82089da712e476951b581c601ba8d9c287047146be25f8410a35b170429a51a7834e17d28d2c01f00e9468e7778ee51de212e40e2839b08324522539c4190736072425c914893af29cc4eb81df1375347e68f80dea343086410a830321b9467e01683e6a33b1d443ac899ca337076c1185199898e34928cbc1d302b546560ed869ea3274ba414c51918ca21c3a69acd350e8d463e1cf84b107f1463606380db09f924ce25e8932a30f006c8c35189834e04da78dc4af09723c6a149c26d05250d7e0e3823d06bd461e01883e6a30b01fc133823d2209113e07d844e92fb1aa482a497b92fe25f42e6897aa307074c1418212833f043c0cf5181898a0ebc110517fa2ce07da8bec00f22f70054286517787521e428a9c6a522a545d625d86cea2e7069409b5171824223b28b7c4a909c945b6263846ea2a31c34380856899271c5c6494b218e721a9c444476785722c82196c2e722a21d9c196516b8b8212922efc5df0c81459e19790d8a2cb0cbc5454f0f80aa3c3a73bc2691ced13ae07684eaa267066c89940ad80b202b28afc65d1329457625b8d50a2b712ac29e8d508dcf03ec03081a90dcd4566043828301bd455e258839f07ed3cd60878f34910f064c44351558d32494a8a9c6170c79446e074806e9ffb12e40e291489f0f1a6423842e985d20b9c7c346e38dc601ba642c26d19090dce0c683729ff7027c7fe4f958d5e3e52719c6991ff5010e0728042953310e454c48778e76446a05bc7391c6602dc85d801283a3091c0e8449f84de21da24ec49f0e8a12728a8c2e7163945363228cd7234a08228a4c645100a35228a0c2a50546037a89ec2bf05bd1f9607f921e8f6f436c3f2923e8a43142408e85210f6e436a89cc2811725223e5af888ea26f098c13082a3047117ee31e85fb0cd944d689a82aaa257020c04484a2921f1bfc380811891cb243c19388e48007039400146678cce1c3a886c5090a4543be1f090eea20f065c8725081858a439280cc51707712856397908090972854425910ca01707cc8834c938572324a122c21f048902c623080b108a93f761e885130a652e163958b849fb7021404383589e234064814874f20553c3e044912a9e173c2c8058f1104823f72785cf0b047a090c7874f0b9e1608fc7ed513584f60a0431e489b809e42ca0cfc19f026502c688a80b1047e117a022c045113544c60e68236a2531d44894512f85760b7a896d097072239cc19c4b5f96be051c09e8e9083eb00bc0fa512b875200d2894c32913b144861428238a23b1a14113511b806600bc872912101b644669ad8012a2230ed4237510f86360c5c0d2813297cf031c5f3510d8652270236fc28d0dbd442e265840c82d305a40cc8118901f203c18a4ebf9d7e3d82883d0f705bd440639689f30e1d27761d390f686cb0d9497b89dca1fb0c6c87dc1130e1d43de15e82bf006943be1e890c893e70b0c4f945558aaa2fe62a5870e93e7) (ReplayFast.packedGroup 6 0x11046fb52178a9a33626f5cdeb24b63b8a90ac63f24223bd41418ee704fa3ba41458efb00b6099406e80c919c246643b691a924261b3c3428ef30cba3bc41fe83ff082a0e6c47484fca427037406c874f1df218142f9521185063b9c03f827d1dd20a2c77d805b04ca037406c80ed095e1b9498a87770d9a1d3c5b3c5f51df1101677d86e5095e03b431f826501ba14dc2028b671dbe016c0c8820b1dca0a0c3318ee719c21db43648685193e3bca105c19100b60bc46c291b122f247cc008820a9b0b002c0068d84a16f1b94076826505120a147728ee71e363b8c6ea90b70ba52d9e2038b66a41f01fc0e48d5ca41b099413e827f1dca3bb40e482f1171b082c8938b8c90af1b9442b520b80ea39424d4c25b047a26a2903cedf240b0c3477650fb822243ea901c1c704de0812892d12500dd48064738efaa3ff04c476f51f98a6e150c3c84f398326063c79c51f79dbe050477551f58abe3be28f8c4391de947be0d485f4a3c31a0c11c51dd8c7e1b728edc06101f2037a8d1c41f08423bd43008ef6a33301fc13891b0a32f4494104516f84d209bc774937b1dcd456e6638c9b895612a42578ef11de63bec32a918087570eac64d5117829a445a895c38903223bac1808edea22f4a8477b50f5834e04ca871c26504ce09a41368ee71dca465c77d50cf838a09a407684cf09923be477980810956017c44290e3102646a445491b10406064c0c782e51e733b7c58a8ee09903221402f8ee901da00f4037877b227e452c79c8ee504d2071465882031df60b9426784c91df23bcc66991570326063c29b8edf19023b8279cc8851dd203b401e806f0f061dc43c087df0ef644fc25390cf0c7e43a477d84cf09923be4779808122ae14dc2a18edf23ba067c1868ee11dda063479c50e99dd203b413686e519da0a6c11e8ee6a19f129c0768d6b1de6132477d86e50347068c2744e4181ee331c7288885007a3f6a3f7c0fd12551e4609c8ede8dcf12dc3738ef883c7057c772826901ee017c6b08b031dee3bbc1cd81451dd6496c84a80791dc600dc22881c51dea12ac076915b021220344098ee1239a1d34454820305ca0bc477681e3072231dc773415f87ea057c77d43f58d660fd476f87ef0f223ba2548c33f07091fbe5828d611dee0bcc77187ef04fa41fc0a28eea8fdf0fbc8d1479181ee424c07b8b031dde433c25c8061003e013477187ef1dca358403c8ef7082a11446a88ef5101a46a437280ed239a20bc27284e908f23d9c2fc8ef9033a131c3c891590d06322477347ef9272191440988a91a990fd607b83f515223bd21facefb01ee2c0c777839b07ea066486784b9195632a444283f71022204c3b488a91c823ba471382f3212a0bbc77b8ee300320b9439787ef01ba49ac1c98eed04f237ac772830b1c761c3c2ac8ef9032a1d3c66547ef80c24d5c7078ee50fde3b9a720cefb0972433c07b8b031dde0e6c44283f7235220bc26981991ac21b9407684eb1dee13a47b385f70bf2390477c50e3a2ae433e29b8d611dee14f487150a58a6e429486790e39dbe0fd60cc83f4a19f14dc29e85431dee336477c50a58a6e036c2678ef90a72150c77b8edf08a604cc7f3c01b21653f6e075806e809f013c84a4885883e107420b8e511dee112477745d3847a0a6a0d1c41f09721f3c6b583fd110a3bcc2e981a31df1376e03f8dda9ef731dc77044899e36122477a4f1b9962496c7284ed78c8a12e48d491f307f2393e00a8d48996303b413b8c37883e3b4a499c48512651b9e25884ab1de63bd404486e691d31214777469f84d2017428692492206070c0e4876d04763b9c3648c730d3e1a0c1a590e890f7000400688e88f7310d403a41a38956068c43d87b9235220ac1fc84eb073611e48cc8eee8347062413686e501da12ac3648683186e0fe48d4882f09d613a423c85f70f22068c0188ee1031a062c7768edf061a04c261bc399214922161cf8ef307363bbc003800f04da1b9407684ab00be4c54442877108f230dc8cc8ef8986f03b437284e904da17e477b8449015a394234bc28d0d2e1b7a402c1890716043c09b8ee1031a3bb41c88e4f002d1fbe6588415160a3bbc22084511de23c6c322839b100a1fbc17282ee96cf09e4257840b081a14dc2af85530c7e3be477b874f032a1b34665876910f924e6322839b09720ffa0f1c1c7047a078c93d8b672475194e49c856e8c9b194c3264bff8ce21ab46e04ba18866391a5b6cb6d1d8e107c8274b6d882e106c76b4931926216445d0498f931e2ffc5b68521186d15762a885490e1d155e2ab855d21b93c067bd8241047a3c027bdcefd047e3dea2b1c5630e1d16d628585b49ecf3f6c7b3847f1de93f6e240847b1de53d3e6298587180d3ce613580ac9d4f323c72c8c949d331c4c38b81cb03f5396e38887171cb53a5e3888717067a212c65e4e5b867a212c6f04e5980a61c4c38a8e589cab11ec72a8685105b20b471584649cb30ea48f04e5588f645ba4b6c7110e2e0cf44258ce88af7052c2b9c7110ae625b42bb8a688ae71c4438a85730af6291a69cd26909c9349e6768ce704c127063888717067a212c64342e986420ba4693496f823e04744b746978e161a5c72449a79382269c5064cb181f201e263ac51121c530562e18ab687b71aac1ed4b6b8b7633ea1edc5c107b644aa46ec5bb0b3a))) (q (ReplayFast.packedGroup 6 0x12e42388ef91dea3bc427690c111290c4e03e80b3239a4a3425c84b51de242ec779415b86aa08e205fc10f1dc201f40898111016632ac654815b05ca0c4c18683010e1e3bb4775818d0cc63bc402f8e3f017e187477d86611f0612e47738345232249240b986c5070e0e249358ee8a3233e0c77380230052069c070921901be3bd425e8ef30d0a27fa331c15b0222044c6558ca906261c3c0178663042919ae331866b0e1d45be234833f23c144ce6548cab034e04dc731c72b232138fe017821482b700bc10940b381660994017815b04251c666578ef282b702cc0ad8efb04f23bb418682fd1dbe3bac333c1411bbd1986162810f061a0d520adc0b304ca00bc0ad40bf8cc2199a059c02300523b9413a82691dda3ba40598c96817332ac654864c81673b941348ee904ea3bb4132913304ee3bec2648ef3099a3bc41cf84cf1df2008c71f8ef504de3b9c1348ee904ea3bb405f80b90166040c018801b00520cfc82b834f1dc216c465787af0f6a02a42348e4d0d063bbc7318ee3038a1c6401e8b051ca138fe13b8efb034e130c8b74a91952232ba34ac4c90d2a4d525dcc195100a0bfc7764557882a17e425692190ee2155c2714a738326063c0ca8edf1dc23bb40a68e3f1dd520b60d381328bbb01642fc84ad24321eec41587ff14e6155e23c856c83af04cc76f41d5a3b632ac65485571df207540eb855d1dee17e477d81d31dce00cc00e85dd081a457c20a8eef193e1de625784d31de63d9c5398685073a20b22eecefb1dce09cc03f9219019613142018ef30bb61a1490585f9095e01642148bc5179a2ee427485dd0ef1476e01982212302103c77984cb1df2129c20a843d088210cc77b8e511dde0cec2fc803f1a81447621c8894971b09dc2a186451719333e257827923612bde02e81c900fe48641738af7071a3b848f98ccf23323be40c88edf021e445a852ceed03223b7c0c68ee1021e069c40282fb20ff0d4c8724af184f62bc23bbc63f0eed303e04484c7181e3bec77884ab082a48640d3806101fa39449ab8ee50c8a09dc6ac4e57872a3baa607c4c7034e0a048ed8e5120fe078c8fb4a73a432134c7798f670952138a499c6b31dca18fc0308e51029a3bac83f8c0f04f608ec8eb8ee70f8a29cc3428eef12663bca1b5c36b032a24a4776436b883e486425c805f04e601fc3dd877b06d6395c3228ee519ce447272bc07f04e612e490c841f07490dae90c841f0c7e0e92114c27d055608ec3598e3b09560fbc6558ca9098e02347798d6b101a204c8e68e2b0eda429432d921f1dce09cc34287fd00421b3c114833f06d605747768ee11cae0c1a90fc4c71de635ac94b8783083e4864123911d95da3b8a852cced042a219677381c3044f09cc88e408da432069c31f80611ca2107c0468ee504fa339c67686ed042a0aac7718ee7099e131c0e1823b007a3bec77982730d0a089c43287d0811b0184728863f0956486402f81a70c8a3bec26782810db2239c3418eed1e5a383c06f8ee7010a07240468ee09e5b018c76f814110173cb477547778c8a33b477246cd9152247a0d3c1a71ca21b3420a921e834f1b348528ef510163bc406d84251dde265432a81a71df51b368528ef50d9a12b40ce8ef88d9b429477a92190d9a1ddc772818900c2065c0cd8e511dc23bb403e8275271948660758dde8d9b18fc4058ef10d9a3944220880b1de2036c06391a508191b3631f880b1de2062406d92190d9a10345ed83a71de63bbc040803f015948663bb8ee504ea4862366d2210d9948964ca8eeea443202c21e8ef0901748844055223807e3bba491c417124548868528ef509561ddc7728061032e06740cd8e511dc23be477680eb0a86116a852d0a51ca2114490fc0c700f148660cd8eeca14b036c0638d510d992bc61238af09c87076c11c4deb81d2377e0308e508eef01843bb49198cba08523bbc7771df6069c72847778eee072c0e98ee703aa065c0cd8ee106b63bb41a28919134b3b9c7718ee904b608f44d2480b83323b7a3bbc0d902b5069e0d386cd833222620d3c1a700b203640cc8197033a066c76f8ee11df23bb40a08e431dd63b946f58ddf04f21d3c03e818901b64c5422d87770a6e150c3668ef10c7e202a0d3c4bb212a3be40d38898a12b12e425d84af096a3bc477c8ef51de610dc8e74e4382823bac091889900b603647218ddf81d203ac7748ddf1de9390e0cd8eed04f2067477c874f0976065c770807d031203643209315256e1ddc6f586cd0c7e086467682e506e63b9a6f5c0db018e036483f8ee90dca3bd46a8c44d2145246606d80c701b2195c4b186d919da2462495c00f1dce0ffc31f8cec91b3460c03f8ee68dcf091c15543f585ca084a177c0eb0159069626682208273069409c41e381fa03d20afc4a9073a1192030c0f724323bc41fa86e71df6057c7748f2d0502258c7758d61055a3bdc0f1806105de051476f406180c20c540cc90950032006c89c88d90265078e32b8e431a4e435c356867882bf358477b815f096e12ac77c8ef508a21a720afc0f716063bbc0af8ee507ea3bec87190a51aa2078c4098edf115237aa373c3f51df60a3437390a5243e3b9407b8d6116063bdc7778d51102622a44958ee904d2078c76f8deb85de0b946f5492b851a24aa90fd095003a0a2410a865d0cae3bc41fa8efaa433) (q (ReplayFast.packedGroup 6 0x72406e80b30062473411586830d0a08e69aa8ef2825b02bc06e8113022200c40178cab195208e4772836f1de219ac110812d042d0dbe0878ee1015e08e477282891dda0a0c7738345017e37ac03e80b30912394402c84b90c824adc2b18eeb07120dbc149874f0cc73bd42f1d0731df1158e0888113005e0c048998216891302bc0648966847337ac05f80af01ba043c770807d006208e477c84bb0ac639442448ef10bc618fc220840c8bc712247788deb0192386440d8ee2891337ac3228e1909123b8a2b1c0bf00ba043c770807d016646c48d492491152069c2b18ef10c8a35241d1801505ca0ffc29b81368ac702fc0878ee100fa02cc05780dd022604440188cab195210ec20a880288774e34056863f007e489211cc031047212bc25c8ef50cc63bc211ccdeb1bbe02fc02e810f1dc201f405991b1015e037401881a704723bc43228ed707461084172887f1ded08e62af8221081618fc0f1c415271902fe05780dd0192043c7708113022202cc0188023005202ac0c7818d1df23bb446d806105123bec7288ee5017e3bc476984211dee153c8d340bf995632a405f40af821e3b840898111006232ac65482390bc63bc4057818f1df202fe2af90ad044102be0148023034e08e406f8cc708763bec0f18ee90dca12bc07080af1dda02fc772810f1dc201f42b1869e8cc7157c88e45638bc63bc42b18ef30472043c770807d022202cc018863f230210342a990c1082a265421c84411dee3be47778ef50bba39422f1c43b1df600a401181a70472037c05f8ee5016603840308cc7110a3b4c728456388763bec25a80290046069c11c80df01c202bc77680bf1dca01740878ee100fa044405981030bc63bc42b1812d21820e1477c833f031e44ec65745638bc63bc421d8efb096a00a401181a70472037c07080af1dda02fc772810f1dc202cc0818031044218fc2b18b668bc710ec77d80bf1dca19140148023034e08e406f80e1017e3b9405984b100c2331c4428d591ca1158e02e807d031e0e8c32082e50f622a4221dc111022608e46558ca90c9a1b7211cc0bf1dca198c11c8ee7021e3b8421d8ef1099613142668ef91de63bec0c785b10d0a158c52d443b88763bd405f8ee50cc608e477384a7015e3bb402e810f1dc201f40598103034e178c77d84cf09923be4779818f0c8249243d888a9195e0e3419f92c68bc70724253810f1dc202cc00d8d490c8a1f2c6ed9297031e178c77c839f098e3bca21dc66304723b9c25380cb015e3bb405f8ee5021e3b840598029097e10ec2608ef11df63be4322818f1bb5198e0578eed017e3b940878ee1034e48641898ef51df612fc26084bd1de23be477986450b62018472880e91dd20e4c8fd8ef7084224cc5db84ef15e508e625380bf1dca043c77080b30472063c77c84cf099613040308efb1de23bd47288645110a356211cc4a7017e3b9402e810f1dc201f4059801b0c8249248d893150f6222a48d480a909da3bec11c84c5097a3bc477a86451c9e178e25380cb07f21f3c2f14239821e3b8403e80b3094e02fc772805d0c821ec498a80a909da3bec8d891a90196040c00d802f1de6158c11c833f195e3be426584c11de23bd4322839f1ad60fe42f1ce51082a01d22b1cef31df6129c03e80b300ba4c5405491b1235249243b6868316ca158c2d88ef9099613047788ef50c8a0e7c36483f909b611922b1c4a70062006c2348467073e0e7423c8ef11dde10cc1f344ed894e040c01784cd099e13247788ef91de616c4657839f22dd02be05f8ee500ba043c770807d022202cc081802f06ba063405783130bc61ec42b184a7099a133c26493151de23be477980a90b6232bc1cf834509da11a22b1c0af022604446558ca90c9a1b7405741a5834a1a542b146618abe06922f1c0af0626043c770818d017e3b9402e807d022604440598031195632a432086611df2178c25584a91de23bcc2af8aeb2301178e0188111022602bc0878ee1031a01f405980bf1dca01741898641094e1f1c1ae802f0bc63bc42588ef30dba18fc6ea8ee70d32056a2f1ccab1952178a330ccab195212b425b8ef10bc72bac8f88d3a8627008c01481a701c2486406f84c31de902be0878ee1031a0d7405f8ee5022202cc0818023005200bc0d38efb0626038490c80df1dea12fc26084bd1de23be477986450e9e16c4057887d104245d43fe84ed8d06056c77340afa4323bd42608ef9097a3bcc2d880af0f621da40b185e302f217dc85a43139df6043c770818d017e3b9402e807d01660c4c238864123621da48d486610a6e13b477886450adb45ec1ff44ed8a6e043c770818d0062008c01481a70abe154c77c8ef70e9e1fec66585b11dea3bcc54984ed0ad919860878ee100fa02cc0c680bf1dca01742389315015249243b688a90062198477c86630c8a3bc48c0840f223a3bcc2198ef50b62393477746638e9e0d7405f8ee50222043c059802f034e45d4341815b1dce247c17281368cc311c401889fd1de2462405f8ee50c8a043c770807d0166063417283a288e3044408784bb097212d477c8ef11de643048c04313834e0c4c395872d026d0c4e31f8efb021e3b840c6835d017e3b9402e8113022202cc0178cab19521c3c30e815b1dce07241a2831304561a147798ddb0222043c01880230052069c25384bb095e) (ReplayFast.packedGroup 6 0xbc45c685370a7a0a7477c8ef72432088a0a9c0171de202e4772864500ba3b7c08180230052069c104856301c248646f5816101be3bd477482f105d6130425e8eed1dd63be4779838f10de054a2b1c0171de212e405c8ee50c8a017476f818b00fa016c0599249262a22a494b829d1a92005409483fe891335ac779429d802e3bc425c805d1dbe062c059807d01723b9432283a28413005c77884b901723b94322805d1dbe062c03e80b305ca0e8c0b0c0171de2017476f8103004600a40d380e12432037c77a84c1097a3be45938ef2817300bc0b080b91bd638e477440b982c20824017829d05060a247738eed017214ea14ec1611c7d082600b8ef1004600a40d384b909563bec77a828b0fc9058601781610512084c17e8eeb00ba199c76f416180ba0544487802f02c248646f58ef51dd21afc13e8a7f058a49c20b0c63f1dda194432b8209002e3bc477d84b900ba05444878edf031601f402d80b3020600c400d8023005200bc0d38cab1952492498a917902e64a5c29b85430a7a3be477b848902c23ba43a586bf1c4e3bd416291010632394483087351ad616a46078ef282c3017476f863f1dda195c77d86510412016c00b8ef10972062c059807d249205cc08191790a6e122429e8ef70a863be43b6802f0a763b9c0b0833f04623e0c11d86a90d06471436780171de212e402e8edf031601f402d80b3034e0d8c14e86e5044717cc3008ef482c3005c778805d1dbe01f40c58103016645e429e8ef70a863be402d924902e64a348a2836d0446058229dc0171de2017476f807d0316040c05991790a7a3bdc2a18ef900b649240b9928d228a24dc362822382f20e1c111448983160a0c9088ee71dea484c1b94209802e3bc477d84b900ba3b7c0c5807d00b602cc0818031005e069c17281a51dd237ac1099183251a4c5406e8ee7228a4a5c1a2862326aa3bcc1cf8caf07fe23e477c41e3897e3bd200bc20900ba3b7c092805d1dbe08242b18ee505d63bac1788eed0912005c31f82e50166069c32081e31dd211ce1c7838283c7017476f820905d63bac1788eed0722005c239865f0cca13340598deb091218fc29d8e511bb63b9c02e8edf04120bc4776864105ca00c400d8023005200bc0d38cab19520dec63b8b8f1dc2102c03e81e288e702cc6f58489002e18fc6ed8ee700ba3b7c10482f11dda19041728efb0cc21a7c239807d070e3dea330c0170cb2193c77d820905ca00c400d8023005200bc0d38cab19521b9477a911d171e0e12239cdeb0d3e0a7c00684730fb9190613f82851dd23b9c6f58dda8ac7197400b453b88823f9a244cddf094e005c10482e500ba3b7c018801b004600a401781a7195632a444c8141212a3bac77d86690cca197c77282f11dda0a341c880df06f62e3c8ad43f1895e195477d436f9dda328c773435b80ba3b7c0118029034e249c0808eed26ae0bc477240178062005c206835b088239421adc031002e0d6c206401784120b9402e8edf006200bc06e80cb04363b9417882eb1dda3bac1b78017081d082602e8edf0166040c01883f1094e132c26284bf1df23bcc77a8193010248648bc85370a763bdc104843d081d08261f884cb1df2017476f84a7032612fc77a921901661314779808100b64924454863f0cba082477243f180360fc42448ef50ac64074728456389123bd41f88563198e428a2b1c05d1131122601883f10816158c77c8061091239422b1d21900620fc4206863f0816146429b805d1dbe02cc0818cab1952064c256917900fa36147708ee5022a19aa1adc05d06b512ce259806e8ac3446c259c0050405122602e84718a9a22621f8c05d06df0184728835b887a226211cd127123d069613e802f07e904b626584c51df216c477940bfa2f202e61728216815f0bc4101405d8166040c0188cab1952043c08881131dc201f405780bf025a3bec140828d050e0a2c7748eed1dce3b946f5834500ba02e411c8ef10cc23be40d28ef3195e12cc89d4239815e04b477d828b1dca08e41438ee7071a0b940d38137015e04b477d828b1dca0a1c77381c90166006c1408ee900ba043c770828d1dda0d146f5811106b602fc03e8113020600bc6558ca9134a0dbc0b387b30f621f543208801096e08ec77c81f90ac2229a1b7c01b015e03240968efb05163b941408ee9050e3b9c11c81c9016608148498e5100ba37ac05f810f1dc201f41b7877d251a12c425583f11de63bd488d85ef24450dbe057812d1df60a041468111021e0a1c1ad8ee11dda3b9c1a2801b01920a2c77289a5039202cc8498e5101ba00c401791cd0eca2004115823b0d0607e49aa86250c723bcc777839f08ba106c01f83c6847302bc0968efb05163b9402e810f1dc20a3477682871dce0d140e482811dd237ac05f80dd00fa02cc01887c323e647348d8822b09621a0c11c40b9825a3bec0898111017104b605f80af021e3b8403e8113022202cc6558ca9025a3ba413f827b04fa3bb47738ee506de1f0c238863f123e0b9c7758489215a3bc2244cee500ba069c25c928d24323bd41ca893323f63bda238c36f0f8602bc0968ee904fa3b9413d8ee7039211c46a48ef088e302bc0968ee904fa3b9402e80bf021e3b8403e80b306de11c494692191dea037401888e286df043c77080af025a3ba413f8eed04f63b9c1a2827d1dca)))) (q (q (ReplayFast.packedGroup 6 0x3ba405c805d1dbe02fc77281530166005c778864504161fbc776416d802e3bc405f8ee5001e3be409580230052018459e8e5119623bd2095c0b9017e3b9400b8ef100ba3b7c059812b02da3bec322820b1dda09fc1428ee91dce42dc6ea8ef50f964a5c66b89391de617bc777412b81ba02e405f8ee5001e3be400b8ef100ba3b7c08180ab243237ac77a8ee906b60a0413d812b1df63b9c3d186450d9905b605c80bf1dca017476f80b302060a341438eed1dce06441788b628173003c77c80171de2017476f81a70a6e14f477b80b92432054c77a80dd1c2102e600b8ef100ba3b7c29e8ef70a6e02fc772800f1df2008c01480b903223bb4030860302da394477d81a5167a3bd46588ee917260e4c69b41a581ba336205cc0bf1dca005c778829d1dda02e413f8285051a3ba47738efb00fe07243228d5c817314dc10b80bf1dca0694172829d1dda005c778800f1df2086c05f8ee501723b8402e8edf00b602cc0178ddb0a1a3b9c0e2834f18e631dc771899304760e1c8828ee8843718fc3229200834b14dc0078ef9034a086c77d8209099e477411c429d802e3bc402e8edf0a7a3bdc29b80bf1dca016c05982f104363bec10491b1241247cc11c83f3163a12cc2b18ee2847302cc05f83a31dc9086e0d280bf1dca005c77880b30c8a0e8c10bc00f1df2008c01481a701023bcc263838e834b003c77c81a701ba17d205fc00f1df2005c778805d1dbe069c0d280dd017e14dc29e85ed0c063bda05fc0bf00ba3b7c0d2827d1dd237ac1448eed032202e47708117022a32ac6548e63242902fe0078ef9034a0a0c773807f016609f47748deb00ba3b7c1448eed03220374081802f034e23e405f41a581723b8408b80310036008c014802f195632a410982150ca244020b6c4cf19b10586263909882a7008c01481a701c2486406f84c11de9003e01781531dca05b414483f502a63b940b6828900ba3b7c0c980171de2150c05c8ee1022e04540598103005e32ac65488870f4a4a5c0b0917900fe02040078ee71de60ffc1a7863f1f06086c34d830f0e1d0586017816082db054c772802f1dda05b40d28deb1dd209f40b0c1610c7e08520d2ceed034a005c778810300ba3b7c0b688870f4a4a5c5c581531dca064c2a180b91dc2045402d80b3005e45e48cc800f1dce0ffc141863f0412086c77d8b6f0e9e24720d2c0171de2040c02e8edf02da221c3d292971716054c77281930a86016c05981a522f2466449541a581723b8408b8cab195237ac774827d234218fc0b0416d82a63b940d28ee91bd60b9402e8edf0326005c77885430b9202e47708117005e085c1098dfb2429054e02e8edf02a60bc414e8eec82a7054c77480171de205b477d86450472017476f81930a8602cc08181611b0a45e214ec1531dd2005c778816d1df6191411c805d1dbe069c17282eb08e63baa11cc0171de2017476f810304f609fc7738eed05e208e4443416d82a63ba402e8edf0326005c778854301723b840598103034e0a04189820922f20b941788eed072603f41bd816d03710826018820882a7054c6ef42238d3246ca08cc6450231054e6f5805d1dbe064c00b8ef10a8602cc01881190c8a3bec0a9820980fe02047738ef309921a649aa415380ba3b7c059819302823bac00b8ef10a86040c8bc889905ca0bc47768391112d04665aa917d07fd02e600b8ef100ba3b7c02d80b300fa062c05c8ee502a63ba41118deb0c7e046477c8543096e4c5494b856c823300a40a98ee90412008c0d38deb0a76037c00b8ef1023212ac6634119853a3bb401481531dd2082401181a71bd614ec06f805d02a200c400d864105ca0e1482b81190a322f9a320c07d01723b9402e8edf0316054c7748deb044618fc05983a28ac701dc728429d82a63ba405c8ee500ba3b7c178829c82a7054c77d80230052069c1408313196614ee0a98efb00ba3b7c0c5807d002e3bc402d80b3094e132426784c3262a3bcc77c8ef5252e14ea111c1531df6017476f818b00fa005c778805b01663ba46f58563262a4a5c11184c9099e130c7798ef91dea14ee1cf8543110a0fda111cee900ba3b7c05c8ee504460bc477682e504120544018801b004600a40d3853b00ba3b7c6548cab034e054448781531df63ba4104822305ca02e477282f11dda190477c80290046037c6f5818b016601f402d8563251a451408181a71a660e1434c833f0e31190601480230062006c0178697070a2e3c8f7456380ba3b7c05c8ee504460bc477682e51dd208240a98efb02a2005c77880310036008c01481a7094e12c406f8ef31a661a6429dc38520ae3922111cee90412005c77880230052069c1118ee9053a3bb46f581531df6017476f818b00fa005c77880b3020645e42a184ed91ce3be214ec2091bd6054c77d80b91dca017476f818b00fa005c778805b0166008c01481a7053a4a3422d853b228a38ac29b85431dce3be4276838f97ce037a14ec0171de2008c01481a70447129c2558cc701bd08266f581531df602e4772805d02a2243c76f80171de2069c06e828d050e3bb477382f10a7612dc2558ef91dea17d48c585190edd054e05c8ee500ba3b7c0c580171de202cc32284b902a608247748deb053a0bc43208eec8413054c06e80171de202e4772864500ba3b7c0d3827b04fe3b9c77681c9241a) (q (ReplayFast.packedGroup 6 0x1dd46d68cab19523bec6a48ee503ca3bcc2638ef906d634d477341e5894e3bc404680611ca202e477a841f243236b43ba8efb1a923b9422b822909a102e604684a701ba035c06880611ca2069c655812b0e9612f477d82ab1df23bcc05c803f007a3bbc77184430c7209544448680817308ec02e8ee501723b8c5788ee70d0a1f1205ccd4d1c6e079202ec39f14fe0184728805d07fe203440891cd256e100c05c8edf0282395a201c6bf2306219205cc5c901720c3413c8eec80bb150c02e41e5873e08ec6558d4d038a3ff43e181e5082a47343128681044e22241258ee680bb017476f4313883e3f6a0f1c3931dd9042668a8ede811b078c772863f011a01a477d86451de204245ed83131dea2a6421784bf055202fc5834313811a0c4c200c27b05590c4e04680691df6078c77286451de218fc0848bdb1de601847288ee704723bbc4ca80dd055908e634284d3096a00fc2128f671a7a189433d4109882a078c772808d00d23bec13b81a700ce10e421e84331dea3bbc0848e0f04723b9c77c807f048d08e60d380671c1e3b9c0308e510c7e08e4189918084733bd40d387790bee06fa084c4cb098a3be47798081048d02360f18ee50c7e02344b182ab1df6037413f827b0c8a3b9c77889951dde042433d840d17b6231c1cc8ef304723bd454c80bf0d56128a11cc4b500c2394490c8425178a3952084cee71dda018472884391dea12bc57b8e56811b078c772863f00c2394402c81a70546198c77a92190cc20234778806708663bbc01f82391dce01fc13781c9048e3be426580df010a00b40448ee104423bcc2af84a9073a042476f424788663bbc21e8ef7082a01847288a730bb908e6219806700c2003c0d382471c1e015c200840323b642a2046c661082a078c77282a30cc63bd490c823b0c7e0184728800f034e1914255808d1df63be43338ee71cd6091c7798ee3007a01bc3bd913f0472455a333cef924320184728805900fe09bc0e483931dda065436a92490d062132330c1e31dca0a8c3318ef5047618fc0308e510cf618943308ef10c8a107c77d86651dc6091c83a86d50992231a332c1c5007a3f6c0f2876b0f01198631f867b034e2f6c33084cb0cca133477d46659df21acc5b283931dda1d3c4858a808cc3019c33080de8cc718fc0d3812b1df6191477884bf0d8e10e4330c02d0819078e31f827d19ce33b474681e31dea29fc15582610d5a19ec33c844d21ad078e31f8ced1dce069c3308efb04fa1bb40f18ef100c239441b5808d1df119864b18d270d521b520f1c27d0ada078a103c2070cbf00f48924649a1ba0852320d1f51dbd1506007882c8a7f46a449083f6896712ac20b885c86833bc477284b31dc60d0477d8cb11bbd12ce134805f2432129c065800f034e3c6c77d84c9099e3bcc77c8081073e221429f92490f7646c4454877b23520fdc8fc853905ca3bdc2598afb1ca114fe00781a703263b7c030805d1ca2455c409929711521e0c1fa84b286830a4406e81a7219e320472842d59df6132477984cf1df222141cf80810386017c90c84a7001e069c0ff81cb03a63b8c7738267047a17d492491b105aa1f548d48c8907ee0fe434391f90a8214fc2a186491dbe0d0490245f59e7217260c98195240d15b62b684cd03ab075448c456d81fa069c3764563834e132c2b1827d01fa1bb22b1c56309963ba42b68313044115b62b18ef7085248640198399074e0ebc7778ef3095233b45f88ee71df61b9472a4563887a31fa2abccdd1dc514ee01e80e100dd146607e8ee8893f15c40078899029a444c775447384d2003c0d3920923e6158444c83f585ca04c21f8c3a71bd613a43728ba11df50e3e1348deb00b218fc43d83f10f750d6e3c1857117b646042ab8ef90627157c44c43059dee09b46f58421060a3b4c77243059cfe0c0444c429d8842109c778842f1ddd085e30b85e082db00f41368deb1da601bc772877b00ca1f340d3826d19123b4c77391591dc904ae0958ee9042e05b211cc5370a86075a10bc30f1dee03fc6f584c304720c14773877b0f9a0a74772828b042d0c3e07f84c31aa10c160308e5101fe130c00781a7195632a42b8830f00de226401b803f007a0e2c0998eef1dc60c1417d84430c72379c47f430f884e10847778ef10caa265214ec00f034e452c6ea838d0c7e0b941c58edf05e23bb414683910db21a0c24f423980c2394407f84c3034e021c14391bb01ea22642268d6482db3bac0b68451089a394410dc14d1ded085e0d380650cae456466e86d91dce3b8c3418c8882db134c663816d1dd63bdc104c061029a39420d2c3a7174105b626190a282a70a2c32b86ec8257130c6558ca902020a0409584fd017e04046e8412b95f239442268ef7029a202a05fc4fd0b7a140205cc2e5061a29fc77683872579017600781a71241005e1cf84b5227e0fe43228ee50c7e455c29b805f0f9a020400781a7002e3b9c342805d1dd209f410a81c304560cfc1a280b3a1ca3b8202ec00f034e37ac3dd819103ad005e1cf84b5227e1ddc1fc400f802e3bc40078023896e12ac331400f804600a40d3800f1df204ac0b68efb099e037c66380171de202fc77288850052008c0b68efb001e3be489c8ee900c2394473b863f00ba3b7c059805b017204ac0a98209111a06444738eec82db04ac0078ef902da) (ReplayFast.packedGroup 6 0x16401e823d038e01bc3bd87810f9a1f7c644927b01ae0a641b086b90f75054e04682831dce0a2c77d805d00c239446558ca902a63bc432e86c315262f6c1d98ef30bb61a140b68e7f142a3a0418591f682db3b9c14881d482a7078c0a985ef1de5054e04682831dce0a2c77d868503c605cc06e805d00c239441068ee302a605b2106c1cb00aa18e473f867d0ece07ea0f1c0611ca23bbc20d8173011a0a0c773805d0522078c73f89a91dc5078e0308e511dde106c01f808d05163bec25c82831dce01fc132805d1bd6018472880ad0b92178a0b9c08d05163bec25c828305123bb413280dd019e019402e8deb00c2394431f865b0ca2084410681731de60ab4777803f0736106c5a041739df612e4773807f0522018472884570d0a176c4f68a2108363bbc0b981d59dc6096c11e89b682e737ac0308e5100b2003c6558ca900aa18e41d5817303f607e415d8eeb047627fc1c48367220905ce02a863911260eaa046c065034e023477a91611de607540b98ef083ab023477a8065034e12fc06f802d0cba10e45494173811a3bd4032805d00c239440d381731df213048ac80df1dce04ac77d868503aa10540b68ee319ba2af446541d5898201847288501234622e20b9c08d1dea01740308e51001e069c0f18415084204ac77b8efb03aa09b41cf84b1010237ac0308e5100b2003c0d391b1249246a40b982270fd60ffc76f91f906020c341728eeb1dda0e2495e422784da37ac04080611ca2016498a80a916a61f640d381e584da182c8fd8387053e1ad427c847908c9078e2588081011a3bd402e8deb00c239440958efb04da17d41d280ad0c7e00f42ab41d58b92064c8ff408d80ba023477881d50c7e195c77d826d03471b940d18deb00c239441898037000e00fc01e87cf1dde3b8c409863903961f7c0fc823b0535068e37284ab00c2394420f8deb0ef61e0c89f8771034507560468ef100ba0a440308e51034e3374771803d06261e043ef90e9042a0b5437640d784ce174a046c65d03aa19740d384cd0dd90176774805d01ae3bd40468ee504fa19742b641099dda02e617891fe811b035c77a92191dd20174033808d034e042477581e31c1e02e425384cb098a13347718ef91de63bec0e280811a9a09dc45482270a19078e0848eeb01ae3bd490c8ee900ba019c04680611ca201640d38ee700fe09bc6ea91f31152078c0f280df094e132c9248ef9044f2ee454b8ede83cb3b9c04488c903ca3bca0f1cee700fe48640308e5100b20a0413f8efb1dda4294667410981ae3bd4774805d00ce02340308e51034e042477180b91dce37543e191cd03c6089c779808901be0a0413f8efb1dda12bc57b422782123b8c05c8ee71dd202346ea87c3239a078c06b8ef500ba019c0308e51034e115c2548af71dda09fc06f88c903cb193c32a85db1df61a1446541e38392035c77a8ee900ba018472880dd094e13142668af71de63bec776822707264aca05cc0b91dd1042606b8ef51dd20174033808d034e04243bd914b240635347738efb099a383a084c0611ca200f400781a71fb610a40a081091ded035e77481a700ba12fc0f180d71dc9078e13e865d0dd9035e02e84bf087232a465582a902563bec0d380671c1e3b9c13980bf153211e404681c9055609fc0f28eed090e12447798eef096a1a141ce8465103e208c8f987d50eda247c11583690d9d01760468cab19523bc402e80d702563bec0f18ee506d613f405f82a908020aac23c84b900c2394413d8ee703ca121c2488ef31dde1a1420d846525ea0fe2200c39f07363bcc1568eee86d7110c777839b082a0daa154c4fd017e42320f1c2a901ae04ac77d805d034e019413e86ed1a3e4d5c7078abd18c202140448ee71dc23bcc3428903068a078a154c40301ae017477880611ca20aa477982ad1dde106c778805d01ae0aa477982ad1dde0e6c095836b1df50ab6221848509f90aa677880d702563bec25c805d011a0e7c0a983f9101a473415682a904f608ec77381c9044d0dae25c91491ffa07247718af11dcd054e0308e51082a1084280860b1ded035e02e8ef1011a069c77a80d71de6054c77380871c1e4d5c772840100c63b7c0308e5106d6008413a81e286d706440f141539de202340308e511dea035c7798d6b102622a40a98dd51dc908764028eea82a70dac10e8ef1011a01847288ef501ae3bcc6b5880d1c5601740d380651c7609f468f815326ae176c6308efb010a09cc34287fd1dc200840ae890286d7035c7798ef11dea0dac201d2631dc90dae04680611ca235ac40988a91ba9035e06b8ef484530b94178879081af01740d3808926ae3b9477880611ca2035c77d82811e5a037a06bc27706d502e613d86e680bb3bc406e80b9055a023402e8ee5070e037406b80d1034e0e541c98eeb1dda09d417391b70f8e1f2c95b929704523bec1b58ef50e963be43a7819506e10dae0308e51243230da114c0611ca204ac26484891de901769b187451a4e195c77d93630476023402e8ef50452078a02ec4a701ba035c06881a70e9612f477c805d1de508a613c808d094e01847289219083e08a477c874f032a235c1d241e5995632a43a340b9811a3bc40308e51195632a405c8ef503ca258c2648ef31ad64a5c3c18313007a257c77141e5894e3bc40308e51011a02e477a9219083e))) (q (ReplayFast.packedGroup 6 0x2e605c8eed00c63bc40308e510aa6127c77b40b980ca018c7788191032a1902032c08d1dea01940318ef100ce017400b8ee504d201847288deb001e069c0958ee701723bbc01f8425016602b43bd8081001a452c7798203098a0b946518108817304ac7738087011a3bd403280631de2019c02e80171dca09a40308e511bd601640d383a7017246c40408ef3098a328c06f8eed050e046431f840510f6105426a411980c63bc40408ef3098a265205cc12b1dce021c0468ef500c63bc4033805d034e046405c840d1946037c2058eed050e101205cc11923e6023477a806500c63bc402e80171dca37ac26684c51df63bcc3728081025a103c31f80b90d3e3bb2096c0611ca2016402e8deb00ca005c772826900c63bc42628ef301024a348a284cb1df2334c3ec808d1dea133477d86e5053e0e1c06e812b1dce069c29b815d1dda0e0c5b082e5067e0d3c1018ee1002204b40b3415d80ba005c77282691bd60184728805900ca018c77884c51de6020498a877309963be466987d9011a3bd42668efb0dca0a7c1c3874f0bca17dc69b412b811a3bd403280631de2017400b8ee504d201847288deb00b2069c03f81c91bb633848d8863f0faa1db490480b31dde0e9c08c8bdb1a7610347798efb01ba1a14372829304561b2c1c3836310e23bb208cc0611ca2017400b8ee5011a3bd490480b31dde018c7788415086211ca059c03f084a3f6a046c12b00c63bc425f8067002e3b940d3811903c605cc6518ee7011a207c8f981250719023608c80631de212fc059863f081a0e640468ef31df6069c03381e302e6328c773868500ca304423240b3811a3bcc77d80631de212fc0d380670232078c0b98ca31dce1a1400b8ee50392019402e8269001e37543e191cd1c5608ac19f84fd08f2119c0ae80b283c70234779808100c63bc425f806500ce017400b8ee504d237ac0d381e31bb602e41b741e380ba005c77282691bd60234779808100c2394402c8065262a02a477d8b530fb2018c77884bf087604640d3863f081a0a741cc81e51ded02e6032805d002e3b941348deb001e069c1d182e5017105ce77681950d3a3be208cc06302e502360318ef1011a018c778863f0872046477680631de21354032805d1bd6005c77282690a6e082c76f85531dee156c1d784bf195632a4401815380c2394400781a7029a04c417d8eea8233018c77883af097e019403380611ca2017400b8ee51bd6069c6518ee7087244745ed863f055a37549078eef229600fc3bd911b084e3bdc2a991cf1dbe064c77c408d88722f6a032c0611ca2019444c84a700c63bc40468ef9095a2bd477a408da12a3bec0318ef11e0e1534777808d1dea10dc05ec655165d02360308e51007e02f40318ef100ba005c77284a9084a3f6c779877b071e4602032c0631de2003c0d381330abe3be425684bb02a63bd2031c00f034e018c05e808c80c7003c0d381e305ca47fc08c81e300ca3bb40308e5100ba005c772826900c63bd40ea8deb1ab2069c0c982eb1df23bac8d18db0824b0b9400781a7024a47fa0f1c11900c63bd40308e5100ba37ac00b8ee504d207540958efb1ab2106c77781d7229a3bcc25e82ac83af003c0d38537024e075a08cc00f034e023604689210231075632281528233046425884b71de6075477c411980c63bd402e80171dca09a46f5811902a507560318ef50982018472881d5082a106c8d188e909f507560318ef500ba005c772826900c239446f58ed302a502360318ef5011a054e0958efa811b0184728805d002e3b9476f80631dea09a46f58ed30972046420a84210a863bdc77c86012111018e1f7805d002e3b9413480611ca237ac0d38cb10682107c2558efb1ab218fc0468ee7010e0a1c06f80631dbe054c44e81a380b246c4056888d23e60014094820282a706440d18eec811b005c77280611ca2017413484ab1bd6107c6ac863f19623bec1f78341001e07240468eed051a054c0d18edf12ea02140448ee11de6063c1cf8ef925421b7c23986830fa2207c115815d08d1068e0c984ec82a7005c77281c900fe12ac0308e51083e01741348deb00b2003c0d391b1111a47cc29b82030252075a046c0171dca072403f84ab00c2394420f805d04d237ac02c800f034e02348d8888d23e614dc1148202811b12ac0308e51083e017400b8ee504d2003c0d381911dbe019410187cb22961dec88d8007026614dc552406583223b7c00b8ee505ca0b9c10e401780ba0234132828b1df6005c77a81531de2019431f81a280cb0184728805d1bd60234132828b1df60a0c77382891dda005c77a81531de2107c0b68ee300ca01fc1068e7f1dde00fc0308e51083e12bc6f581d482a7019400b8ef5011a0a0c773828b1df603740308e5122be19747778bdb04723bca032c08d05163bec02e80171dea0a0c773807f05123bb413280cf1bd60184728841502da3b8c03281531de1019620a84af1bd6018472881a30c7e39fc03281d5862602b43c0912b0fbe3212032ce7f039601940308e51001e00dc01f80351dde0f2c22381fb060a43620a9c0611ca2197412385631df1005e046805d02a610541418ee700fe0a24776828b1df609946f580611ca210e42218ef11dde12e41cd803f00de02b43bd8195227e005c77c83f71de6181429b816082e710e4778416d80fe) (q (ReplayFast.packedGroup 6 0x79484d8c4b077e07fc0f1848283ff184441387bd1201079626c8a5f08ba172c346905c83a7075c0e985c10b7615c462a8be5188231942d08595179a30ac26c85cb0a1617f442c885b108e1efc2db90cb02a2056459c8b77212e06f20f1c4db18b1075e39885bb20dd07560f781ce83a716ec4c6875f1339073e3a290ef170e0b820e4c6f10df642320d6c02f003607e20d3cfb1209d068e357826282e705cc08e811f12d505ce4c1811b1581058671781610b16163c5f541679336046c57141619c5e306c717858717d905760ae8f2f1f42051c747415d82ba39e40a08f5882bb04f409d8eb682a7172c616412d98661f8c622412b85824202008c88f002204ac79381491d0904ae0a1813f1cdd049685a85f282331bfc386831882171c4c6c640f39f923b7409d8f6e818b2db42128ece8173187430b8676815f1c4439490d721720c641cb8e3b17f2067a054c07b04ce08fc881408d824235dc292406b87a646b2032c6ad0bc1018e10f91c080c306a42f9405d83da0b82011c73b1565005e35784a0802b1c2c37e831680232d7c0a2814d1791003e25681950f7500361469162801703cc02880a520d2497a003c4ad01ce11f42d881630f6a1ec4054878b08c6001c04940058daa1b7426485e68003000400b80fd21c63ba2000c00100ba12b477c80231de200540308e5108e2326a000c0051dca000400a8edf002e03240308e51034e050477582fd22d20e441bd8b73066d001600a8edf000a3b8c0e2800b0ef6452c10182eb1dd6000400b80e100c2394402c81250f760e44006400b800a3b8c0e280611ca200f400080151dbe005c07080cb195632a40378899028210547758cc701fa02cc1898ee91dde3bc40058b4f074e265429b85490c7e200c6ae8cc11b09001600b80c500c239440078cc700221dec0598eef000a1f2c8f988a9252e018c03f80811dce2b2c779406380c2394400b80151dbe331c0598eef1132038402c91b1152e075c77c8f071de2107c4458312800b005c00a8edf00c2394466380110ef602cc7778055000a00040a08eeb0722226410182e5112d00160308e5101663bbc00b80c50186003c0e18005006a0c4c1d38ef0802300040308e51002a3b7c0a08eeb0722005c0708059001e32ac654914b001a1eec092818b04060e3477081c31dce32fc6398183049e1d1a006c07f00fa00347738ee11c12080a005c017002a3b7c66381931df20184728842508523bbc7838ef68003005c28c801701c201847288059002a3b7c7768191001646c48f98b8b0f761dec06580631dde000477282f107461584057805d0c7e01ac008831312363bc429b88788003000400a8edf1dda06440308e5100b2005c070800b0f761dec0318eef01923c0c0328ee280c7005c0308e510166331a005c001002a3b7c776800b1dca0bc4459400b91b2000677680011dca018c0468eef001e01fc77381d301023bcc00b80c51e1e3b8c00582e5002a3b7c06580611ca22264032877b0f3a246c29b8b4f1de2221c77c860302c1019600b80cb00c90236031807f1dce005c66380b9227e074c00b80c919da246404640b980c239443bd80b280c7005476f8191002e03840308e5100b21eec3bd805d00c602cc777408d9de218fc2594063802a3b7c0c880611ca2016400b80e10f761dec06580c50186003c6558ca902823bac17c830300c63b8c032ce4122be3bc2031c1cb0755000617280151dbe3bb40c8801701c2032c0308e511132331c07e8ee900c601947778b4f1de2107c0d18001001a2a3488d4065807e02cc21280ad0ef600348a5820280c7005c00a8edf03fe3bb4070800f034e14dc397845b063e3b8416090e4802b005c07e8541002a3bc42a98ef700c23944031842900bb017477a40638a820054778855f1df2154c77b80611ca23ba40318ee5002e0384239882f00ba3bd425685f909c613a41f8833b0dca3bbc7798efb016619541ad405d81fe005a00acee900c63b9413485410a6e01943bd913f2296017404681d5040a00541fd408d8a8214dc032877b227e017477480631dca09a48a5800f034e3bd425583f7002a0fd4101405d80ca1dec0318ee50a8214dc0308e51083e108477a8ef703aa153c02e8ef880cb003c0d3813100c2394477480631dca150429b801701c20314061800f195632a4172872f00ca3be42ac854f1dee108429d806f1dc600fc0a981cf07563bba032c26900c2394400b84b7198e22141898561000e2a943e540639dd2150429b801701c201847288059001e069c098830d06023bb4775826b00c63bc4032877b222e3be425b85c9198e22144468001062501960318ef11dd2069c0078131061615043978537195632a4032863f0ca2017438785591df101963fa80611ca2069c007813106023bac1868eed071209ac172801701c2032402c8cdd1dc6082477b92a11df212dc2e4918519a60dc47738ef30e9e39ac77d406380c239440d3800f02620c0477585410aa6086a02ec4b7227e005c0308e5107fa107c6634017801e069c0318ef100ca005c2658ef903263b7c05c8132802f01940468ef500c63bc403380171dca01740308e51034e046476f81910316064c7768ee11df2328c04288db1dce3bec37281251132042c30181ac823302e42a04109874e102a05cc06500c63bc40308e5101723b7c0c984711df1) (ReplayFast.packedGroup 6 0x9723fec1211a0d1fee0f586968fef1abc574430b86162de21bbc0d906ee3c923f9c3bd17c51fae67687ea8e970f443a547ef819602822c7c21f2021162e2c5858f17ed0a6e3ac829a8cc31ab433047eb842a09f412e47e5845228623a5c61507c21d2a27fc0ff09fd1f56847825e8fa704cc18c47d18066007c0fc45118a2215ba3e6d17f22c91f1e15c832f06311f1617f831a8f87031c87f47bf821a02c23a5c7150d2e1d2a17fc2b905fe0b7a3dec25d0f3a097a3dac2c5221d1da628b87688f671424553923e8f53066c87981ba8b9b0dc42e685d917591e962de868c8da71b4436980de8f471a2c58f479d80a207ea3c8c1db046d1e2e55488028ef3461c2af41ad835a1f4a17cc57d05f113ce0ac84f28eef142c6cc45138a6617f428a851303da079c01a4775833204da23fcfc31f6e11ec7df42298452093c0a0847f0eea11f423d8f128eeb408c2408f14849f093c6e4847b0902397a23fcf17206e11fc8124773a20e061a3b7ca230eb228923b5c2db0bb911ce384870d08e506b60b881ad16e5157e466855e83ab23340ea41d7919a075a30fc8cd0c3d1da64668b28839f23340e741e3919a078a3b2c8cd22c10eae46683aa801b23340064597919a165a3adc8cd1c391d2e46691008e37233468f4719919a4502377c8cd22711b9e466900a8dbf233487b46dd919a43ba36cc8cd21911b3e46689f28d9b233482f46cb919a23f2363c8cd17251b164668c968d8723345a846b9919a2cf2359c8cd20d51a7e466906c81bf233406f469b919a419201ac8cd00691a5e46690608d2b21cc436468d8d5e33ea345c4d50cd9080e10f82028d0f1d7c5d6467d8d5e22222fdc61d0bf519de2e28b20848b3414122886889af044488942ef89ae0bba335c2fd230519a687d8132849f093c72e466789be0572331c41b2009191e30986468cc307bc13146458d561912324c6a70c8b16f467d45fd8bfa0b82320c2e10e1a46f2300c60105c1185e2d190d68c031c347324081810201f47ba45fd8e1a14ca2fac6ad156517be35690548bcf46f42f2c70d05bd178e39285ae86a31c3c1a8919a8bbb015458045d78bae179c143919a8ba70a1420245c981ba0e122dbc5c30a69164623e87c88ad315a44e644eb927e13ac5674293895e0a4a122c7a90489131e2639110825704ac83f456d819a26041c043fd89720ff22b1c59d0ac316ec29a455fa0c214ca2abc39b0aad156635a8a808aaf017c25c91aa86e706341b983450fee45140b242299a5208a478284811f79151e25786e509d1151624b8b4c827b1514757813d1ce1151609d81411ea515067948f9b028e3a1a29dc06f073200ec0004519991a3142286c4c91f0d0f2e1e58b4515f913ee20f8e7689db031c06d850089d72b642ec8ac889a317342e58bb2899b2cec4ec44c593621d6c4dd44b59e8e3d343728f488963267c3a9899a894312bc42b449f96fa0002244cc0d0b0e316a243c489090e0572244d25b05c5121e16f82bf21b20e2a242c07f04ce46c2080c1010a01120e0ef88f688e708e433644718032467a234ce7102863ca2233c96f130e046c562445b8da62c7a21dc11905120d7a10dc0e90435062e0c6818b1f5510de8ef8427823a046c56142f18e160bc220ecc570b0e302220cc419141909d6509832713a909c613a82711fc90b5e292899105ad106619389ce880b1c0437c87070e1a390a201c1110271100608a817486c7137c26d8bd8868f06541b142a985520d1a0e9c5c303a50ffe38a8c7487eb12bc2754003831a000a19dc5bb067507262de81c887e31ce40f243cb8956248a1d2c4cb242d02c68a180b087471704496439d8e7225f21ccc03923690e3e2649154871b14e48ae43899ee21a02162c2c521f90b2625782c887071c947cf437f8e362b82195c32b11c90c0e1818ba686f70e9c1d8853286e32eac5dd85d117690dbe0788b4c8017094c005436b80a60ea424583e686cf03946e6436384f24af21b0c2870d322d5a1afc6ff1ce90d6e0ca874f11bd03160628b6d0842107420c8ec4818b03141ad842708463b321add04908523b02062c0c520950d4e6d7902e868f034c35790cc824b067409243419e3e15aa19dc59f0a5d0cde2cf81330226399218fc6af0c5503160629052861731140ac899c860b203c09843038b2216042c58b9e848f091c7808efe85f703f40df42f98252082210cc21905120d4a16bc2b505ad0b6661e82d885e30c6418d82890c910b5631a867a85630cd4156c2dd0e0216ba154c6a72199085e3528216853f0fbc2b5429d97362e941df8bd285371d44542428b8eb209fe3a98a8684e71cc4837426f889a13e2033c06713b9093e762847d1d8508a66948fb2844f089c1148a2e848f022c7808f7904863e2a11ccaa9081508ae06489608453286c11383bd143d089e7308a1a814f03c4053421da6aa127210dc34506bd084618984ab1b39035610f80d4841b12fc2b342038d161fcc1a341e58d5222220f1c2b919262b920ebcb5b03de01920e9c1d7150e074c2dd8595183a1d7c61641d38b8228dc2dd81d320de168451341d383a616ec2b881e303ca080a105c2bf0269082608d8323029e151c476420386fe30d20f2c1e50b9629aa0ffc2b10ddd079628588a51092211c3df88590a8a313c26c85fc83c7074c2e085bb082a14dc2b885ab0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc13f43e18722004a1e6c3d107c218e4158435386a6224c6dc8eb6856f0f342a342b1865e1b645b9834884ff09fc54141fd80e60b8a0a9c6ab15d101de19a8885066a0adc15880770b5e1c9436a9041178a163a03bc2b70616049403b8686824b1b6c0fe81ba80ef0adc19a852d00ee11b4392912f0e2e054c1cb90b5024a03f40dd80d9033203543e385c908e6421c72184d516d217341b8897b17822c342798b488a5b0cd436a858f178a1a1c19a852d072e42d409280fd0822410c0dd90350332150c7d3452d86d214b22c7cbbd179e2ebc5e3888a8a5b0cd442c8fa7216a049482184110a8640d2185c88f17790ade19a859f1bde21ca158c3350e2e0adc15885af0dfe14b484242b7866a1c5c185858f0e4a01dc236864702a60e5c85a80fd020206ec0fe819901aa1f1c2e48473210e2d3c71182b68c8f0cd42c7872500ee11b4897871702a60e5c85a812501fa04040dd80cd01b207f40cc80d505561f1c2e48473210e390c26a8b4f16d2388c289848703a617641b145c9a4fe0b8a2c7c3350b920e5c07e81bb01b2163c15545c9866a44bc1bbc3690f510c2e0a98335072e42d409280fd020206ec03c81fd032e39cc0968fd51d7640f4185841f084a40cc5a78f1082a70cd489791670f5104b60a9812c835b0cd43e687a909c20ddc0d6458f80ba19ea1b4c33522ca0ae4394837919ba1f1215bc48709b6137c5ea428b89b6137c58740d58e160b7a03fc07f0ae2221c181407f912e01fc14580d482eb06bc09b414f8b92409a06ac897150601fe06a814f1f220cd48979167029e035415b833522ce21640a780d506d219bc39285af00ee163c283846d02523a1403f87a50ea62e748618bc280ff016419a85af22ce17dc38b82df0e1a0afc0db81af0c0e182c301879102ea22247d08fa51f1a3dcc35884ad01d6063c03f847909c620ac3dd826504ce0e141558c3f107d163e3a98ba886d303540a7833522ce216436a8bc51f4e0adc0948f90856f1d4c58640d5866a44bc06a42038c0e33ea06ac14f01aa080c33782b70ea6307c34a898a856f141c6858753131d080e0a780d5066a459c42c86d50cf619046b7912f046e06dc03c846d0c8a0adc4f1820306ba0e5c15580dd127a294c35b8369207e136c5a542b7856e04a4323897112ba21542c742b7856e21547d340d5866a459c42c80d50e4a1ad42d7479393c204a451c46b590b2180c51c86b502521d4c58d46b59f4a29242ec8a3a81ab19ec35a8d6f225e2fbc09480d48d6b1b5444c8b831f4d0ade697811d213d080e4fb82b7149e080c4d646479a5e20e43c9864713d51a5608e87a081ab2c5c5778a890c8e1a5406a42038c261ad4101414f829e29423d0c3c1211624220a7c95922ce2914697811d107a1e840a7407780ee0b8a44cc6d517d23e9a0a7c14f025227ba44bc897066a2a0c19a875f14d1225e83785a510f122565e38bce90ab1ad48df47e380aa2152096cc1918b2176409641538fc6054c09648939b4a105c758488f8eaa2f3a446c75518b921ee06e8b8890e348a4438887b0fe1222e2e88125208521ee19a887b110b15c443c487b866a166c339887b110a435c42c86d51f46410444586bb167204a4615488b966204a4610487b866a166c2d085a322ce21ec6288997166e309c6028c630ba2343243dc5a310f5172675c841b2061160e2e485008aeb0f042c1857490e348a4438888b179616242bf858d180e30a43488c52911715c4443c33510f121c691488710fe121f602e868090e321f44384885866a435c67a8859166e3624613487190e231443aa8c6290ff42d47e6452d8c7214b403984f9108921f6438887b8ebe40e2438c33510e221e62d7870105bd21ce19a85af0e4a1bfc2dd8c3905aa33ea438ca7d0b3e290c19a82df05761d4c4cc8b770a423102130c08701060982313c1ef0d5e0b84313870b158d189e0f788f505c21b643858f948bfb3f742fe83e10db10756308862715a61cda02ec1d511ea07bc02e8b751fba0f8436f48278ac6209c0f3860090df1aac6e045478a8e0b7a436c0d316b121a609489ac90cb101c2d6897290bb16b4402482d8bce30541e886e68dbb098480f82628bbb0b8c2ee85e6880b101412e41d7823a047c4b24169826a04dc088816880bb23440eb80650e1601722a3c70d105903b607685468c931b74157cc15055d174e39c864888070c8c48b434b8696174a184c3090805012e02591b880e31cf4131807104c1012e00d81a10e7e1cec0258772815f0ccc05746e380b21b8a054c0e50151078e38b81e282db099c0b644a184da1282108c41f0421001e0c7800690b744548ca427784ee3b4a0abc19102ad075647a81d483af23d40eb46478e3e191a373c6e705c5216689e81348dbb305436e48578dfe11ca423c72b0e16211c36f48499f563df47cb8f851d2209ac0e288491999213638587010e1a0ee499a866c909338dc102409b8136015a1b3c07b06cd018e0318b188adb033c2b64847880e19b2405c031080e202a416d0790dbd209e1ec88238d2e1e523fdc1fd26be42f2320c1eb1001018e6028c0b1546018c5ae42af8c8246f40f987fa84a7094c1574821826a1454732481b8686463a409c957136e023c51941ad89c20aec0d6480b8a2e25ca402c70d057e25ca401c6df05bd0d6e25d835a90030af417047d58faa) (q (ReplayFast.packedGroup 6 0x4341cb819b0e8a0a5206ac2a303ce07b4044869709aa459c16f8e230d7e213423a407783de004403b8e05029901de0f7814d00ee084c0bb86af00221cf40f681ef230e079c238869703c605d41f383a701aa16ac092908682ef004438b8177223e30ea109c07703de00441098745072e066c14a83091d4a1a02184ce0500210c0e2f28532852b06ec0618512842701dc0f380110e2e084c2dd8c3b072e18ac382914701e2448461c87d50c16126a109c07702ef079c086414d8bc61a02086c3970ece42d40cd86c304be44bc89040f38bca14c203bc25503de004434087250b5e01dc295836905bd01de92f801104aa0a940f786810e4a16bc2cf814d093a3dfc15181e70bd6459c1098859021a2224897812503a60e4c114815d00fe01dc0bb80f305d20a5435b8b1282ef04b41b184df19ed01de03b8870829b13e428085c10946034415b40b981723fd40a18f80817305340a08f8480ff2c245ce8b431f822e745cb85d917290046008807f00e607f444d8335042e1a02008c309060616a4008916500fe1ce438b82cd0d0219fc05c86a5042e18fc0bb82e316e60e441ca82e10e1a1c0415f813506e2175c2fd8ba30cae0e3c1d643718c4e0dbc330430980220cd41714307a10e0c1c35f8396850b0a6c13f41459fde107c7f94117800a18f2008c01100fe1ce438b81170c7218dc0a283350cfe16a40bb912d032e0dc4342417789aa19545b24145a25e004208bc01120b21a02089cec91c423b42050c0fd2269004603f873901421a0433f81eb03de18e431b85a900220b6c1c8830319f6044c11880c901ba116c05f84d50d09044e31c81f303d6245439c86830e2e231c8a981450da2195c32686b30226045c0bb91110ba60c240a3904720123f5c7e28807202500460508010828b1ce44639153076a1932050c40500fe1c5c19a83970336028486b85af0dfa1c9443d8385210a220c14286370c7902862028335072e1c5c0a281ef03e618dc0504145880a0cd41cb807f0cf6169430381b707e20512202c07f072a03f44c984050d0219ec3928695098a16ba202c1ef080913161c980fd0e721c5c2d287330c0e1f1c3a383f124fe1a944b1867b0c3a421c26a85da880b258c8a943ad9e16212443489a286e3182441d421da16a08742e343698e0e222218fca630eaa29ea18ccf0b098909ce31c827284833f6478682411fc90b9e17582e7044e3ea203fcdf700fd0c5e33184d081630374065887b1a5501fe03f80b10fe10c2643f8317018a00c42e640b1910e16a419a82e3016216a419a85a50e2e0c240f9863706320e5c0db925f055603741b443198e2e0e4c05043098b520cd4058873322ce05d42d282df0cf61c2c15e81f9003e0c241cb81b70556258c06e838286130aec38587070e1a16a438b8371061102c60f685a9066a35bc2d287170e6619ec0588175080a0c641f183e90fc616f418f83ad06e219b2202c5a9066a169438b83970c0e095488f8746863316a419a912f0b520cd403f8d6f0e6619ec05886950b4a1c5c303860b05be1c1c3d2887b104a33141148a32852b08a458840b18d2a0ae40588839063109ce28783e882eb49fc878839680ff37dc03f406580ca1ab414a874680ff05d45b9807f0e620c0c3e28f7f0b520024139864502ea19fc30a8641080a08dc39883030b520e540538f0b1569101603286ad06de44da14ad13700a6125c2a280a3152a032420241758f8a0cbc03f8f7f0e6219fc30a86410b520c0c004871705b618e431b81ef04e605d41c88609035e0a5473984f50e1e1964342c0c50edd0a5639883030b5208dc48980c509aa195414a86848f9b196411c427384e601fa3b3c0c90ecd1f1603f8731002316a434a80108ecf03640dd4695a1b22162346c4bf02010c5e85a887f08160312058c2b90e5a0c5c15c872d0f8901fe03f832105c601cc058468b81fa1a1e97e81ba8b9b196455490a9047102c6058807f064216a48b38859002102c603f832103fa02c403f832105c5134634a8ea286e30a3490e4309a39620fa0a3c5cd06e213445e040b180fe0c8405887250cde16bc2d2868b072e06dc0d78145028e0a348978767070905163e682df0e160aec0a2414780fe0c8405887250d160e5c2d785a50cde44bc16f876710f61c1c184834b0f4a1a346628687028e05047998cad1e4520fe43d83829073459c878468b80fe0c8405887250b5e1694345828101fa181c99a8963021a095467d468ba4be0c8439285af0b4a19bc07e860b0c0e447c67d825505560b7c358827d0e161dac345849c8b732ea45e18b9d0b722eea3d0c30b0ea61d7c5e046db918a341234ace9f082e3a82343c2270d0d1a361f1868d092e470a0a2d0f1160234b400f887b001a0e0a058c07f06421c5c33d863903de18dc0f9814524be0e4c07e89630556036406e81bb08220da463785af10b21bec30480b086d3182c3038747168e004a0a2c321225e1c5c1cb836922e602842d786fb0daa1ea443d8609082202c60628695016205340a08fc681633b6c0a28e92814316940db8607014202c43a346638cc6109420f90028cc7198c80346b594461d4c51346859d563b6c3428ed48d2b2f1444a46879d523b2c3428ec28c8f0504744858f884a106c7dc454780aa0b8a296c7a9072d0d261978981069111ce2dd86370a661c1467d407780fe) (ReplayFast.packedGroup 6 0x20c4c08d2d238604b2033c1eb034200d4001868d03de0b8c16f925f057e019c24e83af03fb1acc34041ef8032020c04489811a5a127447a884e82034d9408041eb8cfe068400182df00221cac42e412d930204b469641a1806a00445b88680825b1abc46a4035a2ce000c00880350d4204b402e81a1002233d435084f90e2e19bc03284070caa0f8c15d87a9072e497c4c9868b23ae095410e888883cb1cc427c8227033a41140d38fe3065a4012096c0350006017409683970ece066c8978384829b1d7c4f3412d80221a840968255029904b600886a1025a068633d8637029b171c444412d82ea1c9c16f870b025a19b202ec00305c500d633f805d0006004439582e305be1c3415f82bd0069017602e867e812f4d943e8840c80bb000c04b85c905be0b8c008868100ba07cc680812d108d025e33f800305be0b8c04b82bf057a1c343808035800600442d689730d02101c6b781f3042600d204bc00305c601dc109867f00060b7c15f82e300221a040f986b3072e05d41c5814c80ef07bc34040678a8e019a02bd13d0261000e00181b500ee015c00183350022025c2d68b711121025e04b8931001101de02b86fb0e721c14197801100ee0f8202bc057000637140f24057872a015a085c4c109f9015e001871703ca015c08586351f31042e02b81e50c72015c0f28003066a0cbc0088649218a16b41708701100a0e9c1c591512216004419a800303ca19242d6832f00ae0b848628701100a0e2c8a881ab081217c202bc003036a07941a4833500221c5c02b82db0215015e0f28003055e0cd42d68349065e004438b821716e60b8433f870d0e020afc15e8bff100a1e4432e8409080e391c01a805707220a3c0d586c280070e540014077965600c423a40658c9e1572001c00300ca0cd4197801103ca07cc0f786390c6e01dc38287390df61cfc1c880132176068401891190fde3c720d0c38b12e6194c700400380ca07f40db908f072207940f780770e761ce40d0844508c2116421f8455226205ec001845e80ef01940f281eb03e6004416d8349066a1c5c33f861500ed042e0f981eb0c66042a0fec06505b60d2419a80110e2e07940f981eb0c6607f42d689310012042a0fec06503ca07cc31c863303d60b6c1a483350022157c39f83ff0cfd042e33f8077970a1da401a406580ee07940328adf0c8901960f2807706920cd419780110e2e042c2c988010cfe1cac30a82e116e61c3438382bf0406019411b8391036e06bc1c586530caa197420481fc84071a94101410b83ca01dc1a48335065e004433f872b10020b845b98707057e201432a865d080e10241c881b7035e0e2c06f9151051e17fc8b6810b16ca08da106c69d041a13f20fec28f01bd01de1a4833500ee079443783cf07be1b620e7c03107d101de19a834900ee16b40f281cf0bf9079619a8680833b067426c84df1469067653384db145905363808847080e39a4288407785c20af415f8b73066a0cbc0088077126205343b390b5071645440ce86c30cc208c418c414d92620f8c1c582271d8e3d8c09d8fb680ef0b843868349066a14bc0e78680802300440a68077066a07940fe81b50b4907f660a82b70bcd079600881b5002201dc19a814d0b4a170c2f382e3105a44bc16f91870e0e33ec0d888290ee50536443807681e73f0c65b8e9080ef00440da906e802301dc008833501e607ac34040f380ee0044019801d0561004603b801101e60cd41e6868081e701dc19a801106921a040798dc10e8a17f2079c07706920cd4008868103e611cc34b85ab0a6101de0fe807705c501fe26a8b2f16c901de8b380770e72004403f86390d0219ec2f1828b0a56079203fc01100ee1ce403f86810d4a2dac2d580f280ff004407980770022459c03f828b0cf61ce435288890b7642d420891d509f205d442c8571225e0534243835314460a5426e8a1c852b2c245cc8b4312ee2e542798b96829b13e40a6815d1432287426e8a22829b053418b82eb13ce277c26c815c851705d430e85e30cde44bc2cf87d1216a0e0c3d48397025b03f44b1407f8022459c42c80770e721a0c38b823b0d5207bc0f68c3b0d0219ec8ea88890c3a22d439285e3225e05d429388030e1e10043d18655077238cc03f884101e21f5203fc5eb09f2497c03f848706a6051c8148ff71d76403c78c8fd51eba00fc075817b108501fe27c812d0616121c3d481470bd601fc17484dd161504b62f5814d062e191c1758113025a0a2c0ae407780ee0b8a0d6c7170b92472c1cb4145828a3a720a6ce890b1e0532086c639155501de0088077021a06b402a85bb22ce0b7c10987070dbe0adc67d83d10d61084e4c08d2c83c743b46738396835b004408685bb0605043608682e2829b37fc745412580aa0f9a086c125021a19fa092c879002201dc38b812503e60534295863b07a218ac8b38d2d10050536092810d002201dc2d590b508223f340a641779302228a0a6c1f303d642d431b8633225e05341bb8396829b497c68088030d2e0ee48b58cc4824b19ec086c10d024a18e40a64125821a03cc008410d80ee16ac337810d035a0e5a086c68b00ef01dc17140d58cfa1a0203bc07703de19ea03bc01100ee03540f681e70112200c1d486971872167c43e40d580ee00440f6808910060ea406a801103ce07b404488030752))) (q (ReplayFast.packedGroup 6 0x6b416bc2750ea60c620d6c2d106421ca42d7859f0ae202bc0d68a4514ba25642908a00835b0d6c3a981ac834f0c8439485af0b3e168c68d81a7036a0b5a0d3c3210e5216bc2cf85a31a36069c16bc275065e1d4c3b08b7b05c20c2a0d3c7290b5e168c2cf85711a3602bc171830913aa291450081a702e60b5a171c753099a0b8a1adc75314910d46505832713950cbe19789c686270c4c507432f864e281a057c73b015d0cb64e4832714110c668338a16862f281419389c285a303641684313864e2742185c57514110c264dc81df13a90c1e3af875515090c0e3aa875314cd0a9e153821485ff2564179c75312b508a6000849f04863d1a0f6c1ed02d508561cb816b26ca4d5a06cc75f0ea629aa006c739015e085400680d9045108563b3821482833ccc0a08e7c84530de40b5414795aa047c83840af85820dd4057909681830c840a38647045225a454f80c115390bc63aa895082d7418c0b542eb8b3e435a174c7290e220b9e384870d0f69026e1ee809a85c7289c524857514a50b8631289a685b7119c3a98172834f069c51142d1855e2a1207dc0fb09490b3689482bd8642436215dc2b9005203342b687d282330e0408c42b7a0f6439204cc0fb013100ce019901485630f4c2b142af8eaa299a14ec5d90b690a561e1852285170acc4c442738aee29220bbc7510eb205da12ad22d06a1094e13c835a849f0bfc8b94247895613ea0b6c0e902d9002e28e800a846f1f643fa836c843b1aa445a91c50e31084e2d38dec84070acc15a89da83fb1c5439c86a9187507e620186d705a107ce3ac817283df1c2438182f0802b17843f5801483db066418a41eb86ea44820f2c75313b100463ac801082430484553917081f303e413141d19782136c5f041a180061d720cec08f1df905de2c08c2c82eb0924179825e822f1c8c08b413d8ce2000a096c6110c2629b208bc8531f5904063088736817f00f418940a1893e3cda04bc3c31ffe42c203bc247027625a202ec13d0a81014606e907c806b1ce420940119816161462c400d8462045a001cdf722ce00d40da8003223e000c0288d6f00a200d40068087010600448e18ab68023000c0088681006a014438b8abf09f21a8c1f1800d1276018c06180cd01a2033c38d8cf50ae20e1c166839300ba07740d0807707de05d4477892f126a137c05f40778186033406880cf0e36022404183e306a60c5c32382e7049e23aa031c089010608a4488405d87c615c40f2400d806a004434086a300a21c5c55f83e300061c9c02b80330062007c28b867b0c3e101c1839019099206ac0d8800d0e320e5a02bc2e303da200a028c0510426000c3738619003e00c4008869f0e2e015c15d87690e1e1c9c33f405780a2084c01a80030dce186400f80110d3e1c5c02e87270cde371438784f900c60e5c0d581b100ae0294171863910f604045ed87e5033a0572031c03500a2371427c800304261b9c30c801f105a4d9417186370c72094c0d580570142331403b8f890fca1d7c0314077845228b2031ca5d148a147c51a405d842600d400180510dce004434f882d0cfe00c4395886480a3000c16f8097057a0aec38587010e1a017410980350006004438b86810cf633d41cb8571035606c402b885b23a2160c43d800d108e0c1c2a383ef05c6077402881770f4201dc096875f034e18b442f886723fa1e643cd842b00c610b20d3c3c1148901de53089fb00ee127422b81a703d60f0431681d110be219c3c3879908561b943448a6483d72fd40f78bfa834f2fdc6288aad043e0fb20bbc01f0c4505d60bb817480ef01dc0bac62d17be069a096c66703d50406380870d0be215ba04bc03500221a8c837405d80060b7c02e812d03ba000c00882bd03f204043b5805103e6127404b876f19ea15c42dc87551439025e09681010ed60af40fc8051093a49fc385817507de077400180110d0233d42b885530342069c40b88610c5a025c3af81ea83e7017493f870b057605d43e889931c8e327a0f7c6b70db507ae4468c4883a318b442f886723fa1e643cd842b085a018c26f81d114ca0fb443a89fb043e2ac2031c0631a6214920e8c86d154209145fa41a7833a10aa0d0c17703421d7c3f98bfc83432fcc1de8bdc82ef0a74333807682eb00d4340867b210e06c44b1412d806a000c2ee40bfa00a3ed417581a6812f12741148bdc80ef0efc1e08bd0806b459c01a80030022346c02e807700ba00d400180111a36084c04b8397036e06bc02b912f05be1c34380870b0ca605d443d800d017e21ec0ba87d1081a06dc68d887b001a420a04bc21300060b7c38587010e1a017401a801124fe346c07e81af0556015c1408653012e02fe0f988470cfd025e841809680cf346c33f40358006447c8b380030022019c35081a11ade00d42a3827305c500d60018067034200446b780bf02ee1a7c01a86ab0e4e1c5c6b98633025a1c3a0d0c67b017f000c16f803500ce000c0d080bf03da01720d6ca0314be14844ad40bf80221c9c38681ad03421abc33786a103a200b41f480be83a30aec15f870d0e4e1b7c423840703a242d499787fb05460e5a0e8c2e308d6074429641a185be04b615d868b0a5902fe04180bf11a9019e8b38066817f022406180d1017e1272033c67f006a019c09681eb0006004420382e305be0afc0fe412d810e) (q (ReplayFast.packedGroup 6 0x11e40788f0d01fe3fcc2408fed00ca11f47f89177098e016c0648d791af603b47fc83b7042a19343478004845b111c511422980ca032c6bc8d7b0a9a10f43e68c7a80cb03fc7f980cb1af235ec7fb80650bf23fd410f8fef087a08a405e841110ae42b2114c43d0aa215243c5421f818e03240658ff70d863c341148ff1043e08b2092c639088e0492116c2291fe2031c06480cb01fe3fcc3618f0d00f603dc74e805901fa3fa4256805b045a08ec121823f1fb23f941b08b571ff21a0c13686e50942190c2ea8881106108b606380c901961b0c78680f71d3a016c3e481f50f1108a607f8ff301fa3fa406380c901961b0c78680f71d3a12b402d839f08fa08a42c887890f0a46a43d691570b96118a114c0ff1fe611f402d80c90476090c11f8fd91fca2d5c341846503ea207a032cff701e23c3407b822100ca3fc2110c0f71d3a00e407f8ff3095a016c6a0821f81fe3fcc0658479090234947f6421588f2120428683a91fd902fe74e80bf1fb107d6904839883e33fd4054c1491e85019674e803901fe3fcc256805b08fa350202dc0ff1fe6016c7fa8429043d016e0fa80ff0196016c32a80f703e1016e0fa80cb1af235ec10a82211fda26545a7863f00ca154c7c0805b01fa3fa202dc05b01e23c3202dc0ff1fe63fe4372826d1fee064c02d84af01c201ec54b82530eda3fac3648683069602a47f2422181fe3fcc212821f81ee3a7210ac0ff1fe607d420a80cb1e0e15347f6840b084a007c8598e9c83eb105407f8ff3028a3fbc20b889b1fd907c674e8ff3028a10944ca8fec83df0ad40ef8d05043e0914314885f05220c848fe91c9072d027e339800280e328f44a640358d9e0c7200bc09f0b8a00d400b80710c723fec6da84bd036206ac38c80df118608b415b818680e3171404f86ad0e261d1c0388877030d005e04480c301a206d400b8ffb07aa140201ac5c50e2600d20f5c3391a9d07a600183350b35075e00089d9064627c2050c0a112ca047455d40a183ae046c4bc402d882a00b4705840f235e00c409a80f280ef01dc11480a083c71c4c33c41cf8b7643520d3c50b0bb21f02008c0110911053e2408141882e1e2440491a9073612cc1e3863f0611034e0698234827f01541eb8e52827b3ad475d85b11d29046608c8c171c990466254847b0ffd044e1a682ca81f31d4c52940cf9e963aac09d8f8e819b0d94062ca170ec22a12060cebf08d2052409f8e86816f4ad417d40b5a3063a3412d40a38036073a04ec9e702522932041c24901f201e2031cd371f9900b6208840f0196469200ecde5029d00661bd840e802b1bfc1734013a33a12c2006cfef096e3fda000c001001a022400980c30106006484987be801b0cbc0068015003a19c400080150032030c066832f001a007415c83210e5a0aec30a871315a2260408c8555037e2a2c2ad90930c7218dc30480c51171007615c800101a2033c06680c300520c84376856d101d00560068001065e0cac337800d00020cac06680c30642005468d81be802b0034000832b0186034406680cf0dda0cbc3898321121a05ac174801521be0e02006c001065e0034337813d003900368b38001003a00341908d1b05a10036000800d003b22c419488d2801b000400681b501a2033406180cf0dda0c84486835f010a425c86b833b0ae222dc460889f0a4222fa006c01d0642000406880cd0186033c376890d11c2022418a85f3005a088400c9093065e020c043867521ae14042d283db0bea2acc1c9800d05aa0304089806280cf06d40b04001857a000200ac6fd03dd00060008015034e106433a884a802b0b440008617225209fa000c001050a069c337832680030b4419080670cfe000433d82d1002a0e742f786d5036a0cb41898275062e0c641f986bb016d005616b832105a20b0c39485af0cf600043568713015e078c0f4809d03da0054051807303e1028e0f486ad0bc205040f5870b0146006c8874015858616f433e8015216602d20f1c6ad0e260c8416187290b5e18e444d81e307ca02740f681f1816a09320f1c2c30b7a19f40f180b504c6349c0f641eb83d21ab412e821703d5050635682170db9044e0898ed8803b319c0a0401583e200741ba801483e707cc21b41e38916125c33e80b5002500560f486ad002902760f187ea803b1ab400e81f107be027410b91368227044c20f8425209907a6356861b03d217820a0c1f514d1046621d8118800344a416b827f05a206d41a882d121ae0cbc33782eb0642346c0d781b71ac2085415390d70c0e182c0d782eb0642346c3898815015e029c86b8d610cde1ca438983211c0e1a943178397052e19a416d86d506c6000424f8813137a453c0a0435185a20cbc190835086c712d462f8f4c86a31aac2de866f05d6435c68d81af036e35844448215816a0852197c1a7064f29c4185c75314e90b0e3948eac83eb0ca44e641d38ebe2542006c1e303ee19d431b863303ea43ac86b87290e2216540f6840f1e56443c2f5837923d60b0c3a38ab3001a074a05ac45911e2119c0b986b70169074e0e986d50eaa1d4c5de9109189a14647d78c188613189433c42cda6ba0e5a0d3c1a7059a09fa171ca8505c31d5c50941ad86b629120d3c32121b20b4419087290b5e167c2d18571034e06b41ce81b506a20cbc18b85091a32274c1938a10835b) (ReplayFast.packedGroup 6 0x14cc08f8b91149100d60c7924b1fed00a61c38e9d01d635e46bd874700a6001441484991fb2338c6358251004b3fa48c28fe48047001c7a1800f1d3a05247fa80eb03023f2c0c2800d1fde12ac02f80051af235ec3018ff70e8e063c0118fed00a620a424c8c6b014a02fc7f48251241212147f24023800e06047e58f43001e3a740a48ff50c063fdc0c785f702763e040cc803b001a134c0a2810700fa3fbc1cd80eb095601bc0568d410dc61e0c132847b1b5a1dc43618ff109d2132435e8ff8801f0924003400d800e09247a18e9d001a3fb409d81491f023fd40cc8553087a067c7e5842509aa24147c98ff109963fdc2d88bbb0ba20462006cd791af63d0c09d81491f023fd40cc8553045210c409b8015215a382a003c007001e3fb4002800d01722c0c74e400d801e3fb40928007804a003c7f68f0d01ce134c0028d791af6066400681370266067c7a182e5005e00a408181111f96010404a817b00863fbc02f80571d3a05140a480511f263fd403a85a90b5616ec3018ff7000e063c7f880351ff201ec1888feb00b61d3c13d815b12fe0194349802280f741441c98187037101d60cc81330062006c09b873302d60b145798631066e0fa202bc1990266006c04840519e86003c7f68149088e3fd2021c00d1e863c340cf8fcb02f606640998103001e3fb40288431086a010c7fa405195fe13547fb80071fe100360cc800f1fda0014006813100363d0c02885531fea05243dc8e9c80a33c340cc800d1e86010458a8fcb02f600940988029012a006c29b80e709a600147f7805f00a23fc456b841500ea0512028c1991e86010458a8fcb02f604c40818031003600bc0288feb031a2a6c7f2827b0d9a0192028c199026200a41c980510d89010e0a48e9c806b0a0426480f4801b3c340078fed004a010c0bc8f43008214dc073807b09a600145818e9d00b205247fa85530a96153c7f781451fee003456b8ff101120ea402b89291fd600d40ca827100aa1eec1208cb480af05e47868f4300821cbc6bc8d7b04f6076c02b808507260d3c89140859fd63af40ca806480af09ec0bc8f0d1e8601047e58187031e16fc5798feb1d7a0192021cf43033200149ae81b91a361a448b381f2804b003c7f6800516063a740f88005001e3fb458184d31af235ec0508f810332009420a8145074e08a42a9840f026e00548564025810a05e47868005001e3fb45818e9d00723fa40218fd9004a4a0c7ed4043810a003c7f680431fe202241d48055088e18e458083e700ae3da44614043810a05e47868005001e3fb45818e9d00723fa4073847d095232ec02187890dca46a47fc84470c72069433d8fef0c7e35aa050c005001e3fb458180ec810b00140078fed16063a747f484d3010a1b947fc81a5028a02a46cf8447000a35ec0cc81bb0372000c7a180a10b260cdc09b8f2b0d0219fc01780290e9502a60028b0301510216002800f1fda2c0c74e8085088e07c2042c005001e3fb45818e9d03e200141128ff7095a003c7f68b031d3a01647f48f0d01ce01ec2698085028a06947fc826d016e17dc07082c906ce139c11d8fd908f20432070c18f03263f2c6aa8f80816f06ec0de8189070e0a4a042c03901ce3f6c4a487810f061f7c3b884e509d217dc04781bd070e0a82022c58b0839010e0738d390125003e002800f082a109403c8e9c801f3c3424083bb09a60384021800f12520212007c0951d3a01642408929001e08ec57e878f0ee21ffc2fb80b7008a4d74023c1991b3d011611d8afd0f0a3fac04a8d791af606ac38c804504e209e41258ff90e8e1bbc26481831e863fdc7f880471f9501167f580e700f61eec0c8818d1f023f2c0878b15060a0b04883400f92523fac04a8e9d00b2039c03d8005001e05e4022878505564bfc132827b0f7606440c68f811f96043c0958b14801f24a47f580951d3a016424080e700f600140af882b055609943dd800f032206347fb8f811e6a3f2a0afc7ff0bee1a1a042cfeb010a021c044905b1f963f9424e834511e5010e0708e9d1fd23c340b284810f12207c41787c900860fd411d823f1fb23fe47f281cd06c20a1c1198ff10d06057a0b2c1f51d390386786800500f2114c2208ff5078a3fba04ac4af095a3fe43778ff681230014849405b9fca09c402d406580f608c4111823b1ff2024413c929080b70d1403e82cf068a01f40b283730f62177a002c0651fee001406580c701921b0c07e8f0d1fd23d0c02d87af012a08ec11f82151fca3f2c0c781d9046205ec083886a812b016c3c480c70192032c3618f0d01ee3a7401c80ff1fe6038457e8591012a3fb47f884791a49016e7a180c70192032c3618f0d01ee3a740328ff7000a016c8d4813b02923e047fa81111e5608a429b8fef043e455c110422da5062bf2114c1110aa63caa110c2211fe1019603280050e161c040638d791af603dc74e86691b3d0856002870b0e021c340648d79047608fc12a8fe4824b3e0422480ed9b223a72032c0f700ca02a67fa80a91d39019607b8e9d0a9e367a002c0f71d3a07c407b80f11e1a08a47f78e9d000a03fc7f984ab00b603841cc8d950f0500161148fef01e23c3407f8ff308f211f42408ff11fda0ea40029209024a02fa002c06501e23c3407f8ff309023fb406180cb01921b1c7f4805b105e001426e822c800b)))) (q (q (ReplayFast.packedGroup 6 0x27b203dc945129a254c4aa82b30e42183c03d894e801f028c006872707760cd404890d71b7a0b6c1908391016e041c2b5800f0e1a25344a783550f66251a05bc4330cf5003e083856b0a0a1c341aa800f0fd21e5c3cd85231476436c4fa40a3801a1c9c02783350122435c6de82db0e2219cc40580410146431c07a89730e1202da07ac09121ae003419a87271b7a19cc40590c700820b6c02787110c9e02de07690c7072a042c07a409181220b440e781ac812f025c4764091816e024400690d70082047c03982f3064245c43f387e90f1a1e6c088830a8123047c86b86750d6a01040488753146d02462c4851b09b60ef47b58f63231a43140988090822342c43758294821f06d416840ef801a010419a81e481db11647338f4101da03ba086d00120e1042e1f183e900a6068a083cb150682159a082c4771d02086207dc35909ae0d5a07bc40f1c16009a07ac75300a103be0a181491e4103b61c581111709039e15987210fda1dfc85582f70c961414091829e81c737dc004400d90f2003406ec0b513b101fe094807187e615fc0168f64801b0034020405f9e7a3d042118f3e801b1d4c06e80710cea01fc53a860f19ea294c159800d077603840da8a6b00be297a070c95b14ea100c04bcd131b5101c603f800d01ba01c42f18cf51c16025c07080e3183a0fcc191857f2061038e67a807100fe003404b80e10b5e1bec26f83230b1a40ec27c80e3091e2222070cf93178215f407040e3892213e204bc09700fe01c4070c3231eb5025e0068711210a16bc37d8cf50c6a2ec42dd888880ff435c4f8400da1ae0034039c75313e1007602b82d8801b037403885af19ea003433a832305a21bfc61c82b30ea6294c5248a750a0e183c04b8483146e07244de400d86461c448428cf50bc60374006807100e60382006c6b5003a46bc597807f108a00348158423207d038610b800d0daa3d7a06ec0dd0bc60c7a06ec5af0dfe0cec2f180e11802038406e85e319ea435c6118c2f1665038606e85e319ea435c3a98c25166a30bc60140dd90f2178c56e875315b501c606e85af0e020b7c070817900e216bc37f833b05a1038607080e301ba16bc37f894d06760bc2071c0dd0b5e1bfc0da8b2d20e1038606e85af0dfe256c5968a4881bb037408f81b50b5e1c0416f811d128503762d7870105be047c56a40d586f6102a02fc83700be16cc08b40d3849203dc58181c0817f00041be40bb8b1241c205cc9f113be27944f5810513da1b0414e40b7946e02d63a980408157046c4a240a98cea1ad2020ca8500820aba042c6f70109028608a8112812b39fc05a409381fe042a048c0ff04190216382885680830b8c0da8083008227bc00082eb066602bc8b38a451a3628044ea8d7d14a101064ac8085012227540208003066a00d4522409194a20c8c159840302361f843f487ed0f2e1e6c17a8d2f06ba291419d870d14ba05f40a8815906aa2802042c691012207a4522817313aa23b415987e10fd21e6c542871d14ba142486887370b121ad43398092808307a419a8a510a0e15e43918a8514ba0dfc3cf804103fe0b7a020c0830dd2021452881290bb21d5c0208a1313aa000c04f809394f2183c33a8a70810b020c0428091864a0c8c50981e913a90216041875514ce346c0428959036a0b82042c0830fd245c44ea833505c1020e14d8a8280f7142468b910c801b317c006855880eb34fc03c889b01f501967ac87351ed5018e0718ca70a75017e8698fac80b7016c8758a9280b72a4c21783b30bc1015e4df89a303be27a2028c4cd14e9011e636857b1939010e87c8168808320d468840398b3a209a01ac5e50f2900a6115926a801b003462f402580e6020a011c19b238d005e2198e0a801f080c169400d8d761adc53b400783be26aa002c00f1d3a07c40038ff3089a00140038ff30c16003427681ba801b001c7f9860b001a3c340078e9d0072038c0028d7b02f20094031850109f2037425384bf097a130c23c85c51fde3fc4049839f0f0a1eb4232868311f6034c00b80d4801f001403c800708a23fca006c0071fe6003c24a800d030a35e46bd8746801f003c0038ff309f23d0c0118e9d02923fd4012c007089a3fca011c00710a23fca007cf43000e3fcc3058ff50292003a006c0071fe600141248e9d004606ec30581f0800f001c006800f84923a72006c00d001e001402381bb0c0e07c2006c00f001a3fbc255800709a600146bc8d7b005217dc02181b9006a009474e814501560104002800f008606e401280ab01760e1c6bd8d79000e00d40068fef04761d1c41282571fd2464c05f4043800e008e1248022804b00a42fb800f001a3fbc255800709a635e46bd81af006a3a740a280eb004a010605390bf1e8611e400d80530276138c7f68f81105e0e6c29f40259af635e4003800f006a3a740758387001a3fbc255805f104a1d1c7ec825104ae009201ac0ef211a486a014c0070492001400781bb004706640768f80801f00347f784ab00be001c26980051af235ec0bc8181030a3d0c7e58107001e3a740a280eb027605247c08ff50332008c0df803500523fb41cd924b1fee01047f5804307ee14dc09b801503da14cc2d3404380fa20348d491452362333c0b182651ff216c436184c91fe101060c281990076010429b8210808304dc127801509d6) (q (ReplayFast.packedGroup 6 0x17c19a86750afa002429b8321003a0acc0218821009607f4027811b11da1f9c3f0878d00ae29b452c8a770a16040202bc02d001a0c840128009004e15f42bf86b50cea19cc86b805f008607f402b8a5714de04b455c4057805a003419080250012009c2be857f0d6a19d433990d700be010c0fe85bb0566183c55c81d514b5013e159895312aa252c4a789570c1e11740d3895a809707dc0fc80a70fc2012c4a989550eee253a025c7e90f2e1f84094811b02fe013c0478a31009628ba027c9b3136a012e3078ab921ce26bc0ce8a2a80870acc4a88a5514c6298408d88ed0a16183c431401d805a003401280270afe1ad433986750afa002419a832121ae279c4f580ab008627a40fe801c8087435c01280270afe1ad433986750171009e027802d009608ec0218009001a009419a838700ae04a47988d2307220e5408d87f71f563e5c45688af139609ac01386b51bee3a44036805b02f60554784910506de129c2b0881901e5016e0948f77032e2b5427a833a804f00940068335005a010c02b81291e62046c4e5850b0096348c3fb89c521ae0e447d58723001219d433989cf13a2183c01383bb06de02547c282ed1311009e2b08027216a11bc27f847e80af010c0068025066a435c4df811b1e62049c02d8673001a435c4f58025005a010c19a89bf0236015c4f489e506420e1c1c883950f6e3d847a889db04d604141b68f450ff247cc58e82d880b7435c0068025005a010c19a89bf0236015c4f4804b19fe1fdc4ef8f31024e279411d8321070e1ad41df8f63113639ec1c8839500da1edc0608f5104d608dc14c40578a6e016a025c043005a00340128537066a435c3ba8057137e046c025805b8cde19d44f586b501ee3e7202bd0d7001a009429b8009005a010c3ba83350252015c798811b072a3e5c02d8f09014e42fc02991ac80b7348c0478243138a3df40a981f680af04a429b89a102360be479888211361010e00482fe805b003419a800905b6009429b90d7005a010c4df81290eea3cc2021c02521ae003419a8537001200b40218d11107a1eac16d832111da01cc020404f804a14dc86b8774808725343c989e10412271a016c0250af206b2004c025001215e40d6800d004a00242bf86b50afa0cd486b85c30cea19cc02f852f0b6e14141dd81b514c2279c56a8a630c1e0a2a004c0250a6e435c027866f001219d40218df70d6a038c5598041005a04a43af81b513cd00b6748802d1f76106c31a8fb68013013c3378009001a009419a90d700b6015c4df89d1138e04a433a85370d6a0ef401683f320963eec862813480af015c52481b50605015e00690d7004a013c33785370642047c7b682b313d6015c03880a880af06d402b405f8e3e1c8c4f5405b809e19bc004800d004a14dc19a90d7138a277c5188a29023e01fc0544057804a435c02b404f801a0cd4004802521ae0e1c1c88395035606c40da805b004a14dc86b800d036a0e1c3888391072a1dd4027823b02f2348c7d58f9704d6017c7be925b1d2201ec3a48f0880f70964419405f84d6348c0bc881d1e1209240c0883304a23a447bb821b019d016e29b877502f207dc02b8f7d1f563e5c2b4826b103a3c2412481850302338c0528e911eee14d47db803701d201f40c58227082a02b425385cf0bda3f1202bc537009f0c1c04e4009801a009429b833521ae1c441c386770b8a010c02d8009157e22240208391072a06d4618804f025226fc4f489ed13b607bc4d1404f83ee05e47be8fab1f2e15a4135881d1e1209240c0849509321234748804b1eee03cc7e180810076062c177404b83ee3cc47a0812900ad002639e80090096013c04c909280b7371433a80e2804b010407c800f81de043c0488dbd00820d6c006800f0cea1ad433783350122435c6de82db06420bfc01285bd0b12010402d8d090299016e3af8a54804b003435a858919fe1aac19a832121ae19f403a90a11cf6080c3fe842508363dac02d8f64801f003419a80911b7a0b6c0078025129a254c03d86b50ce6017c4aa407b8b120f047b1405f801a435c01289450566254c04883351b7a0b6c02090af0dae1abc04b81d2804b003419a809121ae36f416d832100f6009402f89e111da1f846de800d21ae27841598a3f1482183c45e88bb08f21c9c1908a3b2156039c100867b082a140c0f090ae80bf009403d800d066a024486b8dbd05b60c8402f86af014627a452b8d09159a162453080970d69028e04886af001a0cd46de82db07821ad402080d9012f13c480080d308b1017e00683350642435c020832700be00744f5405f85661d4c53d84831379009603d867300821ad401283c10615009600686730d6a003c19a809121ae36f416d871100be1abc01284590219017e4f082b3147e0c840fb89ab0f4e077c521805f0c3a4244076407b801e003419a80911b7a0b6c1908f6319e201ec33986b50b1202ec51f85bd1bae19f44d5407ba1ae003419a80911b7a0b6c0078cf11ec60c8403d85870082025c0fb8f3d00ae1d4c0708a7a812f1abc07a90010a1204844f3407b9b7a025a007c00d066a024486b8dbd05b60c841dd804f08b2028c007807b016e025e52089e1012e28fa05bc321016e03d652b89e51bae0acc4d787fd0d5e161c8008a54816f2c5419085090f6604844f489db1bae241c07d89a3045e) (ReplayFast.packedGroup 6 0x1c4c3888681082a01ac71880451c3d008600e802b004200ce64c865700d63292010c01d00560084712865700d638c2010c657003a18fc01587130e221a0420a8021004a00cc70f803f008b12cc94b8783223500ce035801c804b002c2f487110e2e3914709826d0122016c6f4833905fa0c0470181911a39008600587410066098c72c80211ac638d401e881b223500860358d6d1c7a00f488d83431ad5007631f802b00161d046e78c830cba195c0758dc71bb2107c00e80251972011c12e9183000236ec33583011b7e343c13c8191012200840228dc2808f002c015865d1b8e373c00e8d4b004f1c4c3888717004d00960058dcf003a352c38987110e821c5c0458263004d007600587130e221c5c0198e99003a07dc6e18037197208ec01240459cb2372a019c0551d3100ae450844d0056228427791ec8057228401587130e2200cc6b3843900ce19e2019c04711421054019802b0092012c221802900b201a4030800b0e82097489f914b00da014438880e92236479402287811afe35c43ef8e6d071a08f406b85371b261d7c3028177155d01b66a18dd51a8d01466e38d751b860e6c02840598056228401980470092012c221802900b201a607f86ca80b30164030c77b082a446c03640598512110c20a913f00d201646d18da71cda0e341cd918f0a6e36cc1fc8dab035212e4044869b00c236da034c4151ab6355c8c7838d1abe35a404486b880b344fc02c84150016071c0348dc71b860e6c73680810a6e14f40818d0f061a04e2034c4150e2203a4133823d00de1e043ef8299070e1d72024c63f0145011e3888713008e18fc33c4047914210e46488443191e00ac63c8c9d0016320c01987130dea1bc4388804718fa0e241468e15082a39b48c7838d0ae6325465084f703521d92023c02b18f200cc00587130e221d0438b8011190e19ac12e8026808b002c6e391e51b0500ce01987130e2211343404033814618fc015800b0e221c5402588a1082a00cc6a58c791ab6354c6b380e900b2110c13580291aae0e6c0228d69008e1dec89f914b231e39b41fc8d5f0a6e12e46b686571a8637540b08d4709e21a6485340478016446c6a54045832a12dc022838c806700cc4508443191e028c0258c910016320c03384150c7e011c63e91e50f964a5c1c68e6d00e23282023cc9119161bc437b8657194a011c65085650e9e14e452940478c0a011a019c8a1082a012c051863f001600f40248dc71bfa03a4135806f0ef6452c8f28d830cae38c40b680331b4e38b404382830d7101264508443007a028c02588a100ce105431f800b00d237e46e1826b01d201bc3bd913f2296012470d91e51afe195c70f83fd00e318142b94049832a0122034c06900db002c0a48ce480d30e6c01e84150c7e1c4438a80e9008201bc3bd913f07f61d4c1398a8680cf105431f800b193a374c7148443007a03a470b806f07361dec89f914b07f212e472586571b1e01460e28d4480971c4c38884390d01012621084b7011d00ce0ca84bb011d00a60148c8f009231e2015c033114210e402588a1089a00ac091813b00d900ae3888713005619e431f8717114210540338cef19aa00fc19c800b19ca0b94180805119bd019e38887130cf21c5c74188a1089a1bdc0338199026641cc84e406782923482025c8a10e261c5c648844d1d0632740258c7118da052c29b853921ea3282025c53d029631b2019c05500161c4c38a87410e2e07dc0198b2307d6124c025402b8e261c440088c870d021134015405184d2465c88d400b80162282014c03f007a355a013c05113ad002e3a187110e2a1d0438b8011001600a41ca80988017002c03380fd002210543888717067a27040348df5004e37b421e844d1bc637a4075827724da0012013c011004d00ae6f680278e861d040a480268017004400587110e2a0e5401540678022002c3888715160a389c2208451049201c41ca80671bd901c600887110e2e0cf472d8e97130a37b2015c1b500ce084a005c00b00231c5c02d400b814a1bc437c802b001600449374045a52e01fa008c3930149002e01580a50df2029c051865d005614dc38986f30e221d0438b83011bc600446a7800b1d3207dc65e805504761a040388de1089a0f2c6f440118e261c440ee868100560c34052830101fa028c32e8de30cae37d46ee812f04fa0b941c3863f0a6e1c4438a8741082a0ff4155881104c24adc2cb83471be20a6c2a7821d1bda011400886b71e9d029e1ca839316dd00ae05388a1014a0a94151802b0e2202a406d859720dd02a6052802b0e221c5c38c833903561d0c38887150e821c5c04c40a78e261c4438b81f70536275c0f540a58e221d72051c71103c502764eb8cda813307cc013409781ca090c14c409584b601de03b89a1134625044d682f9136101463a880508123233c2ab408f919e02b2040c8cf0dc101fe467931480e301c46f64061899e0182016c02d21b101f66e2867a80f71d4c52f40738b3e0022038c14b19d101b667e8c6d02863352035c6e50081017e67c8ce50dca340a02dc0b503ad015e86a804f8d2241ba025d29b04c5010e0da833c805b0cc40d0402380460e5a013cce919d61d1a012c14f15f900760e5879c801b10cc4554009804a00b4013857f0d6a01ac006833501ba435c0068025005a009c2bf86b50ce6))) (q (q (ReplayFast.packedGroup 6 0x19bc000809f00de14ac294815d00f60d341a780330c42014407e81b101e2025200dc0c70ce619bc000809f00de002439a857100b601cc007872500ea14ac294804300ca006c099815c8037016c75b80c300e60e1c00d802f1d0619f40408fe100761b5c806815d02362bcc3ed90168087003c33987250002027c039805b00121cd4337806f00ea14a429580c7018601fc00d8031005e3a0c33e803b0102010c03d811526ba2494024831b00ed010e065800f0ce6042400480c70002027c037873500b601cc392819f008618743e1801126aa015a040c0cb0192030c01c407f8196016c03a80c70192030c03d803902dd01ee007852b0022032c08480c700b617b402b83a926aa11bc353803680eb032c063800f009e135420583b1006246f43e1816f002201560158047808e01ac09e404f80aa013a037cd61001100063398001013e0024030c05b0e6a017e6fb846c800319cc02f8df70e7611b40308001019a10fa02fc73f0e0a1cd429740598056015e09e806d20663f442d8902c80ab0154758806d20410156038806b1d65013e8128eb700de40ba007c057009e16ec2ca800f0ec500e60d5875a805701d481b4013802600e4025802b20ed004e01c804b036a0474009403d80da3f7a01cc02b000606d416d403580060b6a015c1b500aa01cc2dd80030056158c2ce88dd0f2a00d430086ff0e0a1c3428a8349007a079c67d81b7035e00e435886d30cf100e60d78395072206dc2dd805900060d24015856307b20f242ce88dd0f2a208c01c86d90e0a1c240e5813f19f60a3c358869b01be18342ed4059836a0156039805f0ea6016408d805480eb40f42d88fd280e3105c35a406f88361ad2036c41f0d6901ae21286b480d3137c35a4067897e2a3a006c3a70019018e26c86b480c31cec05f846c80bf0a6c0b3405985362b9a02ac29b133d014687081fa80171c14005404d8d6a0e9404983528097168c004402f805e1de2024c6510cb600ca023d029204616c47e740158d5e01d2005c00b0029011600590ac8087002c334403f801608e201ec00b075500ee005885a806f002c3a3403380161c3a015c3a3056241ba014c00b0551009e299820f0abd009609985150a65008626d86b4803b0f0435a401194be00740138025002200242cc859f015e00040108a4b139628ec6be89f8802301ec0148011188500a601089cb00f600240128599182600a403d8c2f164900a600480250b3e28ea010c025004e00842d180091701009e0088c46804b01ec52f8755186500860018b80803b2efc5bf40118ea2297a005c01d0e261d0438b800b009a07dc59181cd02e9002e450801d08a60084005814b0a6e0a6c00887110e2a1c5c21b81610e221c5c021400b8536007400587130e221d0438b8d6713ae092413140218e82002c010826305361c4c388871701390086124801c8023004445080211bd2007422084530896378c6f68de1078a092465e4021803a1144450401d803a00ac00587130e22028c31f8021004a320c6cd8d750bd237548a5877b1be6002c037803b19c900963888021014618fc00e802b00161c4c3a08717004a07dc11d87bd0386009c2f480331b1609a48f191f322961f743bd8299070e37cc0144033801617a438b87410e2607dc3de81c304761c44041863f007e00cc1c3803700de00ec66f805f048e195467940378ef61e048a587df23c60a641338d70806700fc38887170e82002c38981f70f7a070c31f884b00521dec8a591e3067a0012014c06f007625b2013c71700421d040058713004a07dc3de81c304be1c4404180a30c7e00740158c9918fa1b948f18ca50f961a0432a9297082a00a2010c71700424a3c01581cd1646015401b871303ee08ec051801d0e22020c0138033193231a464786e515fa120465281410caa3242019c7410e86129438987110e2a1c5c0198cc91c2633e4113841500c60a6c21340338c7e1b940198d7f1c3e091c32a8e0c806718fc059877b0efa44fc8f384b315fa334432a8cc2804f002c6e78c831972370c11680b28043002c0128d4b003a35d40e28c83007a00ac2f48dcf0e22020c051863f0e261c543408021082a08ec57682070cca1dec3be913f22961d341028ccd23d21d641598655148e371c59f84b30f9e1c8c28383a113110096388801d0106028c31f802b00161c4c3a08025004e326463e86e523ca32943e586810042195494b841504c600a6648918f09663a9a013c0a30e22007404180250c7e00ac00587130e8217a40138d8b0dca365c34080210caa10541318d8315da1dec89f8d6b0966361c72c8d7e804f028c3888083004a00f431f91e522961dec01f911a804b18fc00e802b18f2350c6b182470dca356c32a8d6c8043028c31f87130e221a0420a8021003a002c38b8083004a352c3ac89d6804b18fc372802718f2350c6b682470caa356a010c01d0056002c64c8d8b1b9e358c2f4865f23c9007638987110cf2007401580330cba00fc010801d005600a4012403f8e261c446f940298cae1ad438887130e2e1d741c381f70c7e111c01480410dca35b4725803d13ae00fc7188577167d00fe38a87170366271a014ce451c4a358c136803d22361dec3c0913f0fbe463c04b8e351cb23322012c7110e261c5c32e802103ee007431f802b0cae1a040148415004a3892014c0290c7e) (ReplayFast.packedGroup 5 0x4c087800f000247648384011850a0024305810f10fd000e2de8002801f003c0204003850a19f400a8002801f00140f2400d9cde01b47ab400b8b320b42002c285066a0012001c001006a1162000c28500121cd414280090b42000c02d800b11360004236852b05aa00da005c285001200347138735001601cc011400d850a004400080090e6a002c2d0800300e6003c02d85eb001a013c26a8411081e036c018817100a9003614280090e6a1684001805b08da0004039867b02a613e2005c28500121684039873500020034005807d09f1002e14280090b42170c6fb800300b61cd4000800b001e0064027400d850a00242d080030019002e14285c300121684001800b00c22222006c05b00bd002e14280010012168416a400585a244bc0058005001a0332002c005001b0a140258002800b002c002912f06f90016002800b850a31bc2d1802c800b0a140028d1b05be082c92d805c800b0a1400285a305590016016800309c2033414280031bee00b4270837d1a360b7415f813500b90006000866f0ce6027c00480730e6a01bc002826f0b8219f40fb826f0b8221fc1878fcd1566026c01480d1097e124401380b0800b19cc04f806f00121cd402d8073001e006c002804f09aa002c026800d004a170c00887d723a600aa012c00f00b6013c01981ab004a0572006c673013e01bc004800500161cd402d804d001e013c26a801b00e600bc0064033801e42d406a402f8b8600443eb91d3008d003633980730016027c0378009000a1cd402d804d001e14cc28a80111e5600e2005c673001e027c02d80090e6a00040378005009e197405e80730b8219f47118085001642d401480b0800b006c339809f00de002439a805b00e6003c2958005037642d4112819703320354008815d00ae0ea49aa8b211a49001600485290a5619cc3378001013e01bc39a805b00e60e1c007863f156606ac0178187033e00cc006865d008a0044002811521ca0cfc014834d00723e840ab901a8073016c0078d81007217642e581d1008100ce00780090a5619cc3378073013e016c39a800100de2acc0178187033e00cc33e81f702ba00ec01e8e9a807715a403480408067003c004852b0ce619bc039809f00b61cd4000806f156600bc0c3819f02ba067c02d867300663a1475980390a8617ac75d4039949a018c0348bd6806701b46d0402f89320dac029818100220f9c2f583a700b1006e00480730e6a006c06580c70192030c01c82cc8037032c3398001013e01bc004873500b601cc0078725003602bc3e1802f009e135401f8011058e028402a402f801e006c0048735015e1dd403987250ce6)) (q (ReplayFast.packedGroup 3 0xc29b800500b60004004800f000e00447378f5900160032007c28500960b42005c01700ce3d540358f58800f226c227807921663d547ac80cb003e01c42068f56800701041428009001603e2000c0410ebe0a14087800f003619cc00880150032001402d8f590042000400e80231bae25044a880031295000614286730022005408780050002016c7ac8021003228a4003800320e1001e142800500b60004337800f03ee001c79d4023850a003c0048571003a02343a98a0280370a1400c8673021e003c0048571000a0004057875312b629244f8801d0566016c3fe4019850a19bc1854013800a00040098146802b) (ReplayFast.packedGroup 0 0x1043a980c5050a002439a8013050a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45354 : (runProg 6 (evenMask 217) (s45354,get4 s45354 0) p45354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s45354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7604,(R u1 Z4 1)⟩,⟨Z932,(R (R (R Z5112 u20 20) u84 84) u120 120),Z932,Z932⟩,⟨Z1792,(R Z5780 u120 120),Z1792,Z1792⟩,⟨Z2485,Z6580,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,Z5984,Z1937,Z1937⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6752,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R Z5435 u109 109),Z1375,Z1375⟩,⟨(R Z2081 u120 120),(R Z6160 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),Z6906,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z680 80),Z5012,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1603 u127 127),(R (R Z5631 u109 109) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2252 12),Z6420,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3357,Z7217,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3666,Z7741,(R u65 Z24 65)⟩,⟨Z1034,(R (R Z5134 u20 20) u84 84),Z1034,Z1034⟩,⟨Z1827,Z5807,Z1827,Z1827⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z4060,Z294,Z294⟩,⟨(R Z1208 u20 20),Z5270,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1974,Z6018,Z1974,Z1974⟩,⟨Z2770,Z6811,Z2770,Z2770⟩⟩,⟨⟨Z459,(R Z4630 u109 109),Z459,Z459⟩,⟨Z1394,(R Z5481 u109 109),Z1394,Z1394⟩,⟨(R (R Z2159 u46 46) u58 58),Z6218,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7039 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5057 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5665,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2282,Z6460,Z2282,Z2282⟩,⟨Z3427,Z7252,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7765,(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5152 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u116 Z1854 116),(R (R Z5834 u109 109) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2625,Z6676,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z5379 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2012 71),Z6068,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2836,Z6856,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4904 u20 20) u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1458,Z5517,Z1458,Z1458⟩,⟨Z2206,Z6292,Z2206,Z2206⟩,⟨(R u126 Z3204 126),(R Z7091 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5075 u20 20) u84 84),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1726,(R Z5692 u127 127),Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z6500,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7280,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1888,(R (R Z5867 u120 120) u127 127),Z1888,Z1888⟩,⟨Z2652,Z6726,Z2652,Z2652⟩⟩,⟨⟨Z334,Z4280,Z334,Z334⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5414 u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2048,(R Z6120 u74 74),Z2048,Z2048⟩,⟨(R u64 Z2886 64),(R Z6885 u74 74),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z620,Z4926,Z620,Z620⟩,⟨Z1556,(R Z5558 u127 127),Z1556,Z1556⟩,⟨Z2234,Z6380,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7141 u74 74),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z884,(R (R Z5092 u20 20) u84 84),Z884,Z884⟩,⟨Z1758,(R Z5737 u127 127),Z1758,Z1758⟩,⟨Z2423,Z6538,Z2423,Z2423⟩,⟨Z3563,Z7526,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7627,(R u1 Z10 1)⟩,⟨(R Z942 u20 20),(R (R Z5118 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1808,(R Z5786 u120 120),Z1808,Z1808⟩,⟨(R u80 Z2495 80),Z6592,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z5992,Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),Z6756,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z5443,Z1379,Z1379⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6913,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,Z5027,Z705,Z705⟩,⟨Z1611,(R Z5644 u120 120),Z1611,Z1611⟩,⟨(R u12 Z2257 12),Z6428,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3375,Z7226,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z7745,(R u65 Z28 65)⟩,⟨Z1047,(R (R Z5138 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1836,Z5812,Z1836,Z1836⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R (R Z4123 u20 20) u84 84),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5290 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1981 7),(R Z6030 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z6821,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4645 u109 109) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1410 12),Z5490,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2164,Z6240,Z2164,Z2164⟩,⟨(R u121 Z3048 121),(R Z7044 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5061 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5671 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2292 u76 76),Z6468,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3439,Z7257,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z7798,(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1105,Z1105⟩,⟨Z1859,(R Z5840 u120 120),Z1859,Z1859⟩,⟨(R Z2635 u52 52),Z6692,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4172 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5383,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z6082,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z6860,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4909 u20 20) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5531 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2217,Z6356,Z2217,Z2217⟩,⟨(R u64 Z3219 64),(R Z7113 u74 74),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5079 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,(R Z5701 u127 127),Z1740,Z1740⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3505,Z7291,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨Z2658,(R Z6735 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4316,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨Z2055,(R Z6130 u74 74),Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z6890 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,Z4942,Z626,Z626⟩,⟨Z1566,(R (R Z5563 u109 109) u120 120),Z1566,Z1566⟩,⟨Z2238,Z6390,Z2238,Z2238⟩,⟨Z3319,(R Z7159 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z897,(R (R Z5096 u20 20) u84 84),Z897,Z897⟩,⟨Z1762,(R Z5753 u109 109),Z1762,Z1762⟩,⟨Z2432,Z6550,Z2432,Z2432⟩,⟨Z3569,Z7578,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z7651,(R u1 Z15 1)⟩,⟨Z961,(R (R Z5123 u20 20) u84 84),Z961,Z961⟩,⟨Z1816,(R Z5792 u109 109),Z1816,Z1816⟩,⟨(R u57 Z2512 57),Z6608,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1182,(R Z5227 u109 109),Z1182,Z1182⟩,⟨Z1962,Z6002,Z1962,Z1962⟩,⟨Z2751,Z6760,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z5460,Z1386,Z1386⟩,⟨(R u121 Z2112 121),Z6192,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z5047,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),(R (R Z5651 u120 120) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u12 Z2262 12),Z6436,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3382,Z7238,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,Z7750,(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5143 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1846,(R Z5819 u109 109),Z1846,Z1846⟩,⟨(R u116 Z2589 116),Z6650,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4128 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z5297 u127 127),Z1235,Z1235⟩,⟨(R u7 Z1990 7),Z6046,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2821 u120 120),Z6840,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4662 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1424,Z5499,Z1424,Z1424⟩,⟨(R Z2186 u74 74),Z6256,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3071,(R Z7049 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5066 u20 20) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2310,Z6480,Z2310,Z2310⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,Z7809,(R u65 Z67 65)⟩,⟨Z1112,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1112,Z1112⟩,⟨(R u116 Z1863 116),(R Z5847 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2643 116),(R Z6713 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5396 u109 109) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2024,Z6098,Z2024,Z2024⟩,⟨Z2863,Z6866,Z2863,Z2863⟩⟩,⟨⟨Z599,(R (R Z4914 u20 20) u84 84),Z599,Z599⟩,⟨Z1490,Z5538,Z1490,Z1490⟩,⟨Z2223,Z6364,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7124 u74 74),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5083 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨Z2407,Z6516,Z2407,Z2407⟩,⟨Z3521,Z7355,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3801,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1920,Z5962,Z1920,Z1920⟩,⟨(R u116 Z2695 116),(R Z6739 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4356,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨Z2067,(R Z6140 u74 74),Z2067,Z2067⟩,⟨(R u121 Z2949 121),(R Z6894 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z647 u109 109),Z4952,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1578,(R Z5578 u120 120),Z1578,Z1578⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨Z3323,Z7175,Z3323,Z3323⟩⟩,⟨⟨Z909,(R (R (R Z5101 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨Z1771,(R Z5761 u109 109),Z1771,Z1771⟩,⟨(R (R Z2451 u109 109) u127 127),Z6558,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,Z7591,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7733,(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R Z5127 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,(R Z5799 u120 120),Z1820,Z1820⟩,⟨(R u121 Z2541 121),Z6616,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1203 u20 20),Z5254,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨Z2761,Z6795,Z2761,Z2761⟩⟩,⟨⟨(R Z436 u74 74),Z4603,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1390,(R Z5470 u120 120),Z1390,Z1390⟩,⟨(R u121 Z2125 121),Z6208,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6998,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5053 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,Z5656,Z1659,Z1659⟩,⟨Z2274,Z6448,Z2274,Z2274⟩,⟨Z3388,Z7247,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7756,(R u1 Z36 1)⟩,⟨Z1075,(R (R Z5148 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u116 Z1850 116),(R Z5828 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2602 116),Z6660,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4144 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1265 121),Z5330,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),Z6058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6844,Z2828,Z2828⟩⟩,⟨⟨Z545,(R Z4707 u127 127),Z545,Z545⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5505 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2194,Z6272,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7084 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1706,(R Z5683 u109 109),Z1706,Z1706⟩,⟨(R (R Z2320 u46 46) u61 61),Z6492,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7273,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,Z7833,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1121,Z1121⟩,⟨Z1873,(R (R Z5851 u120 120) u127 127),Z1873,Z1873⟩,⟨(R u116 Z2647 116),Z6719,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5402 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2041,(R Z6108 u74 74),Z2041,Z2041⟩,⟨(R Z2874 u120 120),Z6875,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z609,(R (R (R Z4918 u20 20) u84 84) u120 120),Z609,Z609⟩,⟨(R Z1498 u94 94),Z5544,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2228,Z6372,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7132 u74 74),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5725 u109 109),Z1753,Z1753⟩,⟨Z2413,Z6530,Z2413,Z2413⟩,⟨Z3545,Z7491,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3818,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6743 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4390 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z5427,Z1369,Z1369⟩,⟨(R Z2077 u120 120),(R Z6150 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2953 121),(R Z6898 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨Z1584,(R (R Z5585 u120 120) u127 127),Z1584,Z1584⟩,⟨(R u12 Z2246 12),Z6410,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨Z2459,Z6570,Z2459,Z2459⟩,⟨Z3609,Z7596,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7605,(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1796,(R Z5782 u127 127),Z1796,Z1796⟩,⟨(R u80 Z2487 80),Z6582,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5986,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2719,Z6753,Z2719,Z2719⟩⟩,⟨⟨Z387,Z4408,Z387,Z387⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨(R Z2082 u120 120),(R Z6166 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2958 121),Z6909,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z5018 u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1604 u127 127),(R Z5635 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨Z3359,Z7218,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,Z7742,(R u65 Z25 65)⟩,⟨Z1038,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1038,Z1038⟩,⟨Z1829,(R Z5808 u120 120),Z1829,Z1829⟩,⟨Z2556,Z6632,Z2556,Z2556⟩⟩,⟨⟨Z295,Z4068,Z295,Z295⟩,⟨Z1210,(R Z5274 u120 120),Z1210,Z1210⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨Z2771,Z6813,Z2771,Z2771⟩⟩,⟨⟨Z493,(R Z4631 u109 109),Z493,Z493⟩,⟨(R u12 Z1397 12),(R Z5484 u109 109),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6220,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7041 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),Z5668,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2285,Z6462,Z2285,Z2285⟩,⟨Z3428,Z7253,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7767,(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5153 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u116 Z1856 116),(R (R Z5835 u109 109) u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2630,Z6680,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4164 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),Z6074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2837,Z6857,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4905 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1459,Z5521,Z1459,Z1459⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u126 Z3205 126),(R Z7097 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z811,(R (R Z5076 u20 20) u84 84),Z811,Z811⟩,⟨Z1729,(R Z5697 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2393 126),Z6502,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7283,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5173 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1893,(R (R Z5870 u120 120) u127 127),Z1893,Z1893⟩,⟨Z2655,Z6727,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5415 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2052,(R Z6124 u74 74),Z2052,Z2052⟩,⟨(R u64 Z2887 64),(R Z6887 u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z621,(R Z4929 u109 109),Z621,Z621⟩,⟨Z1557,(R Z5559 u109 109),Z1557,Z1557⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7148 u74 74),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5093 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1759,(R Z5740 u120 120),Z1759,Z1759⟩,⟨Z2425,Z6542,Z2425,Z2425⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7639,(R u1 Z12 1)⟩,⟨Z943,(R (R (R Z5119 u20 20) u84 84) u109 109),Z943,Z943⟩,⟨Z1813,(R (R Z5787 u120 120) u127 127),Z1813,Z1813⟩,⟨(R u80 Z2498 80),Z6600,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5214 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R (R Z2741 u54 54) u61 61),Z6757,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4418 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨(R u57 Z2095 57),Z6184,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6955,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5028 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1615 64),(R Z5647 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u12 Z2258 12),Z6430,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7747,(R u65 Z29 65)⟩,⟨Z1049,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1049,Z1049⟩,⟨(R Z1839 u52 52),(R Z5813 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6640,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4124 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5294,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1984 7),(R Z6032 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z6825,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,(R (R Z4646 u109 109) u127 127),Z519,Z519⟩,⟨(R u12 Z1413 12),(R Z5491 u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2173,Z6244,Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z7045 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5063 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1694 65),(R Z5672 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2293 u76 76),Z6470,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3441,Z7261,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7799,(R u65 Z62 65)⟩,⟨Z1106,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1106,Z1106⟩,⟨(R u116 Z1860 116),(R Z5842 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2637 u52 52),Z6698,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4176 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1282,Z5388,Z1282,Z1282⟩,⟨(R u71 Z2021 71),Z6084,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2849,Z6862,Z2849,Z2849⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4910 u20 20) u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1484,Z5533,Z1484,Z1484⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R u64 Z3220 64),(R Z7114 u74 74),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5703,Z1741,Z1741⟩,⟨Z2402,Z6510,Z2402,Z2402⟩,⟨Z3506,Z7322,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3784,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1137 7),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,Z5956,Z1903,Z1903⟩,⟨Z2659,(R Z6736 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),Z4328,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨Z2056,(R Z6132 u74 74),Z2056,Z2056⟩,⟨(R u57 Z2945 57),(R Z6891 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,(R Z4949 u120 120),Z628,Z628⟩,⟨Z1569,(R (R Z5565 u109 109) u127 127),Z1569,Z1569⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨Z3320,(R Z7163 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z899,(R (R Z5097 u20 20) u84 84),Z899,Z899⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R (R Z2448 u109 109) u127 127),Z6552,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3570,Z7588,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z7682,(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,(R (R Z5793 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨Z1196,Z5231,Z1196,Z1196⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨Z2755,Z6763,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R Z5461 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2117 121),Z6196,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6993,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5048 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),(R Z5652 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2269,Z6438,Z2269,Z2269⟩,⟨Z3384,Z7240,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7751,(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5144 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u116 Z1847 116),(R (R Z5820 u109 109) u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2590 116),Z6652,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4131 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R Z5309 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6841,Z2825,Z2825⟩⟩,⟨⟨(R Z541 u76 76),(R Z4664 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1427,(R Z5500 u120 120),Z1427,Z1427⟩,⟨(R Z2187 u74 74),Z6260,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u116 Z3105 116),(R Z7052 u74 74),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5067 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1701 65),(R Z5679 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2313,Z6482,Z2313,Z2313⟩,⟨Z3447,Z7266,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7823,(R u65 Z68 65)⟩,⟨Z1114,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u116 Z1864 116),Z5848,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2644 116),Z6714,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4184 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5399,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2030,Z6100,Z2030,Z2030⟩,⟨Z2864,Z6869,Z2864,Z2864⟩⟩,⟨⟨Z602,(R (R Z4915 u20 20) u84 84),Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5539 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7128 u74 74),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5084 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,(R Z5714 u120 120),Z1749,Z1749⟩,⟨Z2408,Z6518,Z2408,Z2408⟩,⟨Z3522,Z7357,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3803,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1921 u109 109),Z5964,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u116 Z2700 116),(R Z6740 u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4380,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R Z5423 u109 109),Z1361,Z1361⟩,⟨Z2069,(R Z6142 u74 74),Z2069,Z2069⟩,⟨(R u121 Z2950 121),(R Z6895 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z649 u109 109),Z4953,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1579,(R Z5580 u127 127),Z1579,Z1579⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,⟨Z3325,Z7178,Z3325,Z3325⟩⟩,⟨⟨Z910,(R (R Z5102 u20 20) u84 84),Z910,Z910⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨(R Z2452 u127 127),Z6560,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3594,Z7592,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7736,(R u65 Z21 65)⟩,⟨Z969,(R (R Z5128 u20 20) u84 84),Z969,Z969⟩,⟨Z1822,Z5800,Z1822,Z1822⟩,⟨(R u121 Z2542 121),Z6618,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R Z1205 u20 20),(R Z5260 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨Z2764,Z6796,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z452 12),Z4608,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1391,(R Z5472 u127 127),Z1391,Z1391⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z7017,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5054 u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5660 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2276,Z6450,Z2276,Z2276⟩,⟨Z3390,Z7248,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7759,(R u1 Z37 1)⟩,⟨Z1076,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1076,Z1076⟩,⟨Z1851,(R (R Z5829 u109 109) u120 120),Z1851,Z1851⟩,⟨Z2605,Z6664,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4149 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z5353,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z6060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,Z6845,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z548 12),(R Z4720 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5507 u120 120) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2196,Z6276,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7085 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5071 u20 20) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1712,(R (R Z5686 u109 109) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2386 126),Z6494,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z7274,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,Z7834,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5168 u20 20) u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1876,(R Z5852 u127 127),Z1876,Z1876⟩,⟨(R u116 Z2648 116),Z6720,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4197,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1316,(R Z5409 u120 120),Z1316,Z1316⟩,⟨Z2042,(R Z6114 u74 74),Z2042,Z2042⟩,⟨(R (R Z2875 u120 120) u127 127),Z6880,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z612,(R (R (R Z4920 u20 20) u84 84) u127 127),Z612,Z612⟩,⟨Z1499,Z5547,Z1499,Z1499⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7133 u74 74),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5088 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R (R Z5731 u109 109) u127 127),Z1755,Z1755⟩,⟨Z2415,Z6532,Z2415,Z2415⟩,⟨Z3546,Z7508,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1925,Z5976,Z1925,Z1925⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6744 u74 74),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4392 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R Z5428 u120 120),Z1370,Z1370⟩,⟨Z2078,(R Z6152 u74 74),Z2078,Z2078⟩,⟨(R u121 Z2954 121),(R Z6900 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z657,(R Z4994 u109 109),Z657,Z657⟩,⟨Z1600,(R Z5597 u127 127),Z1600,Z1600⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5108 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1789,(R Z5773 u127 127),Z1789,Z1789⟩,⟨(R u64 Z2462 64),Z6572,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3610,Z7598,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7607,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R Z5115 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,(R Z5783 u120 120),Z1799,Z1799⟩,⟨(R u80 Z2489 80),Z6584,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5191 u20 20) u84 84) u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,Z5988,Z1951,Z1951⟩,⟨Z2735,Z6754,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),(R Z4409 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,Z5439,Z1377,Z1377⟩,⟨Z2083,(R Z6168 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6911,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 Z693 80),Z5019,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1605 u127 127),(R Z5637 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2254,Z6424,Z2254,Z2254⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,Z7743,(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5136 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1831,(R Z5810 u127 127),Z1831,Z1831⟩,⟨Z2560,Z6634,Z2560,Z2560⟩⟩,⟨⟨Z296,Z4084,Z296,Z296⟩,⟨Z1222,(R Z5277 u109 109),Z1222,Z1222⟩,⟨Z1976,Z6026,Z1976,Z1976⟩,⟨(R u126 Z2803 126),Z6814,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4636 u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u12 Z1400 12),(R (R Z5485 u109 109) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6224,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7042 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5059 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R Z5669 u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2290 u76 76),Z6464,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3430,Z7254,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7771,(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5154 u20 20) u84 84) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1857,(R (R (R Z5836 u109 109) u120 120) u127 127),Z1857,Z1857⟩,⟨Z2632,Z6686,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4168 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5381 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),Z6076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2839,Z6858,Z2839,Z2839⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4906 u20 20) u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1461,(R Z5524 u109 109),Z1461,Z1461⟩,⟨Z2210,Z6352,Z2210,Z2210⟩,⟨(R u126 Z3207 126),(R Z7103 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5077 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5698,Z1734,Z1734⟩,⟨(R u126 Z2394 126),Z6504,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7287,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5174 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1894,(R Z5871 u127 127),Z1894,Z1894⟩,⟨Z2656,(R Z6731 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z4308,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5416 u120 120) u127 127),Z1341,Z1341⟩,⟨Z2053,(R Z6126 u74 74),Z2053,Z2053⟩,⟨Z2888,(R Z6888 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z623,Z4940,Z623,Z623⟩,⟨Z1560,(R Z5561 u109 109),Z1560,Z1560⟩,⟨Z2236,Z6384,Z2236,Z2236⟩,⟨Z3317,(R Z7154 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1760,(R Z5749 u127 127),Z1760,Z1760⟩,⟨Z2426,Z6544,Z2426,Z2426⟩,⟨Z3566,Z7568,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7647,(R u1 Z13 1)⟩,⟨Z956,(R (R Z5121 u20 20) u84 84),Z956,Z956⟩,⟨Z1814,(R Z5788 u127 127),Z1814,Z1814⟩,⟨(R Z2501 u128 128),Z6602,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z259,Z3839,Z259,Z259⟩,⟨(R u71 Z1175 71),Z5223,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1960,Z5996,Z1960,Z1960⟩,⟨(R (R Z2744 u54 54) u61 61),Z6758,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4420 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R Z5453 u127 127),Z1384,Z1384⟩,⟨(R u57 Z2100 57),Z6188,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z6961,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5041 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5649 u127 127),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u12 Z2260 12),Z6432,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3378,Z7228,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7748,(R u65 Z30 65)⟩,⟨Z1051,(R (R Z5141 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1842 u52 52),(R (R Z5815 u120 120) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6642,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4125 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5295 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),Z6036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z6835,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,(R (R Z4648 u109 109) u127 127),Z535,Z535⟩,⟨(R Z1416 u20 20),(R Z5493 u127 127),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨(R u121 Z3059 121),(R Z7047 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5064 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1695 65),Z5673,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2294 u76 76),Z6472,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3443,Z7262,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,Z7800,(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5158 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u116 Z1861 116),(R Z5844 u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2640 116),Z6700,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R Z5389 u127 127),Z1288,Z1288⟩,⟨(R u71 Z2022 71),Z6088,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,Z6864,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4911 u20 20) u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1485,(R Z5534 u109 109),Z1485,Z1485⟩,⟨Z2220,Z6360,Z2220,Z2220⟩,⟨(R u64 Z3221 64),(R Z7117 u74 74),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5081 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5704 u127 127),Z1743,Z1743⟩,⟨Z2404,Z6512,Z2404,Z2404⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3786,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1918 u109 109),(R Z5958 u74 74),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2665,(R Z6737 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),(R Z4340 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,Z5420,Z1352,Z1352⟩,⟨Z2057,(R Z6136 u74 74),Z2057,Z2057⟩,⟨(R u57 Z2946 57),(R Z6892 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4950,Z631,Z631⟩,⟨Z1574,(R Z5576 u127 127),Z1574,Z1574⟩,⟨Z2240,Z6398,Z2240,Z2240⟩,⟨Z3321,(R Z7169 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z907,(R (R Z5098 u20 20) u84 84),Z907,Z907⟩,⟨Z1764,Z5759,Z1764,Z1764⟩,⟨(R Z2449 u109 109),Z6554,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3572,Z7589,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z7688,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5125 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,(R (R Z5795 u109 109) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2535 121),Z6612,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1197,(R Z5232 u120 120),Z1197,Z1197⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨Z2757,Z6769,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),Z4554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5463 u127 127),Z1388,Z1388⟩,⟨(R u121 Z2119 121),Z6200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6995,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5050 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),Z5654,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7753,(R u65 Z34 65)⟩,⟨Z1073,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1073,Z1073⟩,⟨Z1848,(R (R Z5822 u109 109) u127 127),Z1848,Z1848⟩,⟨(R u116 Z2598 116),Z6654,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4132 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),(R (R Z5311 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6842,Z2826,Z2826⟩⟩,⟨⟨(R Z543 u76 76),(R Z4684 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1433,(R Z5502 u127 127),Z1433,Z1433⟩,⟨(R Z2188 u74 74),Z6264,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u116 Z3117 116),(R Z7055 u74 74),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5068 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1703 65),(R Z5680 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6484,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z7267,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,Z7824,(R u65 Z71 65)⟩,⟨Z1115,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1115,Z1115⟩,⟨Z1866,(R Z5849 u127 127),Z1866,Z1866⟩,⟨(R u116 Z2645 116),Z6717,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1312 u58 58),(R Z5400 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2031,(R Z6102 u74 74),Z2031,Z2031⟩,⟨(R (R Z2872 u120 120) u127 127),Z6870,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z603,(R (R Z4916 u20 20) u84 84),Z603,Z603⟩,⟨(R Z1496 u94 94),(R Z5541 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2225,Z6368,Z2225,Z2225⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7129 u74 74),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5085 u20 20) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5718,Z1750,Z1750⟩,⟨Z2411,Z6520,Z2411,Z2411⟩,⟨Z3524,Z7359,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3805,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1922 u109 109),Z5966,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u116 Z2706 116),(R Z6741 u74 74),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4384,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1364,Z5424,Z1364,Z1364⟩,⟨Z2071,(R Z6144 u74 74),Z2071,Z2071⟩,⟨(R u121 Z2951 121),(R Z6896 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z650 u109 109),Z4962,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1580,(R Z5581 u120 120),Z1580,Z1580⟩,⟨Z2244,Z6406,Z2244,Z2244⟩,⟨Z3326,Z7182,Z3326,Z3326⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5105 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1779,Z5770,Z1779,Z1779⟩,⟨(R (R Z2453 u109 109) u127 127),Z6566,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3606,Z7593,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7738,(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5131 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1823,(R Z5801 u127 127),Z1823,Z1823⟩,⟨(R u121 Z2544 121),Z6620,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,(R (R Z3903 u20 20) u84 84),Z292,Z292⟩,⟨Z1206,Z5261,Z1206,Z1206⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨Z2766,Z6808,Z2766,Z2766⟩⟩,⟨⟨(R u12 Z453 12),(R Z4619 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1392,(R Z5473 u109 109),Z1392,Z1392⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z7026,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5055 u120 120) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5662 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2279,Z6452,Z2279,Z2279⟩,⟨Z3422,Z7249,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7760,(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5150 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u116 Z1852 116),(R (R Z5831 u109 109) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2611,Z6670,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4151 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2007 71),Z6062,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2832,Z6847,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4725 u120 120) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5510,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨(R u126 Z3197 126),(R Z7087 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1723,(R Z5690 u120 120),Z1723,Z1723⟩,⟨(R u126 Z2388 126),Z6496,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1879,(R (R Z5861 u120 120) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2649 116),Z6723,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4264,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1336 u94 94),(R Z5411 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2044,(R Z6116 u74 74),Z2044,Z2044⟩,⟨(R (R Z2876 u120 120) u127 127),Z6882,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z615,Z4922,Z615,Z615⟩,⟨Z1553,(R Z5548 u120 120),Z1553,Z1553⟩,⟨Z2232,Z6376,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7134 u74 74),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z864,(R (R Z5089 u20 20) u84 84),Z864,Z864⟩,⟨Z1756,Z5732,Z1756,Z1756⟩,⟨Z2417,Z6534,Z2417,Z2417⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5187 u20 20) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6747 u74 74),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4396,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1372,(R Z5430 u127 127),Z1372,Z1372⟩,⟨(R Z2079 u120 120),(R Z6154 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4995,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),(R Z5628 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u12 Z2249 12),Z6416,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,Z7211,Z3352,Z3352⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5110 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1790,(R Z5776 u120 120),Z1790,Z1790⟩,⟨(R (R Z2476 u16 16) u46 46),Z6574,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3611,Z7601,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7613,(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R (R Z5117 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,Z5784,Z1805,Z1805⟩,⟨(R u80 Z2493 80),Z6588,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1953,Z5990,Z1953,Z1953⟩,⟨Z2738,Z6755,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z392 1),(R Z4412 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5442 u127 127),Z1378,Z1378⟩,⟨(R u57 Z2086 57),Z6172,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6912,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5020 u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R u12 Z2255 12),Z6426,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,Z7744,(R u65 Z27 65)⟩,⟨Z1046,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1046,Z1046⟩,⟨Z1833,(R Z5811 u120 120),Z1833,Z1833⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6636,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,(R (R Z4121 u20 20) u84 84),Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z5285 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u126 Z2806 126),Z6818,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4640 u109 109) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1406 12),(R (R Z5487 u109 109) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2163,Z6232,Z2163,Z2163⟩,⟨(R u121 Z3047 121),(R Z7043 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5060 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2291 u76 76),Z6466,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3433,Z7256,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7791,(R u1 Z44 1)⟩,⟨Z1103,(R (R Z5155 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u116 Z1858 116),(R (R Z5837 u109 109) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2634 u52 52),Z6688,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4171 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R Z5382 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),Z6080,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2842,Z6859,Z2842,Z2842⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4907 u20 20) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5527,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7107 u74 74),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5078 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,(R Z5699 u120 120),Z1735,Z1735⟩,⟨(R Z2396 u109 109),Z6506,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,Z7289,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1895,(R (R Z5872 u120 120) u127 127),Z1895,Z1895⟩,⟨Z2657,(R Z6734 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z4313,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1346,(R Z5417 u127 127),Z1346,Z1346⟩,⟨Z2054,(R Z6128 u74 74),Z2054,Z2054⟩,⟨(R u64 Z2898 64),(R Z6889 u74 74),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z625,Z4941,Z625,Z625⟩,⟨Z1565,(R Z5562 u109 109),Z1565,Z1565⟩,⟨Z2237,Z6386,Z2237,Z2237⟩,⟨Z3318,(R Z7158 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z895,(R (R Z5095 u20 20) u84 84),Z895,Z895⟩,⟨Z1761,(R (R Z5751 u120 120) u127 127),Z1761,Z1761⟩,⟨Z2427,Z6548,Z2427,Z2427⟩,⟨Z3568,Z7577,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7649,(R u1 Z14 1)⟩,⟨Z958,(R (R Z5122 u20 20) u84 84),Z958,Z958⟩,⟨Z1815,(R Z5791 u109 109),Z1815,Z1815⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3840,Z267,Z267⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨Z2748,Z6759,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5457,Z1385,Z1385⟩,⟨(R u57 Z2102 57),Z6190,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),Z6978,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5046 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5650 u120 120),Z1637,Z1637⟩,⟨(R u12 Z2261 12),Z6434,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3380,Z7234,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7749,(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5142 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1845,(R Z5818 u109 109),Z1845,Z1845⟩,⟨(R u116 Z2587 116),Z6644,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4127 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5296,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z6040,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),Z6839,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z538,Z4652,Z538,Z538⟩,⟨Z1421,Z5495,Z1421,Z1421⟩,⟨(R Z2185 u74 74),Z6252,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z3060 121),(R Z7048 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1698 65),(R Z5677 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2308,Z6476,Z2308,Z2308⟩,⟨Z3445,Z7264,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,Z7808,(R u65 Z65 65)⟩,⟨Z1109,(R (R Z5160 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1862,(R Z5846 u127 127),Z1862,Z1862⟩,⟨(R u116 Z2642 116),Z6708,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1302,(R Z5390 u109 109),Z1302,Z1302⟩,⟨(R u71 Z2023 71),Z6092,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2851,Z6865,Z2851,Z2851⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨Z1487,Z5537,Z1487,Z1487⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨Z3231,(R Z7118 u74 74),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5082 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5706 u120 120) u127 127),Z1744,Z1744⟩,⟨Z2406,Z6514,Z2406,Z2406⟩,⟨Z3519,Z7354,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3789,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1919 u109 109),(R Z5960 u74 74),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2694 116),(R Z6738 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4348,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z5421,Z1355,Z1355⟩,⟨Z2061,(R Z6138 u74 74),Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6893 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z646,(R Z4951 u127 127),Z646,Z646⟩,⟨Z1577,Z5577,Z1577,Z1577⟩,⟨Z2241,Z6400,Z2241,Z2241⟩,⟨Z3322,(R Z7171 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z908,(R (R (R Z5099 u20 20) u84 84) u120 120),Z908,Z908⟩,⟨Z1765,(R Z5760 u127 127),Z1765,Z1765⟩,⟨(R (R Z2450 u109 109) u127 127),Z6556,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3585,Z7590,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,Z7692,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z5798,Z1819,Z1819⟩,⟨(R u121 Z2538 121),Z6614,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z271,Z3868,Z271,Z271⟩,⟨Z1202,(R Z5234 u127 127),Z1202,Z1202⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨Z2758,Z6794,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R Z4592 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨(R u121 Z2123 121),Z6204,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6996,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5051 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5655 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2273,Z6446,Z2273,Z2273⟩,⟨Z3386,Z7244,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7754,Z35⟩,⟨Z1074,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1074,Z1074⟩,⟨Z1849,(R (R Z5827 u109 109) u127 127),Z1849,Z1849⟩,⟨(R u116 Z2599 116),Z6656,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4136 u20 20) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1248 57),Z5313,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,Z6843,Z2827,Z2827⟩⟩,⟨⟨(R Z544 u76 76),(R Z4706 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5503 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨(R Z3120 u128 128),(R Z7083 u74 74),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5069 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1704 65),(R Z5682 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6490,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z7268,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3758,Z7831,(R Z87 u74 74)⟩,⟨Z1118,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1118,Z1118⟩,⟨Z1871,(R Z5850 u120 120),Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6718,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5401,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2038,(R Z6104 u74 74),Z2038,Z2038⟩,⟨(R (R Z2873 u120 120) u127 127),Z6874,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z606,(R (R Z4917 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1497 u94 94),(R Z5543 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7130 u74 74),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5086 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z5722 u120 120),Z1752,Z1752⟩,⟨Z2412,Z6524,Z2412,Z2412⟩,⟨Z3534,Z7392,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3806,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1923 u109 109),Z5968,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6742 u74 74),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4388,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1365,Z5426,Z1365,Z1365⟩,⟨Z2074,(R Z6148 u74 74),Z2074,Z2074⟩,⟨(R u121 Z2952 121),(R Z6897 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4991,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1582,(R Z5583 u127 127),Z1582,Z1582⟩,⟨Z2245,Z6408,Z2245,Z2245⟩,⟨Z3327,Z7184,Z3327,Z3327⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5106 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1787,(R Z5771 u120 120),Z1787,Z1787⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,⟨Z3608,Z7594,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7740,(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5132 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1825,(R Z5806 u127 127),Z1825,Z1825⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,(R (R Z4052 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1207 u20 20),(R Z5267 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1973,Z6016,Z1973,Z1973⟩,⟨Z2767,Z6810,Z2767,Z2767⟩⟩,⟨⟨(R u12 Z456 12),(R Z4620 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨(R (R Z2157 u46 46) u58 58),Z6216,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7037 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5056 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5663,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2280,Z6456,Z2280,Z2280⟩,⟨Z3425,Z7250,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7762,(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5151 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1853,(R (R Z5832 u109 109) u120 120),Z1853,Z1853⟩,⟨Z2613,Z6672,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4152 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5374 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2010 71),Z6064,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2834,Z6852,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4728 u120 120) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1447,(R Z5513 u109 109),Z1447,Z1447⟩,⟨Z2200,Z6284,Z2200,Z2200⟩,⟨(R u126 Z3198 126),(R Z7090 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5073 u20 20) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1724,Z5691,Z1724,Z1724⟩,⟨(R u126 Z2390 126),Z6498,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3495,Z7279,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1885,(R Z5863 u120 120),Z1885,Z1885⟩,⟨Z2651,Z6725,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),Z4276,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5412 u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2047,(R Z6118 u74 74),Z2047,Z2047⟩,⟨(R Z2877 u127 127),(R Z6884 u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z618,Z4923,Z618,Z618⟩,⟨Z1554,(R Z5551 u109 109),Z1554,Z1554⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7136 u74 74),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z882,(R (R Z5091 u20 20) u84 84),Z882,Z882⟩,⟨Z1757,(R Z5735 u120 120),Z1757,Z1757⟩,⟨Z2418,Z6536,Z2418,Z2418⟩,⟨Z3550,Z7524,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5188 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6751,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4402,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨(R Z2080 u120 120),(R Z6156 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5001 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1602 u127 127),(R (R Z5629 u109 109) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2251 12),Z6418,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩,⟨⟨Z917,(R (R Z5111 u20 20) u84 84),Z917,Z917⟩,⟨Z1791,(R Z5778 u127 127),Z1791,Z1791⟩,⟨(R u80 Z2484 80),Z6576,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3613,Z7602,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45354 ok45354)
