import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080963975187660854) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1117018059967332404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 8781650052977196253192) (lf 5839167571) (lf 5839167571)) (lf 7986667575)) (node (node (lf 9731907717) (lf 1117019160485757030) (lf 9731907717) (lf 9731907717)) (node (lf 3959857203) (lf 16643981370) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 8781650055176219508748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 10134659219) (lf 15435874332) (lf 10134659219) (lf 10134659219)) (node (lf 105015575691422) (lf 9150566962934502342742) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338081) (lf 972862187813208090) (lf 6510338081) (lf 6510338081)) (lf 3391829)) (node (node (lf 18143888187405) (lf 1117019159478976552) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899512329) (lf 675614713043927048) (lf 4899512329) (lf 4899512329)) (node (lf 16644882660) (lf 7969822193439333613606) (lf 16644882660) (lf 16644882660)) (lf 9328558108))) (node (node (node (lf 1335429) (lf 123151745351691) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 8486457137089800208438) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 5682272791614206427148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162371)) (node (node (lf 79174300680324) (lf 3490021404) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638307581975) (lf 14362001480) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498056) (lf 882786895388737556) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178801)) (node (node (lf 14295408787) (lf 4832264232) (lf 14295408787) (lf 14295408787)) (node (lf 15235342531) (lf 126458467762266) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 8191183115727181119514) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 12819095703) (lf 123151745351724) (lf 12819095703) (lf 12819095703)) (node (lf 129207314800843) (lf 828737101985218568) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 8191327243009885143088) (lf 130857656139946) (lf 130857656139946)) (lf 100059182333963))) (node (node (node (lf 4630585349) (lf 1008922874092453972) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 855760899175350284) (lf 117112082825364) (lf 117112082825364)) (lf 3326217)) (node (node (lf 1302667) (lf 4832313372) (lf 1302667) (lf 1302667)) (node (lf 135801968320663) (lf 8855401037858544992332) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558295504352788506) (lf 7231952420594004721684) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 118209782210711) (lf 136347495383080) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 131956831289446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 999907975236206624) (lf 15369789605) (lf 15369789605)) (lf 3359083)) (node (node (lf 11476967587) (lf 15033172012) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 6789149491433807593480) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411994799) (lf 8191327255104513048646) (lf 131407411994799) (lf 131407411994799)) (lf 1105960))) (node (node (node (lf 7231862348606289805445) (lf 14630871130) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 14227767354) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 7969759128750899150860) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 3288473609) (lf 14227767324) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 9150548947436481200212) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 8191120063133374562326) (lf 123710025195735) (lf 123710025195735)) (lf 3260743)) (node (node (lf 118759605059720) (lf 1026937269984591912) (lf 118759605059720) (lf 118759605059720)) (node (lf 98531217785703672605851654) (lf 8190984947447971807240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 7305739405685070168100) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 15302172834) (lf 117653516124212) (lf 15302172834) (lf 15302172834)) (node (lf 14966972615) (lf 7969822176946659196936) (lf 14966972615) (lf 14966972615)) (lf 811059) (lf 119856096297012)))) (node (node (node (node (lf 548869) (lf 136348502523962) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 15704342580) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 352267) (lf 16107044875) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 13690830920) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 6125012668180596998164) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 10403111059) (lf 16643981340) (lf 10403111059) (lf 10403111059)) (node (lf 1515697) (lf 8855464093750886432854) (lf 1515697) (lf 1515697)) (node (lf 794657) (lf 8191093043734633545754) (lf 794657) (lf 794657)) (lf 3539285)) (node (node (lf 2214846487) (lf 16107044904) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 7305793449980110340134) (lf 61030076801099) (lf 61030076801099)) (lf 116557561364508))) (node (node (node (lf 1597575) (lf 128652189450312) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 8855401025763917086774) (lf 129204361715875) (lf 129204361715875)) (node (lf 1531272257522516036) (lf 6272586616372495335436) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227907)) (node (node (lf 253969) (lf 117653515894812) (lf 253969) (lf 253969)) (node (lf 105015777091763) (lf 1117015860944044104) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 6789140490831622602772) (lf 14564384981) (lf 14564384981)) (lf 3375413)) (node (node (lf 10256632915856606773254) (lf 123151745187880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 747687700647411744) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 10625756950164884652048) (lf 13690830892) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058124478226456714) (lf 972852292208558088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 7453367412465659838520) (lf 1957999) (lf 1957999)) (lf 117656804573224))) (node (node (node (lf 2483200005) (lf 1117009264881107028) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 116553870278714) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 6125057699778824273932) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 1433735) (lf 475164) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 7453376399873705295892) (lf 120410684874907) (lf 120410684874907)) (lf 3244351)) (node (node (lf 14563860629) (lf 117653516124200) (lf 14563860629) (lf 14563860629)) (node (lf 1026937276964839618) (lf 136355548954736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 7010510435711887654948) (lf 1892455) (lf 1892455)) (lf 3244399)) (node (node (lf 12013854883) (lf 16107044908) (lf 12013854883) (lf 12013854883)) (node (lf 647239) (lf 7453232278088559411208) (lf 647239) (lf 647239)) (lf 1080995317913600174) (lf 9060286508))) (node (node (node (lf 319495) (lf 1080987064931844192) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 14362001466) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 7231952416195958210572) (lf 135804250415303) (lf 135804250415303)) (lf 3162395)) (node (node (lf 401425) (lf 1080981565829988380) (lf 401425) (lf 401425)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162911) (lf 8191183113528157863958) (lf 123710025162911) (lf 123710025162911)) (lf 3162443)) (node (node (lf 50031738740763) (lf 1008923970718318632) (lf 50031738740763) (lf 50031738740763)) (node (lf 963883583311200390) (lf 6051198663690790535176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 7305766427282834440228) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 15302172804) (lf 954875276826345524) (lf 15302172804) (lf 15302172804)) (node (lf 6510207049) (lf 7305766411889671651336) (lf 6510207049) (lf 6510207049)) (lf 2023635) (lf 136348770959412)))) (node (node (node (node (lf 548875) (lf 112155286896647) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 1116992771199549494) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698586323) (lf 6789068428839538032652) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 1400971) (lf 2953117724) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 1053958868151468104) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287348809) (lf 7231817312605183361044) (lf 53332287348809) (lf 53332287348809)) (lf 3162411)) (node (node (lf 14161240211) (lf 112155286667304) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 126458199326806) (lf 5033730115) (lf 5033730115)) (node (lf 15101313240) (lf 6494019610548032061466) (lf 15101313240) (lf 15101313240)) (lf 3178841)) (node (node (lf 4228112411) (lf 426028) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 8191029983444245594120) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 7969786166841337839658) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 123154631229468))) (node (node (node (lf 1335443) (lf 1008918475777507404) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 119858981978166) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522401300) (lf 7231817308207136849932) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326211)) (node (node (lf 647199) (lf 360476) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 15435874376) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 6789149498030877360148) (lf 16711885013) (lf 16711885013)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 1008906378532012072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 126458870415456) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 891802890870751264) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 1297089471455658000) (lf 1117009263874179116) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5167996997) (lf 6493992579054663139336) (lf 5167996997) (lf 5167996997)) (node (lf 61030076833839) (lf 7969903268128231079992) (lf 61030076833839) (lf 61030076833839)) (lf 125353654517800))) (node (node (node (lf 11074084997) (lf 1035945571099918422) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 589882) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907527) (lf 7305649320498383061004) (lf 65427317907527) (lf 65427317907527)) (lf 3244303)) (node (node (lf 1695919) (lf 136347495497756) (lf 1695919) (lf 1695919)) (node (lf 31339772813353) (lf 128656551526476) (lf 31339772813353) (lf 31339772813353)) (node (lf 120410617757850) (lf 7010456384819777716246) (lf 120410617757850) (lf 120410617757850)) (lf 3547567)) (node (node (lf 12416360585) (lf 136347495497768) (lf 12416360585) (lf 12416360585)) (node (lf 8412670172895966150788) (lf 630578716770140168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 7010528450110397169700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 1035927976698888244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 6789194527430081380360) (lf 6375989323) (lf 6375989323)) (lf 925807) (lf 119852807585799))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1368199) (lf 1368199)) (node (lf 91882494582086001678942224) (lf 1117015860944044090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 8191183108030599725068) (lf 122609976631447) (lf 122609976631447)) (lf 3375389)) (node (node (lf 96766755176584) (lf 1026943867054456860) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638576148527) (lf 8486529211176512684116) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708973726) (lf 8191246163922941165590) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457357)) (node (node (lf 86871821664394) (lf 1053962166686400552) (lf 86871821664394) (lf 86871821664394)) (node (lf 8486466157489704943750) (lf 6789068426640514777096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 6789167522324991524902) (lf 131407143297191) (lf 131407143297191)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 1008922871206674484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096329) (lf 7453367386077380771848) (lf 7584096329) (lf 7584096329)) (lf 1728691) (lf 100064618414134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 12214403126) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430134467) (lf 7453151215494289850380) (lf 14430134467) (lf 14430134467)) (lf 136905708208312)) (node (node (lf 80999653353768227677749252) (lf 123151745089564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 1008923970718318664) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 747678904554356756) (lf 66526963769429) (lf 66526963769429)) (lf 3375405)) (node (node (lf 46732801187861) (lf 123151745122344) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7231952423892539605018) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 6375858207) (lf 136347495383084) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 7305604282303086018568) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 8191327239711350259754) (lf 131407411962027) (lf 131407411962027)) (lf 229387))) (node (node (node (lf 1089541) (lf 13691347020) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 738667307118886924) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 1187975) (lf 1008906378532012060) (lf 1187975) (lf 1187975)) (node (lf 100617327796375) (lf 16107044936) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 7231889370199221420052) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 14429708439) (lf 4832313384) (lf 14429708439) (lf 14429708439)) (node (lf 97926681115943860034904068) (lf 131956428636256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603336999258325028) (lf 882806686598234144) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 6644080675) (lf 1008926169741606956) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 7305649318299359805448) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090855) (lf 7969885257028256448574) (lf 132507192090855) (lf 132507192090855)) (lf 131950455947304))) (node (node (node (lf 13221601413) (lf 14362001419) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 963886874261880890) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 7453232280287582666764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195157)) (node (node (lf 2214731789) (lf 963886874261880860) (lf 2214731789) (lf 2214731789)) (node (lf 1405154423445291048) (lf 8265105231896812109908) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 53332690001951) (lf 6272631657866327261206) (lf 53332690001951) (lf 53332690001951)) (lf 3342661)) (node (node (lf 101165137297544) (lf 1117004865827602472) (lf 101165137297544) (lf 101165137297544)) (node (lf 47834058006599) (lf 6789032397843495747592) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007335) (lf 7305703376888051138596) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 55528357437477) (lf 136347495383092) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 7010591485112017682440) (lf 7449862223) (lf 7449862223)) (lf 974947) (lf 136348502523948))) (node (node (node (lf 9740205138888510980100) (lf 1117018061242564708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686353) (lf 15301640250) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 8191246158425383026700) (lf 135804653068439) (lf 135804653068439)) (lf 3244321)) (node (node (lf 3422724115) (lf 1035953265466703900) (lf 3422724115) (lf 3422724115)) (node (lf 1432179320012783646) (lf 9150639019429028773972) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1843297) (lf 828746997589868570) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 1117015860944044072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5973286983) (lf 7453151213295266594824) (lf 5973286983) (lf 5973286983)) (node (lf 16711999717) (lf 7010591501604692099110) (lf 16711999717) (lf 16711999717)) (lf 112159246352395)) (node (node (lf 88859811120685952352403462) (lf 1117012562409111604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716463577138528272) (lf 7969885227341442498568) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 8121147479) (lf 981884783653765174))))) (node (node (node (node (node (lf 90117) (lf 12214951990) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 15301640244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 79174032212100) (lf 1117021359777448042) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187619) (lf 954875276826345544) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 7305586274501646270484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 10403094675) (lf 1117021358502264860) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 119861129461846) (lf 1564857) (lf 1564857)) (node (lf 6510338081) (lf 6272631660065350516762) (lf 6510338081) (lf 6510338081)) (lf 3424597)) (node (node (lf 1279038238836817932) (lf 15435874344) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166948361) (lf 6051207670890045292552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644964582) (lf 8191183122324250886182) (lf 16644964582) (lf 16644964582)) (lf 100064886702108))) (node (node (node (lf 1597573) (lf 125353386082376) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 9150539923744552026166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 8191029985643268849676) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 918813498284261508) (lf 4832198684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 1008926169741606984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987481672) (lf 891794094777696276) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244337)) (node (node (lf 14295408773) (lf 112155286732840) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 9150639022727563657306) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 8781478926086960513050) (lf 15772459235) (lf 15772459235)) (lf 3490139)) (node (node (lf 14966579351) (lf 136347495497772) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 882780298318970888) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 7969849224932702535736) (lf 130857655943338) (lf 130857655943338)) (lf 100064886702120))) (node (node (node (lf 1409392645) (lf 1026937272333533268) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 882782497342226444) (lf 118761551593620) (lf 118761551593620)) (lf 3178765)) (node (node (lf 1433739) (lf 112155286781980) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 9150548943038434689100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 7305739396888977145876) (lf 122610245066955) (lf 122610245066955)) (lf 3506491)) (node (node (lf 7896026205551422750854) (lf 475176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289221) (lf 136354877866086) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 6272640672762163413028) (lf 125909316706469) (lf 125909316706469)) (lf 3391851)) (node (node (lf 12013838499) (lf 1117018059967332396) (lf 12013838499) (lf 12013838499)) (node (lf 13758922892) (lf 7010510420318724866056) (lf 13758922892) (lf 13758922892)) (lf 1080995317913796814) (lf 327691))) (node (node (node (lf 1105927) (lf 1026943869403299936) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 1026938369496236090) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 7305703363693911605260) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 139273) (lf 981902372551442460) (lf 139273) (lf 139273)) (node (lf 2039993) (lf 117661971955796) (lf 2039993) (lf 2039993)) (node (lf 123710025195727) (lf 8191147084731138834454) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)) (node (node (lf 118759605043336) (lf 1080980466318344232) (lf 118759605043336) (lf 118759605043336)) (node (lf 98531217821735768226848774) (lf 5534689829625983565832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781927) (lf 7969822192339821985828) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 125355399856260) (lf 123151745351732) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 8191183105831576469512) (lf 16040714439) (lf 16040714439)) (lf 679987) (lf 123154631229492)))) (node (node (node (node (lf 548871) (lf 136348770959418) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 16107044916) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151171) (lf 6124985642184786214924) (lf 5839151171) (lf 5839151171)) (lf 16577781943)) (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 963886874261880904) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 6272586620770541846548) (lf 53332287348821) (lf 53332287348821)) (lf 3326247)) (node (node (lf 12013723795) (lf 100059182366760) (lf 12013723795) (lf 12013723795)) (node (lf 12752191664) (lf 9150611998930776129622) (lf 12752191664) (lf 12752191664)) (node (lf 15101313240) (lf 6272640667264605274138) (lf 15101313240) (lf 15101313240)) (lf 3359063)) (node (node (lf 4228128799) (lf 16643981352) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 7231799291609604079624) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7969885243834116915238) (lf 61030076604459) (lf 61030076604459)) (lf 117656804573212))) (node (node (node (lf 1204363) (lf 131950455947336) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 9150548930943806783542) (lf 95668988559498) (lf 95668988559498)) (node (lf 1531272257522515988) (lf 6493947545257412608012) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260675)) (node (node (lf 385041) (lf 123151745122332) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 15033172040) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 7231862348601457147924) (lf 15101272279) (lf 15101272279)) (lf 3391797)) (node (node (lf 10256777031044682629126) (lf 136347495333928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 42336097181763) (lf 9150612004428334268512) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007363) (lf 765702099425329184) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 1297089471455674396) (lf 963886874261880876) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8634058123378647646346) (lf 999873890375434248) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 7453376419664914595896) (lf 62129856929895) (lf 62129856929895)) (lf 119856096297000))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 117653516124218) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 6272631652368769122316) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 1695879) (lf 112155286896668) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 125358016593996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 7969885233938512265236) (lf 122060489244874) (lf 122060489244874)) (lf 3277119)) (node (node (lf 12416376969) (lf 123151745351720) (lf 12416376969) (lf 12416376969)) (node (lf 954875284410613892) (lf 5460866824533992112136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365639) (lf 7305658340891777351716) (lf 61029808365639) (lf 61029808365639)) (lf 3260783)) (node (node (lf 15235080355) (lf 16643981356) (lf 15235080355) (lf 15235080355)) (node (lf 778319) (lf 7969741112153366380552) (lf 778319) (lf 778319)) (lf 1080995317645164718) (lf 9328721964))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 26941055115281) (lf 1026940568519524410) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441649815) (lf 7305739392490930634764) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 9731940489) (lf 1117010363385823260) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 8486511196778003169364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099679) (lf 7305766419586253045782) (lf 122610245099679) (lf 122610245099679)) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 1026938369496236072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035941177349128326) (lf 6124985639985762959368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7305793448880598712356) (lf 127008828350631) (lf 127008828350631)) (lf 3539321)) (node (node (lf 1368103) (lf 1117004865827602484) (lf 1368103) (lf 1368103)) (node (lf 6510190665) (lf 7969849198544423469064) (lf 6510190665) (lf 6510190665)) (lf 2023603) (lf 1105972)))) (node (node (node (node (lf 286739) (lf 112159514787912) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 1008906378532159542) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916739) (lf 7010429357724455305228) (lf 14295916739) (lf 14295916739)) (lf 1693419988264353848)) (node (node (lf 1663115) (lf 3489988636) (lf 1663115) (lf 1663115)) (node (lf 11363446580124630417428) (lf 1080980466318344264) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769431) (lf 7305604288900155785236) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 116553870049320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 9150639020528540401750) (lf 5033746499) (lf 5033746499)) (node (lf 1843416) (lf 6789167515727921758234) (lf 1843416) (lf 1843416)) (lf 3211609)) (node (node (lf 6375596059) (lf 1026920777309929516) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 693629111553441800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 7969822195638356869162) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 128652189450268))) (node (node (node (lf 1597587) (lf 1035940073541779532) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8486511180285328752694) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 7305604284502109274124) (lf 119311307530437) (lf 119311307530437)) (lf 3350935)) (node (node (lf 647215) (lf 125351036878876) (lf 647215) (lf 647215)) (node (lf 135802102669479) (lf 1117021358502264904) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 7305658332095684329492) (lf 16711950553) (lf 16711950553)) (lf 3522869)) (node (node (lf 12282159251) (lf 1026920777309929512) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 9150639026026098540640) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 792724797103849504) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 1335331) (lf 14227767340) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 6789140484234552836104) (lf 5167996941) (lf 5167996941)) (node (lf 110620845065368920025317422) (lf 8781560007372927746104) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 126452897726504))) (node (node (node (lf 13221568645) (lf 1080981567373705302) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 954875276826345530) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 589852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 66524279136309) (lf 9150666036628746534988) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 8191048005539336503318) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178821)) (node (node (lf 14563844233) (lf 589864) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276964839556) (lf 6051162634893771505672) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 7969759141945038684196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 1351717) (lf 1116992771199516724) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 7231916385199915925512) (lf 7449731147) (lf 7449731147)) (lf 7584210993) (lf 119856096297004))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 15033172026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (lf 3490077)) (node (node (lf 1204243) (lf 1080987063388209180) (lf 1204243) (lf 1204243)) (node (lf 34638576148511) (lf 9150611997831264501844) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708908190) (lf 738675003700281370) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490125)) (node (node (lf 981871590588432522) (lf 1117012562409111592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4899528773) (lf 7010429355525432049672) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 6789194543922755797030) (lf 135805189808295) (lf 135805189808295)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 14227767348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510157841) (lf 7969876220142187741192) (lf 6510157841) (lf 6510157841)) (lf 135255098540210) (lf 918834388870463542)))) (node (node (node (node (lf 1106053) (lf 119856096297032) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 9150503894947532996662) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (lf 991345)) (node (node (lf 81000833945388945089052676) (lf 125351036780572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930791) (lf 1026938369496236104) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 765693303332274196) (lf 66526426865737) (lf 66526426865737)) (lf 3391789)) (node (node (lf 10182836931262867980292) (lf 136347495268392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235326147) (lf 123159932829786) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7305739400187512029210) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 10671579287) (lf 475180) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 738665108095631368) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 8781650071668893925418) (lf 131407411765419) (lf 131407411765419)) (lf 1138716))) (node (node (node (lf 872488965) (lf 963886877550231636) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 8855464076158700388406) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118761551708356) (lf 747674506507845644) (lf 118761551708356) (lf 118761551708356)) (lf 3227913)) (node (node (lf 1302673) (lf 1035927976698888220) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 16643981384) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 7305676346494193844244) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309881)) (node (node (lf 14429905047) (lf 112155286781992) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289283) (lf 136354475212896) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 891813885987192864) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079)) (node (node (lf 2886000675) (lf 1117012562409111596) (lf 2886000675) (lf 2886000675)) (node (lf 13758972100) (lf 7969732104954111623176) (lf 13758972100) (lf 13758972100)) (node (lf 132507192090831) (lf 7969885260326791331908) (lf 132507192090831) (lf 132507192090831)) (lf 131948911853579))) (node (node (node (lf 11074183301) (lf 14362435670) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 1008922871206674490) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 7969741114352389636108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227925)) (node (node (lf 3288473613) (lf 981901273039798300) (lf 3288473613) (lf 3288473613)) (node (lf 1405189058262908980) (lf 8412679184486756958292) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 105784551419033653416149022) (lf 6789140491931134230550) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 118757323341960) (lf 13690830888) (lf 118757323341960) (lf 118757323341960)) (node (lf 56630687899719) (lf 7231754255613330292744) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 7969786163542802956324) (lf 16577847527) (lf 16577847527)) (lf 3473779)) (node (node (lf 55528894308389) (lf 475188) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198023) (lf 7231952413996934955016) (lf 13893198023) (lf 13893198023)) (lf 974931) (lf 136348770959404))) (node (node (node (lf 79791760605864921497911300) (lf 15301640203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131953275027600) (lf 15435874362) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804116066455) (lf 8191264172823892541452) (lf 135804116066455) (lf 135804116066455)) (lf 3277089)) (node (node (lf 5570207763) (lf 1117018059967332380) (lf 5570207763) (lf 5570207763)) (node (lf 1432179319744348190) (lf 128657088397396) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6510338137) (lf 855768595756744730) (lf 6510338137) (lf 6510338137)) (lf 3260753)) (node (node (lf 18143888236565) (lf 15033172008) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528713) (lf 7969660047360073564168) (lf 4899528713) (lf 4899528713)) (node (lf 16712081639) (lf 7231952430489609371686) (lf 16712081639) (lf 16712081639)) (lf 123154362793995)) (node (node (lf 127005875298467) (lf 14630469684) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473472877428752) (lf 8191246156226359771144) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 8121147447) (lf 1008906381149601846))))) (node (node (node (node (node (lf 155653) (lf 9328721978) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 15435874356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 5682263784414951669772) (lf 5704933443) (lf 5704933443)) (lf 16712130775)) (node (node (lf 106507) (lf 15704612970) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 981896874993221704) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 693635708623208468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 12013707411) (lf 15704342556) (lf 12013707411) (lf 12013707411)) (node (lf 1564849) (lf 9150593984532266614870) (lf 1564849) (lf 1564849)) (node (lf 6510288929) (lf 6493992588950267789338) (lf 6510288929) (lf 6510288929)) (lf 3473749)) (node (node (lf 1302559) (lf 1117021358502264872) (lf 1302559) (lf 1302559)) (node (lf 5973286921) (lf 6124994647185017716744) (lf 5973286921) (lf 5973286921)) (node (lf 16644964580) (lf 8781478932684030279718) (lf 16644964580) (lf 16644964580)) (lf 9328721948))) (node (node (node (lf 1204359) (lf 125353654517832) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 116560447045686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 6051225687487578062860) (lf 46734814781461) (lf 46734814781461)) (lf 3195139)) (node (node (lf 112159850864778) (lf 112155286667292) (lf 112159850864778) (lf 112159850864778)) (node (lf 93696104730989123407855638) (lf 1117012562409111624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 972858889278324756) (lf 123709622509781) (lf 123709622509781)) (lf 3309873)) (node (node (lf 116558232961156) (lf 117653515960360) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 131956025983066) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 8191246166121964421146) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 14966841503) (lf 589868) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 891787497707929608) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 8191210153817619808312) (lf 129207784521898) (lf 129207784521898)) (lf 9060286504))) (node (node (node (lf 2483134469) (lf 1035944471588290644) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 891789696731185164) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 1695883) (lf 131948912001052) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 119860458373196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 7305766418486741418004) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 10134659209) (lf 112155286896680) (lf 10134659209) (lf 10134659209)) (node (lf 125907840311429) (lf 131957099724906) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 6494001601647080685604) (lf 15369543845) (lf 15369543845)) (lf 3457387)) (node (node (lf 15235063971) (lf 15301640236) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (lf 1080995317913796782) (lf 1138728))) (node (node (node (lf 73735) (lf 1026943869671735392) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1080981565829988410) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 7969786150348663422988) (lf 135804653084887) (lf 135804653084887)) (lf 3293463)) (node (node (lf 3288604689) (lf 1008923970718318620) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115755) (lf 9150566961834990714964) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195679) (lf 7231952421693516349462) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 1269787) (lf 1117009263874179112) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 5682263782215928414216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 8191183121224739258404) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 125355399856260) (lf 136347495497780) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 8781478916191355863048) (lf 16040845519) (lf 16040845519)) (lf 1666396739890462770) (lf 125353654517812)))) (node (node (node (node (lf 155659) (lf 475147) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 16643981364) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839151123) (lf 6272559594774731063308) (lf 5839151123) (lf 5839151123)) (lf 16577650871)) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 100067571941522) (lf 1008922871206674504) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603593) (lf 6789095454835348815892) (lf 48934106603593) (lf 48934106603593)) (lf 3408169)) (node (node (lf 14161207443) (lf 3892674600) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 15101313240) (lf 6789149501329412243482) (lf 15101313240) (lf 15101313240)) (lf 3408215)) (node (node (lf 6375612447) (lf 100059182432300) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 7305586267904576503816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 8191246172719034187814) (lf 58830516477995) (lf 58830516477995)) (lf 117657073008668))) (node (node (node (lf 1335435) (lf 1105992) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 117659958689846) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544182333624451366932) (lf 6789095450437302304780) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3285391)) (node (node (lf 385035) (lf 125351036813340) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 1117018059967332424) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 7305649324896429572116) (lf 16711885015) (lf 16711885015)) (lf 3424565)) (node (node (lf 10256777044238822162438) (lf 426024) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 125359358771296) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 792723697592205344) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 10625756950164884652048) (lf 1008922871206674476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058124478159274122) (lf 1071931485487104008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 7969885253729721565240) (lf 62129856897071) (lf 62129856897071)) (lf 123154362794024))) (node (node (node (lf 9463472261) (lf 1008923973335646294) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 123151745351738) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 6789140486433576091660) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 1433759) (lf 123151745351708) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 126457528238156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 8191327227616722354196) (lf 122060489244826) (lf 122060489244826)) (lf 3309887)) (node (node (lf 14563860617) (lf 125351037042728) (lf 14563860617) (lf 14563860617)) (node (lf 1026932878448541828) (lf 5534653800828964536328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 7969741127546529169444) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 12013887651) (lf 1008906378532012084) (lf 12013887651) (lf 12013887651)) (node (lf 909391) (lf 8191102041038283653128) (lf 909391) (lf 909391)) (lf 1076488969238724782) (lf 116557292929068))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (node (lf 62125695672361) (lf 1117012562409111610) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 7453313345080875483148) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 11879456909) (lf 14362001436) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 9150593983432754987092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 7305793441184017317910) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 1117010363385823272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575395639430) (lf 6272559592575707807752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 7969885242734605287460) (lf 135805726941383) (lf 135805726941383)) (lf 3187075)) (node (node (lf 30239724216359) (lf 13690830900) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583932489) (lf 8191210127429340741640) (lf 7583932489) (lf 7583932489)) (lf 1859795) (lf 425995)))) (node (node (node (node (lf 548883) (lf 116557292929096) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 1035927976699035702) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (lf 16712130777)) (node (node (lf 1155085) (lf 100059182333980) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1117009263874179144) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7969687075554907602964) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 1220629) (lf 117653515894824) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 131955757547606) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7010528444612839030810) (lf 1859683) (lf 1859683)) (lf 3227993)) (node (node (lf 4228112407) (lf 1116992771199516716) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 6789095448238279049224) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 8781478934883053535274) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348502523932))) (node (node (node (lf 1597603) (lf 1117004866834595916) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 8855446061760190873654) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 7969687071156861091852) (lf 119311307530389) (lf 119311307530389)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 136347495333916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 15704342600) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570708) (lf 8191102047635353419796) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359031)) (node (node (lf 14429642899) (lf 1116992771199516712) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 128657893703776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 828753594659684384) (lf 195719848542276) (lf 195719848542276)) (lf 3457381)) (node (node (lf 2617548835) (lf 1117010363385823276) (lf 2617548835) (lf 2617548835)) (node (lf 5167947789) (lf 7010501413119470108680) (lf 5167947789) (lf 5167947789)) (node (lf 13503521126143398363182) (lf 8191327247407931654200) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 126453166161960))) (node (node (node (lf 10000375941) (lf 1117010364392734806) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 1117004865827602490) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 6789149493632830849036) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 1187857) (lf 1117004865827602460) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 131955086458956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 855766396733489174) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 14564139157) (lf 954875276826345512) (lf 14564139157) (lf 14564139157)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 6789194542823244169252) (lf 16040911075) (lf 16040911075)) (lf 3359091)) (node (node (lf 55528894275619) (lf 12214255668) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (lf 16175194289) (lf 123154631229484))) (node (node (node (lf 1122313) (lf 1080989263955099748) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795094032) (lf 1080989262411497530) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 7969876222341210996748) (lf 135804653068487) (lf 135804653068487)) (lf 3178785)) (node (node (lf 1543675923) (lf 1117015860944044060) (lf 1543675923) (lf 1543675923)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926440472734) (lf 747682203089240090) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178833)) (node (node (lf 119857371897994) (lf 14630469672) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166964805) (lf 7231790284410349322248) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 7305703377987562766374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060024331)) (node (node (lf 88859811120682653817520134) (lf 1117010363385823284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583899665) (lf 8191237149027105013768) (lf 7583899665) (lf 7583899665)) (lf 2023543) (lf 954863185889493046)))) (node (node (node (node (lf 1138821) (lf 123151745351687) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 112162400469046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (lf 991329)) (node (node (lf 81000834017446539126980612) (lf 136347495235612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 1053959967663112264) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 828743699054985236) (lf 66526963769417) (lf 66526963769417)) (lf 3457325)) (node (node (lf 10182981046450943836164) (lf 360488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624729795) (lf 9150612001129799385178) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 7453313352777456877594) (lf 6913024035) (lf 6913024035)) (lf 3391835)) (node (node (lf 12819095707) (lf 116553870278700) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 747672307484590088) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7969822198936891752496) (lf 129207851638955) (lf 129207851638955)) (lf 9328558120))) (node (node (node (lf 1409359877) (lf 981901276328181844) (lf 1409359877) (lf 1409359877)) (node (lf 1351104630041640972) (lf 125356540198966) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708308) (lf 765688905285763084) (lf 118761551708308) (lf 118761551708308)) (lf 3260681)) (node (node (lf 1433745) (lf 1116992771199516700) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 9150539935839179931724) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 7231916391796985692180) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359035)) (node (node (lf 100615985488019) (lf 117653516009512) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848296484) (lf 891820483057057824) (lf 195719848296484) (lf 195719848296484)) (lf 3408231)) (node (node (lf 3422871587) (lf 14630469676) (lf 3422871587) (lf 3422871587)) (node (lf 112713499443340) (lf 8191093033839028895752) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090799) (lf 8191246189211708604484) (lf 132507192090799) (lf 132507192090799)) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 1008926172627337306) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1080980466318344250) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 8191102043237306908684) (lf 122610110882003) (lf 122610110882003)) (lf 3162391)) (node (node (lf 139277) (lf 1008922871206674460) (lf 139277) (lf 139277)) (node (lf 1515703) (lf 8634040113371674230868) (lf 1515703) (lf 1515703)) (node (lf 12913153249393756454942) (lf 7305649325995941199894) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 118759605059732) (lf 963886874261880872) (lf 118759605059732) (lf 118759605059732)) (node (lf 56630687948871) (lf 7305541231908302716936) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 7010591500505180471332) (lf 16040911047) (lf 16040911047)) (lf 3506547)) (node (node (lf 55528894341157) (lf 112155286896692) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 7305739390291907379208) (lf 14966972619) (lf 14966972619)) (lf 974899) (lf 1138732))) (node (node (node (lf 9740205152082650513412) (lf 1053968765702455398) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1117021358502264890) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8781559983183671934988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293473)) (node (node (lf 1812127763) (lf 15301640220) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 131955623329876) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018337) (lf 882790193923620890) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 18143888236557) (lf 1117018059967332392) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 8191020976244990836744) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081637) (lf 7305739406784581795878) (lf 16712081637) (lf 16712081637)) (lf 9328459804)) (node (node (lf 819750800901554310) (lf 1117015860944044084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473472877395984) (lf 8191327221019652587528) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 7986798679) (lf 1008906381418037302))))) (node (node (node (node (node (lf 286725) (lf 128652189450298) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1117021358502264884) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933395) (lf 666609712812425228) (lf 5704933395) (lf 5704933395)) (lf 16712130743)) (node (node (lf 221195) (lf 1117024658043895920) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1117004865827602504) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 6051225691885624573972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 14161191059) (lf 16107044892) (lf 14161191059) (lf 14161191059)) (node (lf 12819308721) (lf 123159664394326) (lf 12819308721) (lf 12819308721)) (node (lf 6510288929) (lf 6789140494130157486106) (lf 6510288929) (lf 6510288929)) (lf 3490133)) (node (node (lf 2214846491) (lf 15704342568) (lf 2214846491) (lf 2214846491)) (node (lf 12101460469257547055112) (lf 6493929528659879837704) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925227) (lf 8191210143922015158310) (lf 1925227) (lf 1925227)) (lf 116557292929052))) (node (node (node (lf 1335431) (lf 126452897726536) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8265105215404137693238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 6125012663782550487052) (lf 48933972254741) (lf 48933972254741)) (lf 3219847)) (node (node (lf 112159649513604) (lf 116553870049308) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 14630469704) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043093) (lf 6272631656766815633428) (lf 136903762043093) (lf 136903762043093)) (lf 3326257)) (node (node (lf 1237015) (lf 119852807651368) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 8781650062872800903194) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 1297054836638056464) (lf 1117004865827602476) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8634004080183119200394) (lf 909801896485847048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 7305793459875714990136) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 116557292929064))) (node (node (node (lf 4630618117) (lf 1080980467862077524) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 972854491231813644) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 1302663) (lf 136347495383068) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 9150593979034708475980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 7305793440084505690132) (lf 122610245001371) (lf 122610245001371)) (lf 3162431)) (node (node (lf 12416376981) (lf 116553870278696) (lf 12416376981) (lf 12416376981)) (node (lf 125908377182341) (lf 136355146301546) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 6789149506826970382372) (lf 125909249589412) (lf 125909249589412)) (lf 3162479)) (node (node (lf 11476983971) (lf 1117021358502264876) (lf 11476983971) (lf 11476983971)) (node (lf 647243) (lf 7305658325498614562824) (lf 647243) (lf 647243)) (lf 8855513644349823500462) (lf 100064886702124))) (node (node (node (lf 188423) (lf 1035951068658057312) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1117010363385823290) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 8191147079233580695564) (lf 122610110881943) (lf 122610110881943)) (lf 3326231)) (node (node (lf 270353) (lf 1026938369496236060) (lf 270353) (lf 270353)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 7305739397988488773654) (lf 123710025162959) (lf 123710025162959)) (lf 3457353)) (node (node (lf 50031738724379) (lf 14227767336) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023044291) (lf 666607513789169672) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 8781478931584518651940) (lf 131407143526599) (lf 131407143526599)) (lf 3473785)) (node (node (lf 125355399856260) (lf 589876) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998051014) (lf 7231979435594699227144) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023651) (lf 136348502523956)))) (node (node (node (node (lf 286731) (lf 1138746) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 1026920777309962294) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 6493920523659648335884) (lf 14430150867) (lf 14430150867)) (lf 1117028512710705334)) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 1026937269984591944) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426882133) (lf 7010456383720266088468) (lf 66526426882133) (lf 66526426882133)) (lf 3457321)) (node (node (lf 12013756563) (lf 4832198696) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 9150621006130030886998) (lf 4765294659) (lf 4765294659)) (node (lf 1843422) (lf 8191102050933888303130) (lf 1843422) (lf 1843422)) (lf 3490135)) (node (node (lf 2080595991) (lf 136347495333932) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 7969669054559328321544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 8191327237512327004198) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123154362794012))) (node (node (node (lf 1597579) (lf 963882479503720524) (lf 1597579) (lf 1597579)) (node (lf 128654538793098) (lf 9150566945342316298294) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531270608053633044) (lf 7010456379322219577356) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3318163)) (node (node (lf 385055) (lf 136347495268380) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 15301640264) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 8191093040436098662420) (lf 15101272277) (lf 15101272277)) (lf 3473717)) (node (node (lf 10256777044239291965446) (lf 963870381587218472) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55530505183301) (lf 9150621011627589025888) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 828752495148040224) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 1297089471455674384) (lf 1080980466318344236) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1679437) (lf 6125057697579801018376) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 8191246182614638837816) (lf 61030076833871) (lf 61030076833871)) (lf 123154631229480))) (node (node (node (lf 10000343173) (lf 1026938371845161046) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 136347495497786) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 7010501415318493364236) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 1695903) (lf 126450682888220) (lf 1695903) (lf 1695903)) (node (lf 1515577) (lf 9150639015030982262860) (lf 1515577) (lf 1515577)) (node (lf 122060489179290) (lf 693636808134836246) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 14564139159) (lf 128649974579240) (lf 14564139159) (lf 14564139159)) (node (lf 1026937276495052932) (lf 5682227753418909384712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 8191102056431446442020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 15235113123) (lf 1026920777309929524) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 7231889363602151653384) (lf 5302214727) (lf 5302214727)) (lf 1974385) (lf 116557561364524))) (node (node (node (lf 1237127) (lf 15033171979) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 14630469690) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 7969822179145682452492) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 11879456905) (lf 14630469660) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 7969885235038023893014) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342667)) (node (node (lf 85232590957989897410068490) (lf 14362001448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1035945575865442438) (lf 6493920521460625080328) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941351) (lf 8191327236412815376420) (lf 135805726941351) (lf 135805726941351)) (lf 3219847)) (node (node (lf 56628540153895) (lf 963886874261880884) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096333) (lf 7305793433487435923464) (lf 7584096333) (lf 7584096333)) (lf 1859763) (lf 1138740)))) (node (node (node (node (lf 548899) (lf 117653516124167) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 1116992771199664182) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 7305577262904345001996) (lf 14698602707) (lf 14698602707)) (lf 16711884985)) (node (node (lf 42334217805837) (lf 117653515862044) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 14227767368) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332287332425) (lf 738671705165398036) (lf 53332287332425) (lf 53332287332425)) (lf 3309867)) (node (node (lf 29139004465171) (lf 119852807585832) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624713411) (lf 136353804124246) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7010591495007622332442) (lf 6913040483) (lf 6913040483)) (lf 3277145)) (node (node (lf 6375596055) (lf 12214255660) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 7231817306008113594376) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 7969885246033140170794) (lf 131407411962059) (lf 131407411962059)) (lf 136348770959388))) (node (node (node (lf 7158066364012550996100) (lf 1117004867103031372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 8781343810401557757964) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 1187979) (lf 426012) (lf 1187979) (lf 1187979)) (node (lf 105015642841239) (lf 1117024657037197384) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 6789167512429386874900) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 12282224791) (lf 12214255656) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 9150666047623862812768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 891803990382395424) (lf 195719848542244) (lf 195719848542244)) (lf 3506533)) (node (node (lf 2885984291) (lf 14362001452) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 7231862342004387381256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503516619794991923246) (lf 7305793463174249873470) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 128652189450280))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 13690830906) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 7305658327697637818380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326223)) (node (node (lf 1140957193) (lf 13690830876) (lf 1140957193) (lf 1140957193)) (node (lf 66524279119913) (lf 136353133035596) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034775) (lf 891795194289324054) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 14564139145) (lf 1026932871938015272) (lf 14564139145) (lf 14564139145)) (node (lf 56629748359235) (lf 6493884492663606050824) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007367) (lf 7010555471708161441828) (lf 15504007367) (lf 15504007367)) (lf 3391859)) (node (node (lf 29140078370853) (lf 131948912001076) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 7969786148149640167432) (lf 7449731143) (lf 7449731143)) (lf 16175186096) (lf 131950455947308))) (node (node (node (lf 9740061023700435124228) (lf 1080989264223535204) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174686383) (lf 1117018059967332410) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 7453376395475658784780) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 1812111379) (lf 15033171996) (lf 1812111379) (lf 1812111379)) (node (lf 1432179320012849182) (lf 126458065109076) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1004422578034032798) (lf 765696601867157530) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211601)) (node (node (lf 119857170497674) (lf 1035951066443415592) (lf 119857170497674) (lf 119857170497674)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128805) (lf 7969786164642314584102) (lf 16175128805) (lf 16175128805)) (lf 100064618266635)) (node (node (lf 88859811120685952419553286) (lf 14362001460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396644405983100600336) (lf 7453376393276635529224) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 8121147495) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 123154362794056) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 8781316788803793485836) (lf 14698569875) (lf 14698569875)) (lf 925793)) (node (node (lf 112709673787525) (lf 327708) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 1117010363385823304) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 855765297221861396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3522861)) (node (node (lf 10182981059645083369476) (lf 100059182432296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14161600707) (lf 125358956118106) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 7969822186842263846938) (lf 7181459491) (lf 7181459491)) (lf 3440987)) (node (node (lf 14966579355) (lf 117653516124204) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 792708304429383688) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 7305793455477668479024) (lf 130857656139978) (lf 130857656139978)) (lf 100064618266664))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9150620988537844842550) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 828739301008474124) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293449)) (node (node (lf 1695889) (lf 12214255644) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 116561923440716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224209946) (lf 7305703368091958116372) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 118209782145171) (lf 123151745237032) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182403) (lf 136354743648356) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 972886377069330464) (lf 15369789637) (lf 15369789637)) (lf 3457383)) (node (node (lf 11208532131) (lf 1117015860944044076) (lf 11208532131) (lf 11208532131)) (node (lf 13758972044) (lf 6494001586253917896712) (lf 13758972044) (lf 13758972044)) (node (lf 131407411994831) (lf 7969903274725300846660) (lf 131407411994831) (lf 131407411994831)) (lf 136348770959400))) (node (node (node (lf 13221798021) (lf 1053962168901124186) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1117009263874179130) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 7453250294686092181516) (lf 119311441748167) (lf 119311441748167)) (lf 3211543)) (node (node (lf 2214731785) (lf 1117009263874179100) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 8855401042256591503444) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393488019486) (lf 6789149499130388987926) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 972878684649324680) (lf 1008922871206674472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98530627489893313900199942) (lf 7453115184498247565320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 7231952429390097743908) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 11074289796) (lf 116553870278708) (lf 11074289796) (lf 11074289796)) (node (lf 16040714443) (lf 7453313342881852227592) (lf 16040714443) (lf 16040714443)) (lf 811091) (lf 100064886702132))) (node (node (node (lf 9740205152083120300038) (lf 1080990363466727526) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 16107044922) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 8191327223218675843084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326241)) (node (node (lf 3422740499) (lf 1117019159478976540) (lf 3422740499) (lf 3422740499)) (node (lf 12819292319) (lf 136353669906516) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 891797393312579610) (lf 794719) (lf 794719)) (lf 3375445)) (node (node (lf 15944730714125) (lf 15301640232) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 8781316786604770230280) (lf 5973286981) (lf 5973286981)) (node (lf 16108011748) (lf 7453313359374526644262) (lf 16108011748) (lf 16108011748)) (lf 9328492572)) (node (node (lf 1035923583015338118) (lf 15033172020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 8781623031379431981064) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 1035927978913873974))))))
set_option maxRecDepth 524288 in
private def p31142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2340524173811e05ca0b8c08f02e105de047817686db01cc1b6436f80e60dba1b4c07306d137ae18e8dea82d7021c07b817b02d53c7629780368d8f1abc34ec7530d390be631b876d0d8e0be2730c0e11cc13c6e0a5830a9e330914072826e9e2f187c0d7437180e60dc278ac4f309ea1b3620b84d08d931cac3664129853e04a2342c6850ebe1b22377c6cf0ddd19a63b6866883d307a40fc4f138a0a06ba788c0511bb53c3e2ea827a9e1b0f947734f0b837e078a349c693044d37360488dcc9e1309842e6465380da014404140b58ca602d273ec0dd1cf93c1e0778f029e0b186c5924f03804e00840414f019cd2027277fc5d307f13bf60448e8a9df71b6c31b463380ca022c3198ed89df3111427b4ef78eae1cf2752cea5035d3bd61898ecc80ff019403f4e6b9cd602d2720c2491c813bce36e86eb8ede1baa778c09104aa034a1d4c0930751193603280b50c9a1db431b807b000e3b1a777c4ff09b939b60328eee8dbf02d4736812a8ca302d432686510eda1d7c31b86df1ddf01e4004835e9ddb0aec1804eeb8956144a774c0ed1dcd0eb604983ac9dcf01c412b80d29dcb0e041fb4ee39d1a06ba6f0c5cf1bc13b8627c83fc9dbf1bd41fb4edd854204a276cc3c700ca0c4c76c4edb80ca3b661bd83609dab3b5405a4ed78dea0fe276ac6510c7601ea32bc65701693b4e27c81ae9da319d40d74ecf80ca04aa766c58b07253ade2808eb69d9718ec37c4ec98c9a02d2763c1e903e51d5e3b887570bc93b1628081ae9d870194105803f00ed393e31d86a29c7738ec03f46898a020ff2094c06502521cac34481f10026001c727412980ca18fc33281289cd739ac0fb46cb8e9a1b2a760c74d0d960bea75fc5011ca702d472981ae8cdb19843364e59803202d472c86248d2f1cac34b46d78ebe1b5a372c6cf0dc93af67138e969cd339a405a4ebb80ae3ae60e081de8c9f193c05a4dd1816a37441fb4eb7816a0ff46e8cdd10c99196601e806501be05ec03c865902353ad674681a68cdf06fc3374eb380b63ac60df81de9d5f019406b809900f23ab631d864684470b9c1114eab8c3a2aaa754c40909ae12f271ac0711c693a9e04482228d7f1dc435f4ea58cc219e26ecc06d009e3762751c6fd0d9e192a741c08d01da3a0a317c62f0df93a8612b81fc8d1f1d4c3474e9f9d262d1a0d6ce55035918d631a87069c6b095c71a471d8ee21c7232ac65501691c063b887009d3b0a041484e9b85020baa74cc61b16893a5e140828e9d2b06741804e938c3a2cd232cc6590ede18e2748c3e509e51a0607586808d2702d472c86928d231db43484e8f8ebe1a12746c6790c771d7c31d4e6180d2083c7304e8b80ce02d473681309d131a8413a46bd8ee61af2322c76f0c893a1e71e82709d0b14dc722c5e51c8a1cc2741c057014139ce0448069037639cc11286831d031dbc3494e6b9cd61a1273fc0691ce539f60c3817d016a026c734c64d0eda190a340c08d009a0282319c6e50c5f02d431986568c471a0434486230c5e18dc3718e689cf7194405a4e699cd201ea73cc75f0dbd39de344872b0dc539d61ee84f69ce706ec0f9462d80ce18b2094c077000a04a2139c273016939c603381289cdf39b405a462d8c5a02d2330c75f0cc139b63308e6b8ebe1942316c62d0ca509ce32a82730d4b18bc3524e6980120d8232ec76d0cb9399e033803f01be399603b8e3b816a38ec31b466f84c601c415681fc8cc71d34337462d8c5a198c0944e4b9c961a02731c18f0251398601e80769cbf1db4340466b8ede19aa313c6450c4e397633b81a68db71db436d4e5b816a19ac72cc76f0c9d395e33a81a89cab02d4729ce3b0ce905d604781749ca3198c3a686869c9f04a403b8e4d8cba392e3b686369c9319dc723c76f0cb139163b987549bd3024c6f44e438c5e1a223a1c7710e8507a634480b50c5e19520f0c1e1004207a20bcc08f02f139060dd81f082f304240bc4e3f84de38f605a86a11c771db43264e39817638de05e83009c6b06fc0fe4e3380e2098c0df81fe9c63008c717c03503bd38b604781789c43388435e4e2b8392072c2f946358c6a1da2714c13b0591389e3b186ab8ee21aaa712c5fd06b6115a16fc60705be1862711cded006d1ad63b986b49c431dcc35447038eca1c0a70fc10f0be5387625985129c3712f470cc2eb0e471c8c39786c28e371dcc38d47598bca1c7c3b287589c2f115c70ac6ff0e171dcc38546ad8eca1ab2709c27904ee034a708c25f0455383e1a083ba9c1b0e7c1dd4e0b891a382620084289c0f007c019834a9c0b07041154e0388ee11bc08944f1863a13c2700c09307b60c741d64dff8d021db43504dfd817602fc2794dfb87c2068c23b84ee9bf31db43634df780e60dac30483689beb1b846f9c74d0cc537c61b58def8aae15842f94ded838607142f9447f8c1211fc03983db06d537ae03983db06d137a61ee83ac9bcf0f940694de5820e10826f1c5e70bda12026f0c3c707f51c963b687249bbf15fc6eec6030c31376e0368dd981de020a6ebc06d010537561fb8dd38db637463b686f49b9f096c2e544f181260f6c1d24485890a17a423f44ed89e2033c2764dcd84c208ba6e5c1c70455164e1c585928e671dc43994dc98be217a40cd819d058d05ce08881729b8f135c6e2c4090975370e1f683f1158d) (ReplayFast.packedGroup 6 0xa923fac7f509321ff26d1c091011e347c6c982e71b45323e3028618985f323c0c08c2ea05705ec0be8c12988f05fc62350298c0a12b430c502784ba071c0ff50259c9a39c24b0c257203925564b08955065e251a811c5d90bbe115a810c1cd039e17ca80fc0890482195280ec1bf03fd406e18c840f069540661e983130a9a0d9280bc54d06c5405607e86dea0273f3c1d6501181160f44397500f81b603945a8500d89f6137a805c19d02e140261f1836ea00f095470250058c362ae27ffc06f1ffd400e1d983b11829400663e835e9fff01cc2424ffd80760ecc04d4ffb86f60d8a7fcc4b907193fde331864901353cc60258f309feb024412f80d29fe703d407e8c049fe3189431c46df80ce1b7a7f7c05f006d3fb630585f29fd702fc05e85c8844b09040db823304493fa606880bf1fcf3c0c0ff4fe58ba609d27f1c19b0212050a7f0c4631fbf0f841b7435387b60d4a7eec1891cdf39bc0974fdb84ae09ea7ecc0ed01453f5e39a8fd58a2e14da7e9c401091610aa7e8c73b0e613a1628b8e849f9f105c2664fcd820605c27e5c41108753f261308e049f8f0f942e54fc585c618621a9c31d06d50d261a4802306a53f0e02c83b9062e0d2a7e0c6b3051d3efe208843c9f7b1c0439985350bbe10a27ddc41108813ee61a084409f6f04ec7dac60d090d3ece30682c69f63103c21f4faf881e10f27d6c3410a8d3eae306813b058d3ea6291859e9f4f0e7c2654fa58c1a04ec25484808e071c7c381842a9f47149c29280369f4310442654f9f895e142a7cec11903053e6e14082ec9f3307041164e9584be3a527cbc0690dc639e47218e7b001e07ca7cac08b07a61cba7c9c01f03bd3e4618a83689def3bdc2a84f8f80b2028a7c6c3a9075a0c5c1e14f8b80b607927c4c3611df601ea7c3c65d0c853e16294859e9f0701041bb836118fb3bec03c4c7798fa153463b4f81809a028a262c19b021205c20b9c4c502e53dfe04c867703513df60778f7b80a6375a7bcc195054239c27bbc54506993dd620b84e109953dce0a1846702c53d0e18a84771e853c760b881750222132a2b6c5311e39159e2b3856d0be53dc6190831f0be51a4e044824b05ce1a4a7b7ceaf06953db60da8ec31c9607c27b2c3e106e136ae1e683c91b663d946d54f6b87961cba7b4c06f0342034a7b3c03b07020ed403c8ead9d5a026a7b2c55d06d53d8e32e8e569ec3013c6eb4e5d9c8e3972787c25b1e1d379e0d28de69ebf172c2e485290b493d7628283f69eb70c3c1af4f598b76034a7abc10102853d5602f834a9ea715241b54f518352026c33bc6450ced3d3e757834e9e9b0a7c7314f2f87ca3cba7a5c2bf056e17ca6f3c2671bcd3d2629185a49e8f196c3234f459d960fda7a1c3e106d10ba614082e89e83173c2bf4f3f876a026a79ec03503c93cee0958e5103f118ae0958df30c553ce618a846306d13cde18a834a9e6b0e1403f4f3388a604c276bc72f1dad3cc6213811c9e5f099c2e5466d825619b40b64f2d862a0dc2795c29906013ca6222854906e13c9e6f681e69e4b18ec03d4f2387c63c8618a836a9e3f0c3c1b041c583be07142d24f018a8a0d3a77ac70f0bc93b9675a80789db7061c3134e678132399c3234ecf8c7601fa766c5451d930c541a74ec78a0a06a2137c63f0d4a09ba757c31b063217ca73bc1930e5d39ce03b8e4d1cc539ae35a86a89ccf18ec03b42cb9c821a1c6f98e6285870b0c2f582ca9be339dc1b04773810a3c023b8c0691d8d1dbe0348e6a8edb01cc6f84633879e18ca311c06b0c451d960c48e6688ff11fc24042238112088a3afc0e31dc91a261e586888ebb091413a475b81163b323a9c08b1de9196607b86588ea30214757408380e6020a3a7c1891d9d1d361e48eda8e8f0924739407b80ca01ea03bc06500ed01f6032807c80f3019403c41f180d207c204ec08501390896044822482db021c0b6416f810e05ba1b0c06b06c102660428098871f022c1c7435f80d60d7a1b2c06b06c90d8e035836283eb01a40fa41f980d207e20f9c06903e507de03481f68263019c098412b80ce04aa096c067025904be033812e871b022c1c6439181160e4204dc0850135089e04482268727022c1c946b78eca1ada34dc7710d3518a63af86288e2b1d7c38a46b98ebe1ae232dc75f0cb51cbe3b68ec88c431db431046e98eda1d1a368c76d0dd11b1636886c48d671b44359469f8da21a7a387c72f0e1d1c1e39787068de71cbc37946738e5e19ca3a2c7530e891cfe3a9873e8de31d4c37846e78ea61b9a39ac7530e6918c63b986308e831dcc3a0473b8ee61cea367c6cf0ea11cb6367872c8e331b3c38c46fd8d9e1bf236cc6cf0db11cae395874e8d771cac35d47298e9a1ca238bc74d0e2d19ee3a6867a8c4b1dbc31246d58ede1b522f2c75d0bc91d563ad85e48c631d542f240198c620062315c62b003118a631480188c4b189400c46218c42006217ac2e70322092c17a4e4180d23902731c0fd00ce398a0b5c18702d53a860388ea09c2302447084e05812238121d2c0930749029e04680a683fb01c40fe43a781260e9a1d5c093075508160388204840301c410041ff80e207fa101c071040508ae048822a845b0244116422f812208ba6e5c0911b9508c6048823086d701cc1b5414380de050a051c08d0145028604680a0814b)) (q (ReplayFast.packedGroup 6 0x3702302c6050d991ee63d283f10f711b36366807300e201b400d802717fa363c6e0837b0f4a08441058db51ade0b843f881e48d9b1b3416787f780de01b40b046cd80e601c403782df0d9a0b8c6a48d830c3236bc674860308961fda3f8c5790afa1fc43fd83f1100207bc43f4e19861e3e0a6bacd4b042a35d26d2c07300e201b41bc8385178d1fc62bc87f09b47081c1058bd68f131e247ea4bff80e601b45ff854d17f118163028d518196031c039806f09ea35442794d8780e601bc20784828ff71fec0f788668c0b032c063860509e9355e36a83349aab181c30c47f790a21fdc0f787a89aa3105c2414d498196031c64784f49a871ebc74e4d2b841e082c6aa47f18fe207bc4134d238bfa3bd47124d218c7a1b841bd8e6c9a3b090c3b84d178c4607ca68ac30f06ea0d7a689c1b51a2309440f94d0b87ee341679286f89a071b5c3764cf787c60daa671c565203933861318eec99b302fc05e85cc99a70ee464fc3170749327671581fc993712e40b74c8d80ce065c32a4c8b864a17ca627c0b9016e0c5c02e80369883131c2784c3d849207e2336c18f01fa05ec3364c2b868e016c2a34c238be60f7c2cb8325074d1c863a2872098431d0435448618d661dac309485f80de01b40ad485d80e207fc01680d290b7103c420c60d0be520f619885190a6920e62ed85dd0fbd203e20b84cb06a6121a401c32f0a691ff61988fbc8ff3148c7a48fc90b3d1fd61cf83c088fb183423e47f38b56146c2c747dd80b2029a3eacd711afe162c6c247d38a321f3e29b87899f821ce2360c4b10c310bae407880305d61b043ee879b054a1f3c06180c10f12059c25986190fa60c0442e8091011e344c685829b1a291e2615287888fa7024c04885e70b491e264308093011e1fca360c6c1111d0bae360888f054a40a4175477f83b214f2175c85b088a200c1528127018a030c060802d011e1fd427782eb0c0608143e9877f10c2059c3cd42eb854a186425882a50f9e111406280c10fea13bc4018127011e0bac3c48841107a135c0b3877f9a42334c14f8d0e85d7049c15288030fea1dfc3e786190912111406280c109de0bac3e9c87109ae2182175c601050e049c06180c1011a1f4c17587d51b060a741808d8685d7100405b80930122023c22c8cd319c21c3411082350eae0bac67185151e1e169a3eac0c301820a7c15083011b491f4e6388c23053e31723e7c0c3005a07f23bfc445018a03042778287011e1f543bf87cf0fa6059c20184d71a4212f4669829d1c311fd606280c10126023c78a84ce8fe713442f4879189661862360c803054a1f743fa879b0f2202340478c2f1072025c3f986c118591fd63ee879b054a049c049802b003a024404787f509a217b42d2812510bd1fd661788611072059c061808d005a023c04b81fd185a308414f8c268fe7059c43045e58bca1f8e38384288fc33274646817d18210a9615287dc8f571fcc35847a38a6e1e7639a86ae8f2709fc14842a5854a203a3c1c4a51f5d1e062da872b0ca91df664b817d18110a9609382a485e71aac74b42a5811a024404783090f020a943d1808d011e08dc1198c2a854b0c0c184877d02ce1eac15282f28f030c0c184877d003a00b40ef879d02ce1e4c3d582a585ce0a923bec01d005a077c06181fd011a02443c1877d0f02075c3ce87f505ce313c11a8d568f57007401681df06120c0c06181fd0fc605443c887f90f561ff43f04c2f812602341df4bb583b2221628c853690bf0bcc42ec22111090bce04882f310ba05f40bf8c9a90bb0bcc0468091181a05ec61e4793811a0244625817d1a550bae17587928ffb02440eb879d0fea0b9c6a48bb5041e355a3facd5119b20a846a147918126023c3c847e38056007409247df88561f1e14887af8d661c223d1cc29047234423cec08d0122023c6128d03046a34123c8c41109a115562aa85f2824f049c01580c102861e44256888e8f2303040158143024e223c366c2e3191d1ade0ec8fd485e70234048808f185233dc0c08c8a85d7059c42f41e785d6079a093c02b0182049c0a184ab205a203c0938149029e0bcc0b386b70d831e743d187de85e700ac0608127028612ac36687c6824f049c060802b02861b3443042a5811a0a94175d02b193e05fc62042a5811a023c0f341278a26049a0f3cc2f19f5049e060802b0286079c7d7880f024e1e0c3fa816705d5049e060802b02863ebc093808d011e0a940a5902d02ce0bac30e88410fc6126c08c8c0516ca1ff4642803b01ae01e41798ee285d70234047885d19290a9615282ef05d61b043c48d171b451b060b3879d0d6f02340478cf9185a060464642eb811e1e4442087e302ce04641698c8c854b17ec143861d0f22059c17586c10d6e0a9416a87ae9a2f0b543be485d9a02060461a41e78182030c18081e68fe71c1c21541e7805603040a186cd03ce21823e3c61d10b9079e01580c1028e203c0a1801d1a2e1e0c0b381250fbe103c21d81e70f470b5c3d141e78f8e023400e8091005a023c6168d13012e08dc0f387f29a2f203c3cd8167028e051405b8093011a0244047830b0f3a33e468e8c2d1a262e5468b818b01b2092c032861d035e19d47ca8f0f1a45079e683834103cd1e7616982d50f3940b630e87908d9b024c04786cc9b4712646d147fd8bf60a1c16982911cd6) (ReplayFast.packedGroup 6 0x94421685750c160c0c5b982a10eee07a231ac06d00de056c40084af0052006c1a7853f06e612cc2448b6316e2032c0648025004e215c1ad842d0aee1e7c21084c304563d7a216c881108a21442278455085a18d4309479f8ab61e7a43fc06d1cda2df243ec4f9055121d63708e791be639ec006812a90e71abc347821c90a717b42f38482909f16142c185210a8d210e0438e7c9067093c76e47d78a8a3e2a3e4c02900363c02243c0c71f990aa6302807300e201bc0368029004a006c01383f3090e0aa45ee8d7d19ce36bc1c28dc11b5a1f246618439096a0d3c222846508ba34ec29f8545031217cc6b08ec30c6e1974419812e8f930aa4366c06f00da04540ac42a9890e01cc03787c90552320c3eb8cf085530fcc24386cd0f9201cc15488011946210c0398ca3109e062475a484f80e201cc659801b004e3b0c65688478a8a078a421c0c700e6009441a8c1702fa05c464948358172006c05042a9855218141f983eb090e1b343e4885f096a108c1c080c7017201cc012801b007a03d43eb8d411b7a062421987b918f220d40bd80a31a4a0ee42658e2c906b00f472e811c8f7306043dc47d7855218141f584870196031c27787d70c3a20d23ebc0b90036028403983bf098e1f5c41fc83f19fe05fc622483f830205ec61947c98d9a0e14243807302aa1f2241dc65d1ce11f262848d3e855311143668381090e0fa41f9807300e201bc014801b004e1f2441182a9069e20046768d8901ea34f43a78df30c7a3b0c0f18d6a904701bc03684a902b50aa61548445070201cc038806f0036009c4008ced1b1203d469e874f1be618f476181df1ad50aa603980710a7e217c1548d8d08ca11743cfc79f0be50aa62a2853f00e601bc01280271046335c6788cdd08ca11741058ec30be618dc41d8ceb05520a3241dc0630316093c3ba872e9047111441d8073107e18dc7618d31195a39846ac82dd060e208c6b4483f80e6018c013865d025604bc00680f505421cbc66282491c2232ea41dc073004a009c05781891a623504105846508ba3db42f9883385320a32415c39f0b3d1f263668381070a121c1f483f30c0a1f22413c2a1049e3f723e4c44500e600a400d81551b7634fc413834f0f920d32413c06f00e633bc0c480711b16009c2a28d6d04163b0c31b865d0e9e04bc00682a10eca36e41248e111b2d1f266c383410c121602366c48700e601b4366850517491b36243806d00e62fec36683e907e6032c0638bf902aa2ddc5d287c9088a13d23e4c06d00e601bc5c6818901ea01c45e386df049e090c5f4830717a91b3603680730116021c5fb8b990cdb131c3bc448787e218143e4837306f60de41f483eb0c0a032c063806d090e2fcc5ed8bf50cda1b3425484ee8d9b10440aa84408cdb01b41b9806f06f62e2c1bc8bf3096a05542228ba31002062407a812b0cbe1bac36684b70cda2e5c2638bf1103f0c4c1c646cd8196031c279448786f60fa41f583f3103e121c36647ff831e40523bcc0c7004a38b2243c605096a1114039807100de01b43bc8be3179a2e445d5830317da208c30682cd0be2121a3bcc605096a00a400d834f0a7e01bc036802508ba11942f9877906061ece09281588ef312d4222879f00e201bc036806317822e243bc8bd90f6606541508e6e8f3f0b74012802705191b36014801b103e0d3c2a2857706f60de406580c700e201bc03686cd171e2f2c5f08bbb1aa213d4306830317d60a843ff879f17fe081c2ea8bd6903f0dec1bc83e907e601b440f86cd17c201c40368bcb00de2e3c06580c71aa213d430684451752208c1818bea9047018c150824f0eee3f7240fc43906f6181406380b900da009400d80a102e21f5c40cc81516ce2d2c0be8b64902b20545a8817f172520560c0817b169d1f5e30e87948f9b077429e47c98c3a221a3dcc09b1e8e04723bcc06d010a022c3bc8b5907722f7a3d9c25104862f942ea8bd08f4f37045ee47a5802e001c7c4460585c61814258882d0f4a15f42bc8c01022a181425687a70f6620fc1f888468f671814244887f07e238523d3c605095a0e046a447a59802045430287b3103e122425687a50af61ee4415884710ea214c198840108561c1439a877f0fad1e9630284ad180204543d9881f09121e944118873109e3bb442147a598021814256811509121e9c40a8819104e100421587a50f921c140ec8fd68f4f300430284ad022a1ecc40f802900360d3c039806d004e20cc422883b06b61e9c0f187cd03b235ac1c08bb890670fac3028489066210c438286ff0e6a1c2c41985170a6920ce42888330c0a12242008e250662032c063806d0a6a20f4811887d06f638342778bf4903f1814244881f107e218c43484ad066215ec70ac84d10ce10047128e1508591ece014801b0c0a30041a78115091201b430f881f107e218c2568331109a100421687050dfe1cd4385853520460dec3d98bda90ff21a443f88531ddb10047128e151fa539b606580c709e937061bd83811b4d3006037806d02b11ece06580c9018e01cc038806d0052006c27a8bfb179a2fd41a785790afa15142e58bbd180208243d94d498196031c039806d06e633a627a8bfa900301cc4008b7586f60e04663480180e601b43fdcb7706e62dd23d9c54d0f651ee62bd87b88fe30fdc30f83f88d9b01cc0368bfd06f6))) (q (q (ReplayFast.packedGroup 6 0x12a4195870f106220bc22982a88e1f0fac1f6884d10d20d6c2bb88668cdb1b34184840b07721eb45bb807100da19b40428b5116aa2d5c3b4877b095e1f245a982070ee919b620583b9075e2ddc19581e900da20545cf8b51079203a43878197031e2eac3368b928e1f010c0368071173a090c031877304721c3c5cd481588160ee41d78b7703d203d419580c700e201b4031802503122e5c5aa8b570792039c3b4824317220d6422981a916c220545d1c4c71c592e5e0c481e9008603643b48b729723062407286de96c7077c2a3440b86562ddc5c8806d172e102c5b181e901ea0dcc3b4824301ca06240368063004e06bc33c83590cc202247bc8bcf1c222f9a5cccea70d2e407a1acc6790cea1984397835902552e5e18486cc972301c4036837317892e26042808b18b12dde1bd832a96bb10842f9485f830205ec61a47ad83d2045442f4795875e0d2a3c5c1970ef3114c09547779f7e0d2a387c01b004e211a04cc23901310cae5ae81e90e1e20d4039806f19ae03d40388d37007a018c014801b188a021406b87770ef2191c04d83af16de34c476181b50c721894723832b023a34f43c3c42306951de63bb8073188a035c0378cd701ea01c469b803d0c76196c761811d1a62108c3e483811a791dde03980c7004a05c441f476989f22e22387cb5d03d201cc05c801b0f5a143c28987690e1e0e043bb80a1107d1c3e3d685130a1e1354387477780e600a400d8779106a131c63983bf0eed1da63d6850f09aa144c0f481810e1f122425784ab09661e1c3c58795080217e422b870f0ed2184a3d6c6cd16ba01cc03888350f1e315c5c483090f5a318a366c6cd03d11e3e0f4818117121e3a5b3c20b1ab12d76039806d03d22f745d28b5d09f22dda5aec06d00e601bc5c681e916ce2e940c480f50256198433c80e717122d740d44b898a020aa25bcc18101b2026a5b3c1e900da01cc5ee8b6709f22e945bbc0e700da01cc0378b8d031203d40388bc716ee06a433c86611ef20c0c5f44b7780e601b45aec181106a2d725b9c1811ea12dbe00d802703bd1ee602180d90f712dae2f6844096cf01b40398ba516ce14044364b6780e601b422280cb018e33a25b1c07300da10b65d183731749102e1b98bd283d310b40f4807300da102c5ee880186e62f6a205c40b03d20554400482380de01b41b98b8a885b0e04216479f84720272216c37b03d2102c0398da702aa331a1fac4db0e5a199a0f4c40b0052006c1fa834b08721e7c0f4806f00da12bc254837b16c62dbc5b343f5885a102c0aa83f48c6b01c403680e717390fd60f4879f07aa10b4037806d06f62d8c2298b6b00da2dcc31a806f16c6065c1d7806307ea18bc0738b668c5f18bc1fd43f587ea208a5b9c08501162d2c1dc8b78904701b431a806f16c6065c03188230cad2dae2808b668f3f10b420581e900e62dac3cf850119451e7e039806d16ee2e2430b806f1906065c1e580e300e232cc031802900361e7c5b98e7b0cae18ec37e8b91069a0ebc1fd85cf0b092e462a28b968f3f01cc0368b7717120f2c0378c8300e232cc014801b19462e441a6879f0a8a1dec656820b0ec92e46039806f190601b45bb8b89032e038c0388cb309aa018c5c88c17077233242659011082218dc3e48b979d8632b25c8c07300de320c0368b771712065c1e580e300c602147294b8980e201cc6598243049e32fc1838cc496e7032c03980850116305c6698cc896d710b40aa840a90c71c243598296885b102c039806d085a10e4243cb7106f6330a216c1e9085a01b41bd8b7117421404036806f1712114c0cb83d5090e2e5407e812b0cce208e39684de885b01cc4318cc2881707a426a8073004e10b42888b7316d6208c1c28d3f070214042058dba96e71354288837906f62dca5bfc0e1041e090c39786df0c6e001403b4b7b8c6e01da216c073085a0dec1c28cca885b01cc036842d16ed2dce26a8fff00de01b45d48b8f16df1404229884c96d713547ff807300de01b45d28bf90a0a2e34224884c96d306ec3b84b6583ba2d6614b8b4f8f3a14f2443c2491cfd1f5e1058f6c83d307a428987d691033a3c0f9487f840e347243ed0230a9d07a63eb81e9095e218e00d80250249215e1bd8d3a90a30dec69e47d790fa21b2205c7d710ae102a411c07300e236946c5440b870a35b20f4c87d00e601c40368029003607a46598b7710022144205834d0a8a21fa205c87d03d201cc0368b7719860e14665861710a221ac3bd838101c620040388cb300c622044118341109a102c431488180e601b45bb880100e232cc3e4887f90ae32b2428c1e900e601b45bb83851996038c400806f190601c4659887d1946062425787c910a232b2205c5f90c261d8c3b087330e16408c22b85390816103401f81b51fe23b0a3cfc07300da2ddc1c28ccb0f3e20023d6c20f0f59215e10587ac83d30dec0f448519dc63b0a422c67b035d1e7e014801b0eef12bc1a541e990fa01b40f487770ef611140388b6b00de2d8c5b880c9018e018c31a83c916ce039c4138fdd1e562dca3bbc06f00da12ac0ad463580da01c45b5824f04862dcc1838b6e83d301b40f48b66885b0de45bd41e980da01c45b58b7d00de2d8c5b8807300c600a400d818902b6122443f84b3095e20041e4837301ce0d3c3e4853f16d206d431a8b7f0a9a) (ReplayFast.packedGroup 6 0x1f7a7f8cad507d62ae27f6c0bf09e90ea61ee83a89fbb10642f94fd78e3612f274cc27f03ae3a62549c3ef07d62a4a7e4c3dd074d382e1968e0a9f83187458d4fbd8aee2cc2378c6f10e093e56010803506953e262908fec98c7087c04a823c944317ec2fb8a2095db2bbc24e8a96854709fc2fd82a295b30f7427a4a9595b2318c5458a9495b32b647c58f8895b32b64576849515193e2e247849b15313e26554848d16092a56570849115293e0e2fd85f714813e0628d85ab0b212ade30f8ab69eff149c0e84f77849e1f5a7b9c0d1017e09ea513c5f90bf6289a724c11d1c9206a27b6cad707d62aea6fccdf90ce933be1ff85e319de11027b3c1d7051d3d7e167828e9eaf0f8c1b44f519bda077a7a3c055014114b6305852d0be53cfe02a80ed01413ce62f685e903f615d2792c0cf1c593c6630485f29e031e8c14b47a98c161ea2776c41100be016c2204eb595d226b435b895e907b2d8c1d547e3866220f43f18736960310045804eb1967e3a9e30e8b2c9d330b441474e7f892e0cc42144e7d93fe27b41f589e69cdf35a45064e6d86622aa2733c57d140539861978a968f8f1f1c2184e5d83b6247272cc0211d411eae20087aa9ca309fc2ff863093a317dc4e84e2184fe0a3a70ac60b0591372e3d587929b73105c23e4da59ab224226cbc057014d362e13f82d3051d361e200842a99170c8c6454d7583121b7a5b1c03500462d8a6b5c097076d35a630e89fe9ab3187447b4d5187be034a6a4c4ff18392d8e192831716c535061a585469a7f1e7414a4d3d8e6e1ce43598707052a178c2174d3b95de34de30e8afe9a63076c7ea4d2b86663822690c31d07b60e9a68ec48f11c9345e301857499cf02f405f8ce6941f3a74148827f141d1c8e39182ec9a232bf430d8afe9a172bf4680c61f15dd33fe67f8b390c362cea67fc61f0c3a2d22641cc8313fd33c60188e2c99df04541484ceb8e0e1cda674c7210981339e1168035075905e60cd817899c31d8c35587010522178c2154a8b892612745454cdd883617ca66bc3df0bad22ce459816099a73e6c7108e96999704647e94cc98662382a663ce99168d331613085d6997f186c5054cbb941632ce30d8a0c995b019c7ee486390c610c264dc1c704ba08b2641c61f141531ce081812498c7125c24c848b153d316613085c898af17ec4ea4c4781c6342a622c05f1eed30f606c8f7e986b068c7b9469383221a4a08fc04b023d00a60728028855303641544c3381c63482094c211025130060748fe497ff0f2c806463381c618ca3cfc0450f3d2fde1088d2a97db064c64d4beb87ae405a5f2c0dd1e7d2f7e06e8f668447092c111468981ce1a223aec0e50eb91d6e1e9875a8ea70f3c3a9475180761d425b3c1c916cd2f6602f88148ef70f1c3bd45c5833e17125ebc19f17452de60218b78979f0b8c3604bc9834233825e1c0e1201d2eb60778fda975703bc041432b8ab20caa5d4c25f1c092e9e171902882e7067c0b94ba584ba372a5cbc54d11252e4e04380891f352e3e05e80bf045a00d41d34b8787ca09840694b8587c23ce25c1c1dd04792e060df81fc96ef095c101468d8e661a3208fc427023d2dce018801f03c919463288003002240025b3c2ab04012d5e0df820096ab1e940fa4b538be20b225a8ce4d00f12d360288eb091673d5c0b148ad84663c62450c3df04c2166c2e348938f4a345a448c1b5041207c243fc3e5034a13ca435c1bb187921a602d812490bf217c6238d0090cf17f42fc8b42909b2ac42d58ab4906b0ccc19889448e1f00ec38748319ca204ba417c1b5049e07c2411c0eb1f0120562a281e38382078a3e4c41109991eb60cf8fcc8f5317cc757878f8a5a00da3bdc31107620e323b9c55d19ed1da6127829b0edd1c3e06b8e66899304442648e2c8d9b0abc74a466d9aea083c5b346358abe080a2e2c3dd098e13ca2e1c52f073a167a205c40b0b8622840ed88ac8b87075c0ec88b28817224444d81dd11250b06049806f05820ae471585f3064a00da1f9c5c301a21712195c5e70bda38ac0f4c25703fd026602c80a08093021c07e818f1cb1006e2a68d1080330cac00c801b06f601bc0368379171d006e00d806f00da0064195837b170201b400c806f0f1e20d45a640298302026200dc01916ee1b3419583f303d201bc0368029003612bc2558b8106961f241d78b8300920c245c3404980da01bc0388b85036a090c103840b00da01bc02480b90036190c5bc80a11699102e72f81f306b61ea21f9c37b10450d6620184288553010c5b940cb836a21fa031c6170b09006619581e90d9a2ddc336807100da006431a8b9d17921da4045806306122efa031c06d00e22e74031824506062f0a031c18901ea018c0654019881600a400d87ad003212bc1a5866d106a0efa065c359035d006619581e90f5a2ddc205866d079203d4014801b0552111425484ad06960ebc00c818901ce1da4095886b0cce1bf430d83fa803300a400d834b075e0f2407a80cb019201b40318ba701160c4c3e48b9b009206d400c86e50dde40641b2838f175a15242c385cc85530cac0f486cd16ee19b41e480f500da1dcc5d3808b0e1e0aa41f9819708a61b7c1218309173d1c3e5bb832b00da032c063884d08a61c3a3b9c76910d91c3e27a8baa8cdb102c3d68029003619b41a5834d095e)) (q (ReplayFast.packedGroup 6 0x30fe651817d192530b6644817d1931273e60a8c0b182e0f5c0da830f06ea37c24c9cc3f02f630b24c6c98d139e075c4c9498d83b607644c6514980a23d4281ad035148d19de06c818116f219dc0d8512d807e44b28a3c03f00f1172613385c8a28b080c0ff82b31c55450e30d8906a28303f4095513fa04208aa89ec3dd098e327a713c4950bf20b5c3098e271ecd44ee1ee8c9ea273071c89bc55f03fd44d626d80f3096e38b2899c31b069944c68108e10a25f15642f940638a8a018a668c18b19a144b610a8076a257093c397512986260f3c1b04e8d807601e2286ce8d035d056e3c184af02c614340ad843d05ba068c0868142a24f067c0b8512585760ac41854e3d848e38f4600512383123a947384e3f811209041198e3ea243090413a511f836a07ca88ec17d008a026a36cc6d90c953b1e0738ec6a237071c12e81fca2330f6c18e8370a22f3e5c1b08011002e1dc288ac32b12c2151a7aec3791eb9444e18b8fc8a2232bec2578b34a21f0f642db510d873e1342885caf5095e2cb2884c2650405441e08c8792a20b0f1c1fc43258bda133426883251f91440e1ee83a4a203335c2dd859ea1ff16ec2d050fd85fe0c2a87dc2dd061543e602f8c64a1ef12e46864eff81d23bfa76ac0651da943d67158200a1e7159479050b7807a03dc0bd80df02da42dc03c500d96ce0dc4806803505660802878c1970892423a68ac3d51a2943be1e4844b1a2943b6048825d01a543ae1e7831306bd08be07b818702d9073e117822b039e167a874c10917ad3cce0cb8f32a1cf0c3c1ba8427066931662cd8c58a1cb148c2d050e39d3a43863d78fd2905b038403d4019803220b222cc6e11be604aa206c0f5081a116286fc59b074d3aa60b38ea89dcb037c7724e8d9d1a01e2445c88b0c3a21b286ec5ef0bce0b22318c2810c61436e7e88552a1b32dac2a350d78ae2415a014c043005130ce1e48c329803091c600479f81b61e7a3c8c60705c21e42413c069104d36ae1e38daa90eb019c43a482f853620ba6f8c54d1be2006a86ac189211d434e1c0804100f14346343863d00ee001c0f9500198660dec6f9874f002a001480050cf810e1ffa866c0511c45432e08c8e9ca193384c2eb50c780ba0d2a862c4af087915d62d08ba50ae9430e046809307814306047809309a142fe241906b090142f609982c8a1772c5c55d848d15fd42e663284d0a16f19ac31c44158822105471650b58a4e4252193c419064d3f763068fdc953b219c54e50b383be06fc71450b18b7a42942eb50af844208ea856c05b03bd3086110907118421642855c35b162d426e1a083c2a1270cfc20984409b2316e42d04d538382424a66ec60919b933c6678822a98cb024c84d4c6198c2364463282371ab531866a98233047231826a9cc53046a354a854d0591081429e4ed8a05141226442cac51b04421652420c41710813ede5b183a688fb3edc23e50a584aa096c2d050a384aa08aa717c05f1c5e0d2a5f2c04717c942860e08230a13f0674716509d8442334a7c9c0311f25426e18b8036a1330c5c66b83a4a12f0eac29283170a8d425601080351a81424e068822aa12304ac006872ea11f03d40954f6d9eda2cea846c3eb15ad422e076905ea1130c8c1d24fc581763f12843c2811a454216162814f0599420e09d8e291f66420613181fe95b32b64268507f84ce1732835c3e106d52e8683589ca9603148c7d485a50382418a42bc85717412b967e484d08b1f163c5808ae4a0fb25444b2849712f141ee4a8897907d6256283cc60b20b217ca83bc03d00f141d63a08590a0e7075c6694bf78462418c7d44bd197a22ecc5fb8d46a0e3075c74b506f859204342f9506d9b3a358c1198d92940f27641108a06a0d72d1c1108a80a0d311742328deca0cf30d40ac50658c1a3372831c5a50b7a08aa4cec9a1093226724dcc359137141862578512a0b30a2482c505f99b2175a82ec9a3137e125c4d8505b83460582662ccc5045d414e4e089bd09ae26da5e8d05317a141661458036a0af09940ff4b7f80d22dfa2edc5db085141566c08d6304162f82829c215040e2f02828c60d08360a2c2f95049a0922bb67da8aec94af295c5394e298c1a38a2827ca611d2e27ca826c13b0585412e2f882c49f6f3edc25a504995762bfc24b8b3a9f6b126c24c8aaa9497126c5254bd19ae62fdc5e8465180d619427c6c1411f692cbe08281070be5295e52883eb14ad1a4e0dd869295bb25e40f78b2e953b17dc58849ab84aa09ea1cac3bf1f1a0e546f4499f9356126c247899e935726ac24a899c95232a4424d848f15392a46548849515b933b62448512969f2d3c1474b8b97160dec67650478bf22c52387c2390e1d41162e9862ea0870c541b650419f8a143a81fc7630c2540f60ee89caa077076c48950399d460fea81bc6eb0ded3f1605f84f68f1f12cc7e24721865e1dfa2c7c40308122b8225fc58f0e4212fa295c6090be614ac3c7503585a2262a819c269047540c675183f6973309045cc502f81d2174c1238e86a05b1ebc2174fd79fae1aa272ec1dd1cb940ae05a872909b5408e2538fae9cbb39744c850198a32164280bc1ef0aa140561ee84eea01f1c842c74421806a1082710c1dd1c41277619889dca01b3dc41b84fff86660d646dfcceb0a7931d61968dbf076631d23efc27f0806) (ReplayFast.packedGroup 6 0x23c60d8de71eba307c37c8e7921d60d84222854d1fc6471e15d8c0aa3873df460a80ef01ce0c4c03583c70116470c1b08e790df239ec882823f0b9e09ea8e1c3891efa0ef480180ef0a92470c60d81570ca6375c4a28c111812008410481e91815470e07383c70a0a3d7442286faa37f3df480180e7078e14041fb86f91cf246fa8dece7921d6470c8de8c1ca38744e473c90eb088a3a3c8e1818b0312061c6098c03180a3f8c0a58299057630446058891041a07c460481b300a2077a8e1d139078e0c4c73c83610a9243ac22280e700d6022c397864f0cea1a8437a86eb238630248e381570ca606bc60880bd017602fc27c901d09de302c25b820d071a0fbc13a51c3a27201ac04583c701ce1cbc37a86a104d20c4c73c83610a92471c0ab8c11042633a413a8c1f23860c2a8e3c0e7078e306c7ae918f2006173c2e98f7b183e471605e80bf0b95470e2e78f2ea383022c1b98c151efa303c89c8c0701ce0f24035818d0e5e470289cc23f0482090c1238c0d181644e460f51c1980e14040c680e71da13afe12183c900d603a41f283df183a30640458c07031a3afa8dfd0eb237b114c2238c032377053460d4271981e085407482470ba6409c13882331819136626c83fca243050c6014c459e0602fc01a856506d51d267738c0b233a273a353c18b180d17166ff8c0b037e03a437486f50d9e1a9c3a48e790e560f5c035837b07fa13642a49027203a3034131901f1826065460185c504020ac460845c58432448226cc37b07ae1d3476c8363188a306426c85c51839396672c8dd6a2b30f748ac51b985320bfc60384c903123fcc73851af86223dec60a4b6981122da26ffc54d07ae03a42e991b7169637fc1068c1102ae306c603918f06f21be473c836106c60c4c6228447183246bc60e4dff9bfe005c3518c00802f15341eb8e791d1e0d8400b801a9bff46dc5a582510a9a0de460d8157029a3044601829f180237fc0fb51b781d209441078b9786f62e5a3a3c20704661d1a8dac4c71c012ea61218771019606ec6048ba9181946ce60e91b1831a301a76ecedd180546be0c48187180646b68748c048b8b0f242e287490dd239e437a83611dfe0c3c1d791af1829171612385d301d20f242d98587235a0d8473c86f907fa13e42e291aaa35b0c348d68de8a35f44ec8d6c4c7235730148d4c187180d352688d8c0c988b0c3c60a8011061a091c2e980e9079201ac32b86551dae1bf43678697075e0ff46a485b30a9215346058c45181208948d3d027181935261d7831318320c342c38fc91a91469633a80e7029a3c4c60d519f86f62d2c6f8c14d06f2306a63ec14b029e2d2c1be8c1a8d9b301c0c28187031a062c6028c1d18263f8c23884790d9a456c60546cd9fc611dc3668c0d182e052c5a5814f18360df42228c7d183e099c1804c7d9be22fac0048c7c9be30f5c2a681bb011209440348df106c2083c73c8c0f233e39ec8d1cc07031646861838c12a33f037c603519d9e2230240a582091821466e0a58c108e97094c1e6836906d6111423b846b0a92307460d81990b6a2ffc394874a8aab156c2aa4cbd9f9a10f25f9c37306f62fca65ccd3b132739bc08c8da48fc3264c3f04cab995632e41198cbc88d311a422f85f2a33311bc23a8e2aa32f272c8cac61d1381464e23d85f29f6741647d94c878812321a84ac3b507623062682c0e31a0a44121a8c035039642541a850d787c6435c2b8803506e146460c4844b025d463e1e4850506f20ff28c6c0550249462e1d891050b161bdc375838ea31301740925105876244128c3c0e3070a0ff47658078a30b3a8c1fc51838dbe21d4861c01506bd1c0e2018703097542be08781709c37059c70d5075873e3f12807c4b3095a13b278cc021006a0d3a679c40f1e31324e200848f085530a61108093011a0244047809718be30a41c58167100d217e42f8c92992f0d0486141e5803a00b40f24c878716403c25d4699a15e088483a86988efb1df46434c3f987233cc0bf8c968d8f41c436390ae987705fc61d483f907e30fa8c0c17d035145fe21c834e90e721cc149517d86a60efa5b5c34116d63eb28bdc033083a45e62689127099545de1cb84e309950a1604880931e91045e1428117052145d6813832b0b4145ce280818d035d45c61cc859ea2df393c600516d8c3a27328b5c0f5032e04aa0dec1b5037a0a3a8b4c05f1e7b3cf41a751678bc20a3a8b2c0df00f1458e77d90ea9c8b391429a46d38db61b4a8b0c0e321a5439e08c88989c7b012c8734ce981d238f22c9c4bf0716164c2ef8ce8897f0e2c25f42ed8502088417650178bfe405a8afc1db05a209fc3e9515d88c637aa8adc2631939456619184c30759455e02a80a6a2ab0d0421d47a9a0b21ea2844c4172111454e032806700d62e328a8c06501c2090405a514f881e4536306813b0905392607a81891c91340e188838f1a060cda8a5c1471f5d3e962078fa49c2f1e0c252805d0875364670484011c2d33f61f285c899f314a46c8499399fa264c0bf8cf8a097175445041078206041c2664f858b723e1267ec1811325309e0c0817b184d329612781f6993317a48254b9787ae2e5a64ac18b01ce195a621c261045930c6618817f02f6310a618cc31030233f261fcc3f182d30b66168c0a9927306c64a817d19493226648817d1941)))) (q (q (q (ReplayFast.packedGroup 6 0x4812806cb4b01be304c0c280cd00ca403414c8b812236080c6048c0d0aca157c60b8c1f07ae473c31d919986f6451a806cb4b01be304c06780cd19c6302410a8217181e30449098c1f04a6483c60b856503fe409c8068c0d088a46640448c1d07b232b2909c0bb1e1d483e0c2825307ae483c2298c1d033e30147f99211810e18b2907c875195a0224906c011181a0d942a4902699c72d2c06f80cd037e338c80e8c170a92157c60f83d71c323054905c05f108d482688d80891819481e14c81fc96f71cbc0038b7aa40b159460b52039806114c60e81fb04c6069418051b99bae2d2a013c55f038e30340df8c09088a00d4016802722e6305c2298c1d1bce3b84078517387c60dc2786c24d183e0904607855f1dc13c1e0d081429d8306246034c959efa305460382bb182647f414c8ec10aca32541b98c169d83095c78381fe992b15242b2855f182e307c1e4830f04a60d8476086e08d93038c8b946bb878e0c441c74671a3fa06ba16cc18318260f241658c0b04c615247f385490596302c60380e7031201ac0778c0f1c7e469a165cc0701ce01b433885490a9a307c7f58c19059603bc607824305b22242165c3df0126099c6f380d3183a06742298c05010e0b2c3ff8c0d0486412c6074671836a07d416cd2050d0d0a760c18c130412084c6058c0f04c603bc72c8dd7004207fc2a481a786560af415a85f31efa305418783c9180e3fac1b98c1906c21b846f991b88307301c0c4806b053a0f2407392031816060c1098c0f1efa03bc12b8dd7182a0084187837303fe15242af8361183e1b8437282531be647fc64a418380d6301c0c483c901ce480c605829d240a3c3433286610d921aec33c91cf05b2069c60681c70306021c05a8253183e0bde2af90568307060c33886bd1f360bda786cc07031201ac0978e7108a600347f98c1d016a023c0cf824504a6303c60f80ef1e19481660380e7031219ec28481aea4070a740da8209049e07c4900c6871d1e37cc73d91ff801a39c28dac54904ba30340448257181e099460f8067047e03a41e685d30f01407e173816e8e8f307c2e983cd01d2152411f80d1088a1d1c6018067032a4224605825d181a407c39585b4a113065403382a11e7639ec7458e8f002607e279dc00d001e3cea793c2630e9737fc605474786ce1d2a064cc03032e30740c78c050a9211140dd9089182609646078267183e182406880c90186120c1b38f27236a30642c58747181237b401b810f0ed9422611f819521113c9e2a4821f0b0e17043a390e51e4e302288fc549183608fc029805f169630240718385228e18dc72f91ff181a0974605820b223d47fe6048549036e302c12b8c0f0466085448751fd8312062c8fdcc0323f30aec60951f79da613d20dbc1b70492082c0f951f3878e0f241e583cd1832305c60e8c1f063a11dc7ab4ee181de2d2c60380d5017a47cc6058ee123ea07fa770c0d501de2d2c60391f3181602f47708c1723ee07fa770cc0701de2d2c0c4808900ca035405f80bb06f640042299147088a307431b86410c761cbc37e91cf049a304c60f8f2f0b9e3b8427a51f7806a02fc1b551f5878e0f241e58c19182e30748cc9118a3e70624124820b025220cc8f8d1a1182144862228453224115a61318031021e15a42f990650c1208122b4c03104c615a40ff51ef88ee307275bc3cb1d6d47b60d2859b09a213da673c07319cd47a60948e1f860e3042673c17307c206947fa91e9183237ac2638ce708ea38b42ce8e1ea3d30f840d28ff501aa097c033808b078e195c37791e918362e142318c1520060da4188838f006a47ae2c3822ca3d3035403383c7011602d433d8f12928b0dfc4a24c4180a230241038c0f233a082460880ef180e055c0348053182a008c3b98c1f04a23102844c2a1106207e2620cc030312306c0738dd106fe14141e68c191bd60f6c1a984450c12433c602909107ee0ebc62090890901424637c86f50cc242426e8c3c70116039c7bd86531bae30548018c0900461dcc60f91e7181601a412882091822055c0a58c1b180614141bf81891ba1479e2b28fe906d5479600e80b71bad478e2a485d50b95478603680ef01a5477e397800f03e1477604391d4a3b7035405c807f228e01e41088c090072302c0df8c649e1701d41678159239a04ec06a80bf23b23e4460b8ed906f61b94320807f228e01e41088c0900723c2c60551d9980e035405f80bb182a400c86983810c6e190436886fd0ef60fdc25b84f90a0213bc60e51d7831609143974efb9df601fa8e9c2bb182609948e68133026e01bc14c809307be034c06a8c0723ae474c60651d78316022412580b50d960bd48eac1711809474e13281c723a3166c11651cf8112092c73d51cd82760f241e38c17239737ac60c4e4b83e2392c03f51c997ae30128e1c217041630441588c0a9fdf3abc7f74feb80d60f1c04580e71fd60dcc1bc8c151836014c7be8c0f227246f439786750d4206bc0ab83f1182209d41068213181646fe6048f0b8a8a3c2a8dec189029a300a7f5c0e7062601ac1e3808b00da46fc6079139237a1bb437c8e7b031606340c48187182630746018c051fd6463c8dd4feb811e0f1c2e785d3183e379c7f58587072612dc0bc51bf81ce0c4c1e3806d01de3df480191bf183a470c0c58189030e304c6018c05029a) (ReplayFast.packedGroup 6 0x306c282837f07ee204437b86f50dd61cbc8eb877b030e304c25b909f1809068689c8c0701ca3f848de855d0aca307c60581570ba601a4608872f041a3a22031d06b00c615946054185804e08fc12381a080c70f841b48477180611bc222906b0a92301c0368027030a0c7c2ab855d183e0944867908900c630146098c41011e375c83c8e36834347846074063a0d615241f08369088a11dc601818900c6304c18f8b69219e30346738c04830b0f34056c773183d018e15088311949009e0c2802718160c7c0568c0700c630740d181a5033e300c6098c051fe6093c15080870c5a0fa48914063980e14041e5831f004e302c034818500c6300c0d0819b1826301412780871ca5018e1e58c07063e018c60b80271816033c0fa819d1826093c1508b510a920dbc1a984451832022c65641f58c6a2d2c05680bb03ea30440ab8c1b1ef60dfc60a41f5804e302c31a8b4b0c9a090c6078f11181206d46028c070a020f2c0318c17030a033c14f8f4d041219943338e430e5a07d42a4836f06a6111460c84b909b5193660280871fe60f2c31a8b4b063e009c6058185219e1de43164635815a0c7c0318c17004e302c06783850702306c60a8f211f222e142a4855d088a11ac60e8c1f18060f2c1289089219e304c0ce8c0485970f1c31a40ad815a0f1c60c83cb183a018c60b82cb22ba306a165c027181602b41e58c1d034a304c0d18c030542301c0cf8ff3063e141489140ad830a301c0568c13034206740d28c031fe6307428082cb1836112409586670dfa1c64344861b09410b2e18f8c070c9a2d2c0568c130342300c0d28c1d0a0206747f980271816055c608829f224502b618f82cb015a301c0138c0b00d2061412780b50cf62d4460181a319c73b1460e4b51804e302c034831f015a06141278e7b1d1e0a840fc80130c5902b618f8063182e009c60580cf0116021c0568c19180a0c740cd819d1806304c8448827888a0da2326c31f004e302c326808700060034602819b033a300c6098b511ef11936603831f00c6305c0138c0b019e193460f855d1e423054413824f0492090c6098c0d181e06948258c1d21a642542808f44950b1bf41fb4827819e018c60b864d183e15747908c15063e009c6058069030a39ec31d90d28c9b0c7c1658063182e009c6058069030a033c1288e7b0c9a18ec10590d300f2302460a8039000a0c542a283691d9211147d786df08d6300a18fc0e7180d0b2e2a48c0700c6305c0138c0b019e0dac1b78353062a0c7c2228c19077a022c80181391806209c609819d034a30142698c1d09722a12063c07900120d82031c0271816031c60181a11826093c0c2819b180a021c60380e7034630740348ce316960dec75b85cf079239ec73c82cb00c615347818c1e80c7224c1b0820b04220c3c6048c1100c63052781c0c71806301c073819b180a021c0c28027181601a40d08c13049e068c60e8ce316960dec75b85cf019e03342a485ca99c7031c601814d059531161b98f5a8597031c6018c07034630742808c1b0a220de422381391531031e1e480271816061460380e7018e114c60e81a5033e304c6028ff3049e0a8490840c7980e039c1e48c451826067460290cf004e302c1218c0f188a304c60383c901ce40045a580c71836009c6058f1102ae30246088209053e0b2a622cc070792039c8008b4b018e306c05d86531812060c619c1571821031e603818501ce141475280c6827b19e40d740c7804e302c8c880c702791de614f844918221d960ab8c1a8c6b307c60c831d0ee5088e810822c827b0a8460940c7830a06840ce81a518063fcc3bc8c1c804f009c0638b4b026e18d2063c0c7004e301c06f8065034630740d08c130446061403b863b027a446c60683cb239d04f609b8026818f009c06680c7018200fc0208c09182a06fc0ff81fd0c160ae409e8fee804f009c31a8765183e300c05d80cd1866305c80685491fcd30ce0668c45115b15940ff4765a42a02ec0108dd7004f301c6018b4b0446037c3b28c1f242a06fc0e38c09181a00fc03b86370c7e19743528027182622b49094027830a06740138ff302551d965a583cd0eca00fc6718c088ecb088c3b280df030a30cc03b800d204930ce0328223030a037c3b28e731cca3014129819d182518d605d80cd1e0607f2111c185017603346198c03034630746038223241e080c0a68c1b0c6a13f460f83d91ef6159460a9205182d483e6198137180530ce9078c330445483e06681fd004202ec6eb8222986730cc2a4855f0aca307c60b900d81763dec60a8299180e0f5c18780e706e6483c1b08c130dc206740d28df31fe63ccc60e4c33817603347f34223819a2d2c111901d040630248e1821718063044156900c84472d2c0328185017603342a4855f0aca158c60f8c1707ae30cc60181a10336304c6028c0704a6021c06f8e190c9e195460a8e810e5616d42e7921703fa446c0d98c0d044609b413d8c0ea42f031c06081fb23860ae409e8fef181130ce2b28b4b242e30cc60e81a52019485e06681fd037e30245a58217182208546078307201b40346034c33982e114c0c28299025e37cc6195215819a44da909d213181d18d606681370c6948162238d1509bf137c39486e08ecb0a6488d8c0d049a022406681fd037e302401082030176375c5a5876507ae)) (q (ReplayFast.packedGroup 6 0xf7c60e8c19032612e405a87291ddd1b2e6ff8c0f233a1a2e5a582111c3d15a61f6857318160c7c2b48c0d078a02fc17a8c1300d20424602808701560f841ed83e3183a306460f81930972195c377875b235e16de5a58211041e3044269c307181d0fb62b98c0b063e15a46068109180a04342db8c1707c20f6c1f18c1d09a6306460f81930972162c1f689708b6f15cc605831f0ad230341e282f5182601a40848c05010e02ac01385b7183e0f9460e81930caa390c7958e408b6f06ec1e28109180a02ac00d854d0d162da437281930b6e307418983dd183115a60848c05235215a2349c2af0d9915a61e28573181601a40848c05010e02ac73d86571cf21bbc2b48c1f0d260f6c1ee8c17183a15342db830f182a37fc6078f7d0d922d2a2dbc3c50b6d1a4e0848c05010e02ac1e28573181601a432b86ef0ad200c41f6822c8b6f467c1b043ed9832307c1e28087015601a432b86ef1cf639e432a872b0b0e3ea42db84b9183a0f8460b854d062616cc1b083ed071d16de1e28033003e0e4c1c88311075e0d3460a4569878a00c41f183e507be305c60e8c1909720c4c2b442f58ae6302c0348109180a021c05580f30062064417a831f0d96198c34983c507c60f941ef8657182e307460c86ef09722fb418982e70b6e0e4a349c2f5021a042c2aa86cb0cc60bd418f8109180a06442b98c0b021a042c079803300623d9486b86931832427c1168de9181a12dc80f469380660bd486b8769182e0c7c0848c05010e02ac0c88573181601a4085810d1eca195c37783130b9a01a40138587072612dc87685f30b321a4a876c47909ed435e17a831f0212301404380ab032215cc60580690066042c0868f650cae1bbc365866301e600c460e90d7183212e45f682e7181a08b42cc85870be60e4c1898c1708f645ca86bcc05213e13341d6509f80d2161c2cd86938d2630327b2cf65183a0f541e88c17183241968b9909f23253d963b48e038792305a3b4c47722e51b2e17a831f021230140c88573181601a4043810d021602ac05a83cb183a0f241e38c17183211dc2b3911885eb0c7c17a45b78b0e08b460642f5983e16dc09a8109180a021c05581910ae6302c03486870caa1cac01986cb183a0bd42a6836d182d0bd6055910f0b0e0bd2365c573181601a40848c05010e02ac0c886870caa390c0198f65182e15343658c1105361da44488dff042230246078f1116951b2e2b98c0b0a9a01a40848c05010e02ac0c88e7b0c7639e40a58c7d018e2d2a343c10b02120f641eb83d3183a305c60c8e03223116de60f8573181601a4084854905ea0f342c38549183e30140c880870156195439585b685eb042460281910ae6302c0558031045a303417a829b1822052c5a583cd16d2082c7c98c0885eb21ac34386cb05e915ce09991908ad715ac2b985f28ad347ac1c940ab815643b460f40aba1ae08fc01881fd049a30341238c0f04a6304c2b48c1721ae02cc05780ab047e03cc01882990576300c0ff854920ca069c5a550659c3239c460a8df317b218f48cc8c088ad3435c01891a70516419460982bb0ad2307c12691379c2230322b4c0330ae245cc20d856902254196145913721ae00cc129824b183e30342b8859920ca45ca8d3d0d7047e464601881fca26f435c8768c1f049a326c606513586f647045a550eda1ae08fc0189136a1af302c1278c13049230340188e10a13f0f7c2cb9012a05f066436682af182540364508c0c839740340e481cb08d2306c0e3803500420dac60f8c0d017e0f6c60c85a70b1646e41c28ab4a01b00d41b64ff3831a3ada7f3c29f054247c27bcc06700d2471c6014f4d832a18ec033831f239e303431b800d0e5e093c605855f204d3d160ca8067063e3a2478186370c761b6c32e812f1ce2111400680151caa307c86b8c1707921d348e78549234d3c0e18f90d3182a3abc03c837b070a305c60d832b0aca11a41b64e89832a019c18f80030012001401f8e711812199c33089610dca15243a68c170ae2307c72ac3cd04a639ea353c069063e084414d8e411d1e1a9c8e74e3f9e6a306a71bc069181a022431b872f19cf1a9c609482d841e20b2652c21718112d461f1802704b6478400e8baa8fff1124034808b031a0f2c282831f004e090c32b87ff0dbe1cb489a8c04939f111425b84da9063302c60b81b500361a1c6f98e8f07ae09440348c07063e20c460d8157029a46f46088c031cf60a7c8ff4831863e302c60b81b500361a2c37e8c07139e463c2e98f7d181d20461eb806b049a0224364c31f180e063472a86c88ef3162c2db4719804e301c8f28feb18320f7477391e11816096c38c4635980e3fac60c83dd0126009c31a8c0f01de3b9c2ea8c0b0e33153460f46358a920fa43268635181119363298157017a304480e820d18150fa689c85cf180e46f42a483c9063e01ac1f48c090ca6055c05e8c11029a40746018c0b04ea0a7c35186a11d1e477a1f4d1390b9e15246038feb18320f2418f806b00da19341f48c0d0e32307c2a6902718151c662cd8cd88c9b0f7404983c9063e01ac01380d30c9a302c2a68c1f04c238fc606464d804e43b41328c0d183e0224119902e8c6b084c61943e9811208cc74341f590ea0d7a031c0630343008c5d58c0f2272301c072831d1832022c18a8c1500660ef484a83c70342) (ReplayFast.packedGroup 6 0x4b62cd8c42822704346ff8c168197043460b83c90196304c0898c0f03d2009c7958113181e03a40b7412982ae2d2a065c113181e032c605808318060a8417341138226307c0658c0b0106300c0c78087021a305c05580f30056009c12d831f05ea47845a5812907923044096862c85eb044c60f80831806063c043810d182e019c05583c507be0f9432b8c19183a1b941898453226a0d7a173c0e902de043470141e981d2044c60f80cb1816020c601810d182e099c60982a1079205ba089c31f021a305c0658c0b022637fc60741138106300c0658c0b1fce044a096c2a12341044e08682e7182d032e018812d019603a40f48c0e8197059409681130062032c0b74113821a305c0418025005600c401383c507ae0f5460f8c1d04ca0814069828b0226107c20d8fc4825b05940868c17010600940158031004e04b4131831f03fa0a641458113083e106c0b783c507aa034c7e28c1c825b0c7c2a48c130ab2157c096810d182e307c173c3d702df020c6018087031e04c607980ab0c5904b60868c17183e0f5c0418c03031e021c03380ab01e600cc0188027053204c460780e903fa446c327865701a2303433586e505ce05bc25b85a1075a30641898bed06ca3be460e410d8106300c7608083180604341f68c0b053e30441508c1309a6020c6018371169604b42a480ab01e600cc074820f05ea0f8c8688df3104e04aa17ac0ab05ea04b42a483711696083c0418c03021a0a8460984810ba6307a240c0e9175209d400788810d450fb62b2812c86e3043414c8083180600cc00f803100c6375c05e80bf03fa0da46fb8c0b0836120414f8c3285f30f2c60e42f5825a0f342ae8c1e826b173c2e98f2f183d04b6019836b0106300c05580f3078a0f841ed8c1d1832065c045831f0dbe00cc222836c821b04341f08c1d0106300c1e28197063e03cc05583db1832022c316410d80660dac2a4836901560c7c17c8c1d08c6306c0318b4b026a04b41c28c0f0cca37cc0868e430c7a302c03c800703f104d6019836905f230742318c1b015604b43328df31c860e1431e813505ea302a17cc31f00660dac2a48369083611140418c03015603cc0cb83cb1d16021c79d8c051816043c2b5413581d2434c8798c14821b00c40868257026904fe09f807a85eb083c416813f800e07c2096c083180603cc222812c821b020c6018067015603cc019813f04ae096412a8c0b182630340ca8089021a0c7c73d413f8106300c05580f300660094015802701a6035460381890c5a021c602810f02221db209ac3cd183e15c40ff413184ae00c4903410d8cc23a3c0988f2910d5032e14c8200810702ac07980330212042c0868c05010e0bd42b38083183e096c133826104ca303c6098c0d181603a41738069026a032c60b8769183a419460c8bed07a2396a065c2f50106307c12d8c0f04ca302c09f8109180a099c6098261181a0b9c07485670156032c720829b1822052c5a58c7d05f201fa09fc20f041a466c5a540cb85ea020c60f8265181601a40848c0504ce304c1308c0d05ce06ec12d8c0f01d2159c0688087015603cc01986831d1e3a043358e7b044e05bc1e78587019504d60418c1f021a042c2aa40838ace0bd40848c05010e043408580ab0106303c12b813506e204fc6f78c16827f302c03483d7027d0dc617a8083181e095c60580690ace04246028087015604d4343813f863e193a09ac109180a0bd40418c0f04b2304c12a8c0d05ce095c60581bb0ace034405580f300663a04335822702de161c2c580cb896e0eb460c408385ea0344086810b006600c40418c0b0196305c2b58371027e0802065c109180a020c6058567010e032c5a5806507ae00c4085810d19d2086460882b10402158c89740cb85ea020c605826304d23c6a041c2f5017a007c065820f1bfe2d2c0418c16819703a42b382f501a20424602808700660fb460e83d9026a2d2c6ff8c171ea603a405e80cb0ca6302209ac56700d204246028087015619547218135182e2dec00d413585ea0344019813506d10fb61e6806901d2159c17a8109180a021c086810b015600cc32a86a51c860fb46098c070ba61d721f6c0d104be30340dd801b07da305a2b3c10923550fb623b8def06e10bd66038567183e0f340848c05030e0fb42b48c1700663d4c2b98c0b0212301404380ab0056009401383ed01a6035434582f50e52304a2b4c567183e1a2c0158025004e0fb406980d50ae6302c0848c05015615341eb875a8acf1a2c0158025004e0fb406980d505ea304c2b98c0b00d204246028087021a042c055803312e2161c2cb8c190ace15a47b285f30b320c046068299027e06ec72086831d1e3a043758e7b044e05a43654569804e0bd42b48c128acf009c085810d05ea304c4b88597183215242b3876f182d165e2cb85690be525c61f682f518260434085855520fd1dbe345802b004a009c1f680d301aa15cc6058109180a02ac1e7875ba352467c88b47299e561dba365c5870a520e4c8b98313182d1a2e1f6810d021600cc345876d182d1a2e015802707da0bd4609857318161b2c60f8dff181e478434546cb821604341f685731816155417a8c13004e172c18085d5055e303c1068c108ad30afc18043ed85ea304c2b98c0b00d20424602808701560f1418f83ed0ad2305c3658c1f07ca))) (q (q (ReplayFast.packedGroup 6 0xbd46038025004e005c0c68187183a301423b8c171fd62e8c60c401785ea009c00b8c0f1efa03bc8f282e50646069c60f8c1d08ce0f7423b8c1b0e923c4460442e585ea301c60c8feb182e11ac1728c1a834f135400b8c0f1efa30540d382f507da11ac5d5831d183614448f3837f0837252c6208c0a87db0f2c00b8c0f1efa30540d382f5088a305c1b9830f09be0d7a191c3df04b6478217acc07004a009c0a191cd029a306c17a8c171fd60de460c8323002e303c7be8c15061e0fb460e844706be1b6c8d243ed804a009c0a182f5182e301c7f58c190646005c6078c9518163df460a80ef01260c7c8e6871907ba0b648ce91e1047e3e5a191cc07031a061c8d68c1c85eb053460d8c0700c637ac60e818d05cb30646038017181e3df40778c15077a400c6e88944802f069c89c8269180e0c7c0128027002e305c0a58063035e307433a83cb05ca37ac0a18c1920223de418542e5980e052c0d78675227209a409d847b08e60b9439780691816456c18542e58112021c6068c051d2a0c2a00bd19b1be2301c1e4806b034e44e418f80170022394a0d3cc070a0a46ea00bcc071fd630640128017182a01b40298c6503660f2489c802705ca39e4747835f088a050c14c814d034e302c10681f085cb0c7c09e4017829a0dcc6038feb18320f240359139063e306c282814b18220b940d78c0b0cf219f433a820d002e1a94397911704ea307c04485490b9e4032172cc07183614147f58c1906e6069a160c189089607d20d3c2cf012601b401281a7042630240df865300a200dc05e832317020b040ae41a78a26252a0c1cc071fd630641aa814d02ae300c60881831cf2069c60782f5182a0b642a48fe905ca084c3268c0885eb01b401280531ef6319405f81bf05ca084c60442d987920dcc78f41a787923df40778f111cb23054604829906e60c3c14e82d906c1060e0ab8c11029a300c6038feb1832024c035802705ea0fb460791e101de3c4472c8fe9181215240c181a718250fb633c8c07029a300c0c483c900d60c7c0128247035e39ec280808723923072172cc17180e3fac60c80930ba6091c2d4806d079201ac18f802718021a940a68c030312195486487ba827f305c605813f18123afc60f91b710622d2a09fc24300d60c7c1e280bf004a009c6ff8c1f07be0f9460c8c1d01160c4c89a91b10caa1cbc73d8e430c6e39e41af9121053204fc3298b4a83d7307c1ef8c1907ca307489a8313011606cc035831f078a009401381eb037e071c6048c0d048208cc8d886551cf62e6434b8e79044a0d7c1b0858d2242114422684531dee300c17291f886e30dc41f183e9839622b21b8c2ab004e217217ac31f04c609741328c13181a307c0ca80891ca90b9e10b8c090abe2582155c2ab16ed0ace61a8c1c85572584604803f180e019406a80bd23fa05bc608821700ee18ec0ff902723ea30348e78ee123f505be14c82b1055a0acc1558c031e8a304a09ac03f22ca301a098c20f01d23b3a056c31501d20ff42e980ac825330540208385041e04d468283531831044e60181951db9044660d837d0cde2d5c60982b11806112c0ca9182821b148c2a340f3831606ba065c3150ee502ae132855f10b9020e12b8083182e07fc2a4855f183e0f3418f8e188107095c456402b831a4042012c10d182e0f2460380cb0056307c0b7831f004a020c60180ab01e635d2015c113183a032c18f8025021a305c0418c03015603cc01580270222303c603818920022d2c8f083dd1832022c36f4111821a305c088874a819700940888c0b021a305c0418c0301560c7c0658c1f0a9a422460982591e4e303a065c0250222302c0418c03015603cc1338261182630340ca82a11df9009618f808318063b040888c0b021a305c0988c13004a09641338c0f1bfe307a012c445004a020c60181111816032c14f8c110262304c0868c170896306c0898c1d00ce02ac73d863b05ce0bd4269820f02510bd60888c0b015600c45b4913685cf15242a681ef06b6307c03f83071e5e2d2c1f48c0e8197111406541318106300c222811118160a84065c1310106300c05580f30c5a00960898c1d01963014012802b004e022c60c83dd098e3f140694131822630740658c05004e0344098808b183207a626384f68263020c0988c028223301c0888113183a09746068265183e02240558257181e03a40418c0300ce098c60981950cae1bbc0f4872f0cea034407980270dbe06542228ed309dd07a60658c05021a305c25b84c70ea63062088c0cb180a0444019801f004a00ac01881fd03fe156483c41138062044c60581e904c6481c0898c0b03d2098c0418c03032e043460b845301963014088810f015603cc0188f330cce1b9418f8e8b0112022c0088c0d18320d942a48c9b040a167415e85f283d3304c0868c1701e6020c60181e91e66199c37286610226302c0cb845300ce02ac18f8e8b239e48320f4c11318160a640418c03032e00c410091b503f9044e0418c0303d20a840898c1283d3043460b81e9183e15340418c03032e114c05580f3063e3cec74541138226303c0418c03053e387a0f4c113181e020c6018197021a305c22980ab01e6096c18f86df02df00c4044808b181a474460c41138106300c0cb810d182e114c05580f301d2044c60f86df006202240458c0d1832) (ReplayFast.packedGroup 6 0x34a128cc0f0092031c6068249063e005c5a58065036e022473d8e8f10d60a6432b872d036a02ac1088c11003601cc012802704a2306404980d304b2304c1508c030286053c222847718362ffc60e4251981e01240638c0d04920c7c00b8b4b00ca06dc04486570d9e1de20dbc017169602ac1088c112346303a0dac0c7036e3032063c017169602ac1088c110416302418f8c0f003601cc03280271de226ac5ec83e107b60f8c2e78307182a307460c8c1f180e304c1c0808b04a2062c75b40ab863e303c00d80730092009c0558c1105823bc406383c507c20f6c1f18c09183a306460f81b50116344c1288e4305ea1dc2160c0ab18220c7c607801b00e6012400b8b4b00ca009c60680890492221c7478e4305ca0b0406983c507c2195460e82f5a05e323460142c1981a024c3da82c118310b966068089063e005c5a5806504b6096460f8c1319ce3952055cc0f003601cc00b8b4b004e02ac60480c7181a06dc1728c190126034c12d8259183e304c1e686a685cb02ac60480c7181a303c02481b7003601cc00b8b4b004e0e241e386a71826096406987b50583155c2ae85a7183e162c3db41b784920224607801b002e2d2c03283c507c21b2460e40c7981e006c03980171696009c77889ab17b20f6c2e78c15183201041c08d048157303c00d80730092005c5a58027015618dc72f81b71a26303460f83e31de102ae00b8b4b063e3b0a00dc01b182e012401380c7183202ac60680911de23b9c605806f1806005c5a58ed90dca19041bd831f1d8218cc1278c13060e3044108807e8157305c02480171696031c60c8ed90dc6390c18f80ab181609244358887058218cc14c821118060a763668c108157087c60b8049002e2d2c0638c191db21b74375801b004e0cac0558ee70b4e307c047824d0b161d4c602863302d2201a063c29d0036009c0498ee71816305c02480c7183e096c069806f18060b0462c8c0c85830f2400b8b4b06f60c7c03282491126084460883071826339c1508255a39e3a3c43540c78792005c5a5837b063e0124032825104aa08446088307180e304c0c589ab181a38dc8e78e79018d0a7600d802701263b9c6058c17002e2d2c2ea8c1f04a209541058c0916de384a12ac01716960c7c5cb401b81a2005c5a5801b04f60c2460882170422302460581e10aee258200dc049182e005c5a5831f06f6006c1ef8c191df63b6200dc3c5182e005c5a58049063e0dec31187a5183e006c605825518320f7460e8811174a303212ac3c5182e012400b8b4b06f60c7c3d28623183e006c6058ed91cf21b947ed86f90c82173c0e583f9007200fc8df900283970dec03e41a787024254682831100fa16ac31b86d1071d06862c583d300820e0484a83111a06462c2998f40809301246058549034e175413b8c1f04a2153460b8027079a005c5a5806503420d4c1f08c19183a022c36441a78092302c2a48f0f04f6307c06882550a9a303460b8f21182a15fc1b583531e920c3460c83d3002e2d2c18f8381109a462a0d0c07301a600bc1b540498a92409c60680271e1e307c126825710ba068460b801716960f14195831f06f6204460e83dd0b4a3064189858b002e2d2c4b08c09007e095c0ff81b316ee01944a791c3042e300c6088049228a05cc60241a184ae005c1b88b4a830b38ac0ff4183a3de300a031c2471cf5005e18f8c07002e300c0c48067030a303c89c8063183e060c60b855d0ee60d4c0d08c19183a40442808ed08307301c7f58c19002e300c012818308a630740d380872391069e0c28c0f2272005c6018067180e062418f83c90e5e19d40c18453183a11140318c1f1fd630641ef802723ed060e603801718060c7c0c28c0f2272060c60d83c9031221d40d39183172232b41b98015053230541b28f7b0a92055c05e820318220a7c60541a7830a303c89c801718060f246038189063e21d40c18c1b00c6307c7f58c1907be02240068011181a04ac1b282610b3619842a485c70cf218d46714183879206241bc844b034e00448c14063830a303c89c831f180e005c601818900ce0f342e98063182e060c60d918f089642420c1cc1703061d2a0d3c3790581018e1e685a9030a303c89c831f180e005c601818900c6069c60581cb0112022c0438c0d183230146f58353088a152479d908918260a6474a41cb85ea0c7c1e680171806019c0c28c0f2272301c0c486570e5a16a403181a71816174c280862f075e072c60c8deb139e13c20e5c185181e005c6018c070ffe1d920d3c56523ce3fa45b381cb06420dbc7ee820080c70f340c28c0f22720c7c6038017180606240338c1100c6307428081a70cfa19d4352872f18020224006820d181a448c60582992235061660391e5063e005c601818900ce03bc1728c1f079a06147888dd718223024011815d053a305c8f38c0b053e09449008890853b005c601835503060a7441842e5980e009c5a88323182e3fac60c41859efa30540778c0723ca375c0ab82e50046306c282837f030a305c03191e70a22106a0c2cc1b06fe11141e6831f180e005c601818906aa3fac18781f5030a1212172cf7d182a005c601815718360b942258449182e0bd60318c1c85cb306c1bf8c070a0a0f3418f80171806062454c851100c6305c7f5830f03ea061660c83dd0309069e07481ae802f)) (q (ReplayFast.packedGroup 6 0x3414c807b1806065406a8017169603246078e711c9a44b2064c07b002e2d2c0b78158818f009c0068003053201ec60181950036035400b8b4b0702409403c40ad837e3fba013c01b01aa005c5a5806500f6300c0ca8e7b0cc20a6401280271cc64752055c29900f6300c60981950036035405f801716960194009c7d7181202ac3978e7b0c5a18dc74780050026434c03c81f9182a0dec2a48f21182d02ae00d807b1806035400b8b4b011200346068e7117b237cc60a863d21a501ee03d813b009201ec00d8017169602ac60582ab0c1202b2055c01b180e01ec0638c1708ee30740c683cb08d6306c282801716960e1428880ab01aa01944a58a13104207b439740c781561b6c00d8049180e01ec22280d5002e2d2c012837b07922fac8758363183e30642a4904b181a0924328818d0d9a0aca056c0ab0db6006c024807b088a02f400b8b4b0556152464e8473182e47cc7fd40ab8036012403d8017169602ac60582ab0c1202b460d84611c563a8400d8c0700f602b460d8467183a14040558c0b0cea035433840ad80f6006c00b8b4b009202ac60582ab0c1218dc06a80b9016e00941c2813521a6302460a8e35037e0ae47f740ab8e2218dc00d8c0700f6111406a8017169602ac1058211181230440a78c1b070a14148b290d3093e00e460a842317b215146068ec90492305c1e486510d26339a055c01b00f6035400b8b4b1e6a306c2358c1706f601fa03dc04900f6305c01280270286473414c801b01aa005c5a5837b0156304c15d82af18163044108807f0c6e397c5aa801b017e02f406340ab803601ec60b8025004e050c8e68299017e02f40558c0b015a031e2a691e3183d02b600d80d5002e2d2c12787d71812301c0c580651c3230545ec8255181902ae00d8c07031601ec60b801716960dec01280270286473406a806505620aac60885491c323c2c60a8c1923b6474c31d8c1f23ba395203dc025004e050c8e6801b017e005c5a58f9123b2472a024cc0f002e006c13480f0803701ec60b80c700360f848d9401b80f6305c00b8b4b00360124605820f018e02ac60181951826063c602808f00e6065c60e8de7183e45bc06440ab815a02ac03d8c1700e6006c0248c0b0486005c5a5820f004a009c0a18299019218dc72f8e4103e207dc60680070a92024488c8f2d01a6306460a8261034e307a064c0ad00f6305c00b8b4b00360124605820f00fa3e4460a40ad80f6305c03980171696006c0248c0b041e03a4013811118263fd460680ad0a92221c72f8637019211ac71f40c9802e2d2c00d80491816083c013807b182e01cc0888c131fea30340568549110e397c31b807d182a031c601818f032e301460e808f08de118c069911f019102b60888c13018e01ec60b80171696006c0248c0b015a300c0cb8c1d08c6306c7908128815b02ac03d8c170092302c00d80e9002e2d2c2358477183630741c284fb06a604c460c86f907ee02b48014111818e01ec60b81950332060a063c0ab00f6305c039801b0092302c12180171696083c0748027018e30340488111182a01041c0807d1daa18fc04586a518320f6c06982611802307a088c07b182e0c540638c0d012201ec60b80730036009c088836b1fea034c1b48c1304c21d1a088c0171696019400d80e90092302c121807b182e0f6c60c820f07c2307480886a107c63f9460f40c7815601ec60b801b0092302c12180171696083c074806501122da473d85490c7601f460a831519ee33a460f407d80820e0403e40ab8796307400d80491816090c07480171696083c0558113182601ec60b8073079a0f1c60f8c190126379a055c07b182e009401391cd028611dc17c407b86aa006c0248c0b0486005c5a5820f01d2009c8db813f06f60f2460f807b181a024413080d300de300c7608775015501ee0248c0b002e2d2c00d820f04860f24074837b112615248db8c1f06aa04fc0dd807b1826099c0638ec118063da40478093180a3064189907f0262161c34a86ed044e05a41c940c78092302c04483c9002e2d2c1bd801b0486083c07480ab80ca38ea03dc049181606ec04483c9002e2d2c1bd801b0486083c07480651c76005c5a5837b003601246058243041e03a472581951806006c0248c0b01d20a6414d829c8093006c07480171696012411f826504ba307c60683cd0ba6068460b837b00f630242e280ab0a9216d2055c0171696006c0748049047e099460f825d181a068460b837b00f6302413483cd011202ac60a8041018e086460881110c2e175c2c140c7802e031c5a541a1809209746068265183e034400d80e9002e2d2c8798565182a0d4c0d08c18818f45bc0e5407b807e0854119826f00f502ae0df920a8093006c00b8b4b0092305c1e480ab0a92157c60f82470ba6031c0da8215181217142da41b5802e2d2c0e58039008200fc8df8c14818f174c1e4801716960dec07486370c821b6c37e84d88157012460b801b04d2005c5a58027203a302401f8215039618fc352827103fe07ac42e40498aca0fa42b2802707c6217200dc0171696303c00d80491816095c2b283708093303c00d8073004e06d402483cd078e307c60c825b0126034a024c1b7036a031c60682490112005c5a580ab0422304418f8c0f003601cc0248065004e39ec747886b0532094460f825b054a) (ReplayFast.packedGroup 6 0x16dc0fc85890bf2122474f83e101a23d5c13e83550b1a171425784a9096201cc1b480c50b6e07e42c484090bf23a7c1b6827d0be2108c22083290b96442c28c8e448b9715dc30d8b388b13187458341a78be2069c05083be83f33a7c0fc807306d203141f08b1701a23d5c24485cb0be2162455d9059034e42322e5c27d06aa163611684568b13180452344578812135c22b870d0e3a1d5c6e385890b1a366a2e2c4a91bd60da41f08fa1095e12c47e08b268b6f048409180368b6b04cc3d445ab88720eea1f6c18707d916760c390b68b2f039c8c7439b873645ea2c5c08922a1036606c911c8ae70f3477f4571879e207a2b7c3b10d7515ae1e48c448ad30234774456781ae3a322b1c4a9229d15662238d14845f05ec117452d841220ba277c2dd21f9137e3088a9c89b3103c70b44d380da4332240c28b20dd11861e28daa85470b4c1514451851214b21fac3f5211d11366f583be8253131c094441b80b6388a1f6c0d923010fa61dc882287c7063c8a043db87a20ec4280877b206e1d7a1e9c4c71bd10dc6130859b1f310d962f48b5286c706643c0411182220de45f9411182220dfc1c28bee822304446dd434384c6080a191cceb1c110c86300835b0a2e07bc2a9425d86b6097218fc35b1b210c1e2908fac85f7046421842f98be20a240b890b885eb14dc3ce82bc85cf01748bf42e5894a0b2e270851085833e4c43442bd85020a5215cc149056b0b1c1648263030905be09d8e3102de416485942b3808e0cd436c809a8563077439986ab22ce14da157c1a309e90ab622e85128557186c4c542a58c2233fa14ec3c920010a6e0c481a884e30a045a740498a46018c08687f50382015c024426f8abe442212ec5fd0e161cec43e425787662fc212ac25504ae255a12dcf7106d1096619989de84af255412a832d1299095641a895484a30464431424d87a23fe2124c2211f0108ce0818e2c844f015405141fd9ee20db20fcc4b1167507de0ed8f0083e7187456441f185ae27fa0f6c2d712f507ae01a822b046209842e141a183b6068414b41bb837607ac5cf820b1a6507ae10a8207173906ee6968b9b041e34a20dbc04701b205f47fb816c82d305a430941b58b7a3d620d3c343088105a62ee85d902d22c7c4fd897503b60b5c3e741a18f3a14e20c1c68d110905be02d805102bd05a62fb8b210aee3c1209fc1db0fa504d61e183bf062e0eb2038c09300e209946a8413182321c0a094c19f2029044e2f485f1058d04465f9838117f103260428241046a3a1a063cfa92266167a05cc28103ba0bb41108b8302fe0a52059c40f22a902b62548fae815704646a184308107196c08e407f891e34aa03dc1a509e9018e1cf85a48093028405e8e0d0459009e2f785e7058900962d5851b0d31006e0728062802f0a6c17d401381ce3daa007c05918c900361f985cb07be1692003c00d0532003c605807b1806001c00d80491c6a30247868d48801b005c00d80f1001e302c003807b1806006c05c80b7002e2d2c01282ab0026304c0068c0d1e1a09346048c1f1c6a06fc2b782b500fd00360098c13001e302c006807b1806005c5a5801b01aa00940e3900b180a39cc01c803f03be3022009c01b001e302c006807b1806005c5a58007016602bc06a82531d12307c03b86371e9a20ea007c007004a093c609800f00f6300c0098c11053e001c1248c0d0036003400b8b4b01aa39cc020803f182a2f646044013800e093c609824309a500360038017169600346058243049e08448f88c0e801b001c059801716960034609824504a6303c60f80ab02de0b9c608400d800e02cc00b8b4b004e0ab40068ca51821001e00383c9182e0f34165400d803602f40df81ff0c1602e405b80171696009415682b518223fbc10c8c150106303a003c01b017202dc00b8b4b004a00340038c0b0026009c15682b5057a304410c8217181e30240df807f815a020c60a402780f6300c00d80d5017a005c5a581fd040615946038c1724064002009c07b18063b0400680071816004c03d8c030036035400b8b4b00ca3994002803f0c5a302414c802680270094043800fa0163012003c00f00f6300c00d80d50026303c003863d0c7e19ec3528c0704ea062478b4007801e006c06a8017169601dc03f8003000d01fe03d8ec11805001e0098c0f001e01ec601801b01aa02fc00b8b4b00ca1cbc73d8e6516fe18dc7478007088a01fc0f9835b0a920dbc60b4013801a01ec601801b01aa005c5a58c07031247a2007c00d002e16da006c07b1806006c06a80bf002e2d2c0328c13032a003460582a1002500360078c0f001a304c055c017169638d4604803f00360aac03d8c03032a03540328ea1223607246068563239e18ec781400f801a005c5a5800f042a083c0638c09037e302a007c01b01aa005c5a5807b1806304c0ca800f1066302a007c00d002e2d2c007803f1812009e0df801b017a07f2007c07b1806304c0ca80171696019400d80d51cca0034609807b1806006c05e80890006003c60680271812070406380ab0c6e397c0648b811815032615081f0818f006c05e80171696083c0fe8c0a8157006c06a801700ee2d2a013c00d00f6300c6098017169608540138c0b05421e82013d209001b304c0558c0b004e031c60a8025011230340e3808b1832006c05c90f91812))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475a009c18d0025093e0108350802f093c00b4891882a32f235dc3c91eb9126682e899d0d7612744d644939122126424988d8864f0d9c1934a6b8be63abc21b90c694c71844688848f1629297652e8aa1091e2a5a52ec49509362b8a098c38b026128be08c8c92944f29ac26b8a629127224c24c8f8a93a330b46138c3b19e90f662fd89d086c70f641b14a1b80b600da3e3c1190f8d21d643a8fbe9427184469d49d7850214aa4e7c61d147107d614081f4939b18744bd47b7a19604643db86b09343125424d8ada92e31844688495785fa0b0a4aac61b1311253e272850e929b148c8284945a04e415c2d048dd8b76327a462c2dd05fe04dc16148ad85ae2812449ca8b15dd224668e88dc82bf014c0af488b895202ca326c5250c99221e08981849103073c2d1487d82b23dec2204875882221b68bc810309a113ae20b84eb1f1921ae47e89c5012e2b2a431c0bb1fd9215620885f290a70c547ab48499536123c547483b834a034a41ac4e11b7120ce14590bc8a6b04cc01b452b8802046429a842a8833106429547a58f4a2a0a417cabb105b20b44174831894a185a417ca19105e4184755482f9d5633b454b88d30bf640fc355910713cd20b650c82d512a5209e833850e9043401455d481f8b7e1704069481184421c8a407d02104611e2613c85d68e8309fc3c44723871610240b3872309811cc639887412031202640483b3076231a2404cda9076a31b212bc25707620ed45af4807848235c2401c7c105911b6607680a48033006436c471980321c6220ec01908391d2600c8748815b00640564531803214c220dc019083516de00c85b68b6b00642da416f803205ba17cc01905f114ae00c852a836b00640da400f8032003a3ffc0191fdd1fde00c90f88feb00647d947eb803241e23f3c0191f451f6600c90c88faf006463247cf803242a23e0c01920b11ef600c8de68f77006470940d38032034a01bc019006d1ede3838c928f6b029407685d6899f3c7426745758a5215d23d4c0cd017609ec27747a595262a32210c031084118161a38c2b0881015605387dd00aa11022b6c0a70fba015c08644ff803215b220fc39f1f4e133c20f817086770cec21d425784ae2d6a0d8c30f066906ae13f8292815334bc2808d6480df085c1088d4e80db06c405481aa803301b400c886d09fe1812036c88b0033006416787a90f6a1ef43da8019059e1ea43ec87f709121e94424806d00de056408a84ab10aa100421587090d6620243f381d705791ed600c87c105ae1faa3d4c4b30fed1e9625787f68f430f241af4781896e0e923bec4e1101d1de60c681a88eeb08345d847739ac2351c2a68d668ee308545e5476f8e621ce435e869f0d6602e23b4c4091c351d962cf85a504c244fa111c25f04450a1e143828113990e1e28b83868ebb39ac153475b895614423abc77d187e06040bd8c248eab04ec0ae4753812e001a0fac2fb023214d2008d183002207d2015c501005502761e383b307ee3a8c04e474b811202140458c5e8e9316dc21f474780662f5a394c61b15a91c662f9841d883e107401b47118a5217ca386c3e509ed1bbe1e685d307f91bb607e91228dcf21a48c48546870f1cd4373873f0a720e1c10585528d830b8430386c08dcb0d6c41f418f8dca063c0c4819519f51b96372818703223352372ccd1199d1b8e1ef90de8db302445c346cf810e39da015c3c701ce00ac76f46cd833a42ba365c4d715411b2675e86128c9b19346f146bb893612644d046a79cba24b4352c1d903b62642351c4e3099d1a8604482411cf51a662b88ef321d505ce0b987ad087902661df809907751a5e2ea90e48d2b076c1384693a2aa17b47d6468d8922102426b8d228d17103c254843a8d0f067c0ba4683881e12a421d85631f4a0c5483540ad881e02b425485630b6e0c5421d4671834e05d40ce8faa8a63416401b853110b519be6b18d9d040e3602335c51b202d199e1ef83a48ccb238424d88d28cab00cc01181248ca318d414b464da0d6214a31fc16708063f5c74e42638226098c1b2463593b6232408c8a608c5b017c76646239c0e462230bc40f087518262ab8f208b9717bc15a413f850204fa2c6c4170b1917162a3810d064916ae52e88c50232275a2c6c58d0995169e07a87b88497093c1258d708b1b105c7e784c508fd162621887af057914d63d7829488af1384287435588ce13147e742238bd617c411141f982163c1a0d3c10f02ed01ce25780730512069c30e8a3904fa122425784a91bd60da41f08fa100e60a242f78f57039a169c1b681a70c3a2c1c5138423163644444ff840905a6184c3b187570a32172c88541a7895237ac1b483e11f4217bc7ab8073039a169c1b682890962122413e835503f214d42c481a715662a7c22b8a16834f12a46f58f5706da0da41f08073039a0a242f78fa10b4e07e41aa8489096214d42c4827d034e16341f58ac31436115e30084568b1b0fac56741a7895237ac1b480bf0b56069a2c4c4b10bde169c7d08a2f16462c744fc915f12e514d67078577156e0fac30f8ad283f312c425484af16322ccc5828aa9146e102430081f91656383c2bb8dc3166d07e625784b1155209f42f885190eaa1cd429a880306522b1c2d5844080e712a46f5836d096212bc0398f8519fd01ce2e284af095212c40398369018a) (ReplayFast.packedGroup 6 0x65449482a70ed615dc85a820105f5101e4a3849512b90bee3da82fa880b0a9c0ca876b0aee24a485a8201021a1f7417dc967157e23844d98c0915ed0a9e49489f3032b0a9c24d819514310a9e1538195117e0b2e08c883919c2184a153c9d5032b06546b48195116e24a40ca85fb0ed615dc85a8201059604343ee82a30c261d8c38082a712590b2e0ca85fb0546184c3b187010596248c4908e0b065a249417d8f7516c61632165c76b032a24a485a82a30aee08042fd86130ec61c043da82a793da26444f38a051c16025c0f789f70956316a151c49b13cd06560ca85fb1f6a184c3b186ab220e35620cac929032a0a8c08683290cca126c2448c0f080629741658aa6832b1dac4948195054717ec30987630d56441c44f8a3f11610656332849b0aee441c35786a90e7e2ad435a848f093609fc2fd8953156207bc28d866b1ca2154c15182a70b5e1014203835f032a11623b5c61b148a24a44b8861b1416186c48385fb220e1acc3b5861309364012607c119205a441a604c1ef03ae025c6244a3f8bf6218474c4a3386121a12494d061146624a416b82d3147d24a649482d522d928ce830861d138241847558a33181a30248308c0b0c3a273c0eb8e990d5e1a3c2bb8385043a07bc5984a33a0c24654605857718124184606861d1466184c3b186ab1d32273a519c5f70bf628ca606d0611ad1302e83082a4981341844e649298c3a24a2602cc0505aa301e16b89d4980b24b4169893698072f4449646f18de235aa5d5d0af15b1249e810913121460c2a342c7e1098a0562296c1e70eae27442968685002d10767038f95069610745d542fb86b20bec4934c01873e20ac8e2809897ff15742788fa897f73e540634bf59efa417c7bd47b5814a33643da4bf38baa45d25b3c17702ea00c4066822b16cd1a5e851869687eb065c1fa4bc795ee2bd45e3896697e3186c53f4befa1ca3ea411580d1193d2f565bd84f11f092f1e35b89b292270cb46c849118fce1c62487ca55071629b2454c32522f205c406783a6914f1dc46308911122631d448745a386a633dc2d148a589523ec2103c66d178e081c5ea48a3914e22944548e0b11451cc63988884961f18744554a8f867a213a52cc0571fb1164e0b3859291c717fc0f790db0d6d236e1c48f4891b3238c46c840911b520a64148584947f187449848e3880610044714919923228ac2fe8a3e923317fc3008b0e922f2a3c52c4915936a025c561490d9232245c48a8ea91219122e47a88df091623aa5c6c39f0ff109b60678170804b09b40124ac7971a2b1a5f6d0ab15752fae5ae854697d30d142a34be780420282436c86d074e3f240678fcd09992f8e5578b8b11f914de1ad853696cf2d9c5db4bd99862322400341cb807e072a5aeceaf16b92f4e84580a0979706d42d044ff834613143e441eb89fe07ac01b485197962f12216c42d070221420e8c52303a22d4a5e6c3531e46167a102c0d104092f2e018917897770d4c5dd8035179522ce82d88b2975303c406945378a2e153c7e885368a5f14bc0f5c1eb17512f2e2978bb68b1b12ac270858c978b1694130859e97770dac67b835301a222025dbd0630b3d031e3eb9063018d2ec6115800c97570e8c8bc4ba9873a16920f9c1f315ad2b6656c84cc974b2cec59384d7162d2e7e2528512973b27344c542118fc2206410889d096ab2d543d344e789d2139c3dd4b6996d22062234c55708d12e6e1a983bc96972e6c1c08b4a97372f9c1bd8db6883314a420c4b998f7a175a5c5c83f10320ddc6188007171605f4648441999ba106401b4b9786a633dc7d44b8d87020dec6cf4b8b99420ddc6514b878a5233ca5c0c0cb0bad2dfe019834e96f716e42ba4b6f8a4e151a5b4c757041627425a5c37317d12ade55b8b4a96cf43fc1d2426fa23609bc8724b5f97a22552599cb3317812d6e5c5838106e62e325aacacb041a2b4c5634b0595a62c125a9c10d0fae3d225a8ccf921ca16025a7d0070bad2d2e6d6837b17c12cde6b28be30416360a599c37b1af92cae1048bcc801b00342d048299bd615747d4481b97ea0dcc5fd426184c208aa3b8c7711b462eec1078d5a8ee335dc3b88d4c90272eec1bd8d6c900b01741a747cb9d562aea3c2c829102620143e587851852206a56ac5451e7908de6a38c55046e35c213ac38306fa369a03bc0e1041e09d4727807695232a445898af9091a2aca565cacb15a92c7630d89c884b7158412d4b198432085c1088d44960b2ee41b98bb68d972a9c3658aaa95cb2ae430f8aaa95ab2f141b98bc695a70844565c38106f63622563cbd306e62f52400c0df035d1e9e40087a6956f0e141bc8bdc9553187c51c497392b20e2c4b9473b8e761bfa400cdc110012a761988dbf19912a6e30f8b3495271f9c3e0885a94b32dac1a090930786015c05080bf075a383a318c6310ec1048664b8b6b1f5a048409187e68c63146c31849ef896a360221fc5ed087d27862ef842e93bf277c24d849513dd277e4f0848f13bd2926524849514b126864d98e9912cd21264d08848951f0d047dd4a8b88222b943e44a83851e177430946ef96ee44242eb464d8a421932074c0e90ddd093e0df824e8d77039c35d429d81be0a720cec19d02e907e615b81f885f30a2c17c40c981b603220fbc2d703ed26761f291ec86a3064431340e581ca)) (q (ReplayFast.packedGroup 6 0x79c0ca82b90aee1a0c17442b98c22018482481e799da018206dc75703ce20647bb89d080c301842bb861119fe018420280da8323184422c40db8aee065406d8191057109ce3088cbb05ae25520c8c13b05f612ac6ec816080c30184830861119fe065406d806120c20b740c8854706560c14013419185ba09e436c8f7b0d06410c0c8843904e61a146ac419184e636b45f0837b1d550186030861119fe018420284ff01b61b640ca8611216a09dc2a381ff0bde179c86e908303fa131425a8d5910be05140888eaa80c301842df41318a8e44540134061880a13fc06d86d90322065485a82770a8e07fc2f685ef0bce149419288c510660b241b6817111520eac0988149029a0182098c51109aa14b442f814502222a2454b8aa7156a04c44f3452d91a6235c63a88e089ff13fc3088cff080a13fc31180db032a184413c8f7b0b1913fe2df84051c0e3e5431180db0db206440ca827904ee3dec0ff830505863264262850f0a263f84889846722f213fc3358983113e254c372896e89ff137c34286131202236446488b70c62241222cc61b197634441658906883b15dc15242a78a1e144c2528fc481b7036c2bb861119fe418415342b98c22186c65d8b1d1042255458a8a7f0502389a153c0db0aee18441538cfe855b27cc16b8966854f036c29085470fba188c70380db0aee065420284ef21f60bec0b882a700a63dec22c9040854f06540ac82bb0d6a2d7a099c2ad0a1d036e06d8c0b02650a2e8308cfe84e739f40f6c61d03d9036e0998191032a101406d827306160a9c5fa828a854f151c86c85ed0bde0ae2145c4390866056429f8f4a84e704cc0c88195080a036c2f3854708722fd418582bf02b108c627a83e50bad036e0ca813303221014118868309be13bc83085c10ec61c7466287b50b9e21d44488c6109da036c587890d03270b5c4c840db8e9641b46ce8c6f1b2636c468f8db501b609041e8819309721f44139423199ae3eda099c133054a18440ca8191080a42d41188133051612d426f87b50b8231843b187010e3a228c1538c610a8e17b42f785e7056a13142e2890d06162f243b8814510bd0a9e0c88611032a42d41188133051612d43ee8c6109de381c0b8832909be17043b18701083a1874153441d8c222b641ff84291a750a2e09982a5032a064420290b50276420c2f7828b0a8e1b9c5fa8158864b04ec255864c8267065420e85470bde179c2f68405056a04cc192841d0a8e179c2f681950bde101415a81790322425c30885830a4e08c4292813b224a0db43da84ff00c2052445344ff829a144a030c061006e1e145c5879a864b10740ca81910a8e17bc2f385ed064a131416e82b4883b10742df44599c0e3e541a587d7063245e220ec623083a06440ca905f1ef6116416e8e070616056415b82bf0a7e2d7222ccf7b0c46065416e8e0709de0c2c0ac817105fa0adc15f8f6f003a3da466b86a2883b0654311840505f712ac3aa4191832a10740868459067e0a141a387c10a46216c0c882e98c3a3aac24a8b06832306442bb8574832311640868347083a167c7be8fd90bea10e4337859f0c22043422c85830bea0c1421c841d032a148c19f8285068e1f0442d84df0b821d8c35f84ff0baa3f648ba8b6721ca087c6b482d705f63e6c17481910a5a227a337c611146636922fac41d032a184408684590b06148c19f8285068e1f0442d84df0b821d8c35f84ff179a167c7be85d505ba439410f85f51ad20b5c17d8f9b12ea059c44f45f589da36d46d68be106f61b2a2cfc1950c22043422c85830a460cfc14283470f82216c26f84ff21321694813840516ce15b410f841d06160bbc2e087630b3e1afc21c8e7d05d20bec46482d70fc11706308876a8b3f1d8c35f8e7d05d20bec16b866e89ff043422c833f050a06541a387c108223e2429186110b06170418283090baa167c8ba83a1058613fc3dd45c18a4618440868459067e0a140ca83470f82104442a85f510b6107416e84ef15b20c2c0b282ef0b821dae309861d0d2f07b473745c18ec61afc73e8e9b14ad16360b184b5027605622bac41d05491166202810d1c0e3e5420e8523032a1844311856d08b215dc305858d0aea429413d8305214602ec872855f05863264162813b175515d6291810d0aea12d442084ef05f2014c14290fd061603c4708881f21c915d6086830b02c638440298b5288b30434311841d080a381c7ca85230c22160c5fd8697176e014c84c816302b20d5425a441da0c21014308819508b215d4244810d050a188c2c6841d00a6058a2dfc6110b0515d616e85be88b341840ca852308b20b3c30885bf0ada043414286230b063e542c6860b083a115c02988290aea17042af822b0b4a143c26386b592aa19ae16b8b69116d16fe2b68523021a0a1485a8e07176e1a5c5fd8cd700a60c2c17e82ff1751116622c85bf021a10142b68523032a184431185831f2a381c3058457105215d42e0822b0b4a143c5eb87e1228516fe308810d0b1b148c2c18f9517de16fc2e08c9f0456169222cc10d0a4615dc85a8e07128a1164202869717f6014c5e8889f0596259a22cc5770a4642d44a2810d1c0e101434b8bfb00a6300a202c2dd03290bee49f893b07d624e2153c9b9135906561538937054e301c0ca42a7832a0b54169892c832b24a40ca8a25080a) (ReplayFast.packedGroup 6 0x7b477581a70bde182c318903d20c202e417aca910cc902e6442873901721a7c17a86a514bd0bd628c82f50bea1f3234fc8eb0d6a237a332ca7d12062c4c4eb8af88bdf14cc2c042bd85021da20d3d03d1502262c4e5890920c2344408c82bd0d5e1cd43bf8331104102e636286b30d3e23444d18ab30172293a0afc5371cde1f8429b81ed059e069c4df88f512f240f4538815f1a76046415e86af0e6a39b43bf415f8a66057c4df88f514e217d474f85330efa16020d3d03d1b4a069c69b811915020af417a86b10bbe1c1c73f8aba834f40f429981e10e82057c54085331576069c2088415a11a0e7c00c910d1f0a17bc2f384c50569069e6d28b27174a13b40b38d090b0210540d38664882b372420a47e18a6e33fa3e8c11912c91f364d88119115d1df630586308a6f1e4429b476f92de1ad44c3466f83b62a72228c77d13110e1e66483870e0902b62078451015914de35382df0c0e2f3c5d384890f9a14dc3e888cd1532278c52689d7151914de2bd82df0c0e2f3c5d384890a6e2a5c4f3866f154114de29b8331153a23b453481f513ed14de2998a6111c22bdc4f98bc713662b8c14085170ede0fac2fe85370d1a2bec55f85a915ce1e241cf80988f9b1f3455587d1960e2a7457747cd9906342c30f866f16291206303803103fe12023cdc607110e0b0a3c2c1671a11050617f814105851dd60378bbc8827104c58c8775175d104e1098209042e2efa205c34908162f6420989d08efb187c4bd4027860a16848ba80268eab13b43aa476b96ea1fea3aacba519991d2e06981b519ae22023a4c4e3072e133a3a0c9cb168e242450685f515011c8605f839901311c463998fd48de70a0434646bf89c6143a2fac1dd0be91ad6200848d0fc51a9654e8a6680c7034c66b809880333e9c4158063221a218c0cf80188d472fb45a1466d88222b620f6c1ed20c23bac336468593be0b5c203466f953a29444eb88d28cdb19b44f989f7125a279c3528a9c8cdb0b5c72e895312ce2a744b7466b873222020c9c193123919963058710891f39d404c4407880e123c24d89488c633e146f58b7a8a6b182c3e09085058e07ec29a44af8d020f0a1aad05712c2175a0afc13b0952158c2c084af06ce0a243e083550b6e057a066c0cd019e17322e1c13702b117062e1803689e743048bb80d2873b0e7401b4249930609244a1426789e63a448b8425f834a0c0412f82670b41056e0f0815a8547301415186650cd618744e7915f12f50a8e151866505490a8e33586651d2618c42e0861d0a5216e467c8a73139a20ac10f82a28ccb4184332466b981a1996332866b1ad119963368665116226cc15389a48ccb0ac43b186650cde17ec67686128cdf28941538a188ccb0ac43b188bf0bf61994309466d98ae33b44f986130ec61ff44f3466b939e46542fd82b10ec62bb430946518da23b7a326c94f185e1e242eb8099072e1eea318c5330bb917d63b788848bbb078403f45cb85a60b5c44a442f866610ba12ac5290fd501fe0ad807f03db07b46b4407f82b60184830807f05ae25fc030815b20c201fc16b8eeb04aa227c4a18e5d14ba07d44b3407f80c2280c775892d13ee26444f689f313ce01fc6758720864b3dd41a983248b3f1f1416b87ee8827082412a43b78a2e238a19dc41306750d8e129836285cb039c7f941b7830e06da153c49b05950a8e0ed8cd30c3a35640b38b1a83ef1874539415b80c207dc15382a3076e39742cf89a905621d8c30e872915920b9439c86b3051e0a5c2ee811502b6184a172c8851faa2b44566860b05c9167e1db82a71cba167c8ca861d139a172c39c86b30bb73a5c53945cb8e423aaa2cfc2a720c20a8a0adc489087a104c221834d00a6056a1dbc061054e24b435289ed132218442cf83b70e721a7c11e8cbb043e276c1108a0909ff33e42c043b78e42279a151c2a3076e2afc46b82cb09362a221dbce5d076e159435787350a7a13fc19989668acb3a5c32844ff8c621dfa1dbc9b311620ccc08c8b58854724b44f9899113da1a94199877f0e6e1bcc383807f13ee27cc4f6861d13fe0ccc4c8859f076e0e247ba89fb05463ffa153c06103ee13fc3088eb110d62714501897f03ae0a9c16e8c4c854f1f748ab80a51f760a9a27fc8fd14062bd42e582ca85cb3e145bd8bd505ca37aa0fbc1f7139a018427f81f71d4e465430e861113fe2b2451c8e9919fe457c3578b350d3a33e410f8b83012e23da0fbc1f700c241844b3891d12fe256c49b892d0666159412cc79d0f9907de83080610bea1a940fb82590c9a1d8c318853d105a1cdc39c87070d66413c24d85db0c25193650e89ed157e2a2424d8a3e8c630ccc73042598e660ac412c853c83ef22c44cb89a9132226cc08c833303ee177c60745f5940628f44e28af5147e172e24d8aae84b309644ee89e884b31c8412c45c18c2218744e78e6f166239743a0459f916e025c4f64575848e41122b2c91d12fe3884496452d8936344227fc61100c21602257c5630aca38a222cca49091e292a04ec0dd0139079e142810d129a079a202c4af08750656254819486ab103c25487488657148c2d288dd21c90c96306877d06aa20d2103c66d040e2ee2166c1fb05990926124898685f717b42e542b98c36298a0f3c347067e2a4a0cac40f1f4a158c835833f087501860f382a500c2))) (q (q (ReplayFast.packedGroup 6 0x26044c2821912e631dc4e84213842643ea124c063041a08c40068209017602fc13c905f06de41842b680f10a26054c04080c71f2605c4351883f1211031e29190b51a82151c01980c680c708c400682cf0a1e04d434082490132018c7a383dd0b861eea124c2cf001a083411881350d02143c830820904f2417c7e290fb171a0614209898a826b143c1df83dd0492018c3dd894f026a07ae2ea81ea80c743f487d82fd00c5092613c907520bd08ee6cb87dd109d08c610485828433227404b895884272e64287420d801a3bac00680b9041228044e1897d03ae02e453b8281155a2c2c83088fb15e6123429542098f2200320f8c64d0d7e175483f830a83db3f1424740b3894a02ca0dfc9f9116a263c4f589d91412281c2c9402583ae14aa006c025001a18740df41eb84ee45d433588c50f75071e4a982d713cd06fe4a582d713c50036012800d157506560f8897a804b00940ca800d0d2d065630e8024828322b44c1413792fe0b5c5014113873e45e2012c00d167600347378231037e15dc0068231037e07ac0128113015a0b3c20b860d02760bec15a905104fa1b9c09b880f0282075c4848ba115fe046414a8ca70d5e452434e8b6d043208ea0a0c00d139504de306841702760ad414482fb17761d944a284eb07460e8482687bb0f9e0bf43a580810b19044e00681eb02262a544e581d712122c5c57f89d71501044e118800d037e009416781370aee42342088121122e3bb40898fcd0cd904de0068231004a10441678414822702ec09b82ff061623146eb887d222a10e40b04025801a39bc0068f6d03d6003411881bf032a0824167813b0aee050401281131c6215140f68e2906ca1f0423e80571735044e167813b0c1a15dc0894025828204ec306857705f619c44a6852f172e1b9c012847c828315dc09d8dfd02820b0432981588283071c291826721fa2fcc0a041c78c1a04ec089c2fb0a8e0d142fa833d17ea1fd40c28e28804b17c408983652106071c7198b6f1e920ee44e58025121108262bb820d001a13b425a8a95174a0824109840b1add083600684ed096a2a545d2820d0aee084e54a84b509da2e9410482491ade0bd416090a10eaa36641108634841313b45d28213042e08246d08bfd1b1e3df488a420d8efa148c15d8027160223146c78399041a1eec6d042bb9ade084c1048da117e6363a0cac231037e0aec2bb819485770b3c0f58231001a06fc15d841f1b4a2c9c74f8ad7162e2a045d082810e45107e11881bf0aee06fc29182cf03d608c40068ba509da0aec205810d067e272c593890915022d9c0eb87848817148c7188b01004e0e9446280d1017e0b167028bca85770d040908577095e38c41b682bb02420d04257891707863acc79f8b54857715042bb87f9004e0e6446287bb16a909264d889b5115e275c4cc412d9b9a16640968bf68463003467f41bf801a06fa0f5c00d131506fe05c8eb0815b02b43414027837e2512012c1d70ead0036006857b0af21462006c027001a15f40f0400d804e07842a285411c620b3c16f8607174e07ac71982fd1c0a00340fe8e331c620c14012845083fb01440a68802804b0db41678b55157200944f341eb83c21514167830b0bde3a0c1e1869e830b420415d802100621eca037c2091595009e1678607049215f416f80b9174e2f3c013830504f209dc3cd8137029213140a6806f0d8a0b140fe81ff004202847a78be280df0b7c167879b029a13140a48607179e2e9c05c900f030a25fc03788fd163e14dc5968a270a02059c642406f8eea01bc5954185830a07fa013c02701720b3c124857d0c0e2f3c5d382df09de08c40f582fd12fe0b1c17d848102e2102c2678cd720fe1e24069440b8a4e1084340815317ea0f0c20541eb859e0c2a013c2490c0e0b3c0f58305004d07ae05c82cf049215f43038bcf174e0b7c277823106160bf43a5897f058e0bec240817103d61b1420f82c92102008409280a70ad214de47e8537140515a6435800683d70b3c30380b912fe0b1c17d84810a4e1a040a9808108420b2414481eb0817102c3ab88fc884342040c2c4210309149e167841302b2061432a8de4858f0aec0a68412804f1754013424985be181c1678ba70f5215fc16383050492151c2f685150a4e0bec84084c5029a2b642098975128625ec496898312de1bcc4a94249859e0b1c18282fd0cca0b7c2bf87a90c0e2f3c5d384890a7e120437381710ad22b641ff8329059e342c2ca842907121c14267874510c63dec0ac82bb0826247412489888ad315fc29f8ba70c0e2f3c5ae85f50d3d0b1e332857f0f522e9c30385690d8a0b1c16286a5222a4492362c5f117551a9616f857f0a7e0ca43d48607179e2e9c24482c7058a17cc89283ff1ee613d426783890b2b320c68584290e0a1d143528b45168227242ca8a7e8d4b2a6c30f80250fe625da2b4c6650afe1ea4303830b02623dcc34f85f5026a15a4162469f88a2320c0128ff11671009654d861f138229cc59881d7004919962bf8607179e2e9c08685230bde0bf45d8848105123e546008bea8beb0cf41a287c08bdf181c1858f731b9e009e8ba80271932249a29bc11915e9146605c835487171f5c1df4355965a187c59e41ed837e0d520d3c38b18f502e629b80b903da223a05cc1ed0a6e02e4506415f9a7a14f205cc15f0a6e) (ReplayFast.packedGroup 6 0x337a18fc0ef1ae603ac62a80531a6a00a43218691069a192c37e83c901aa14040c683fb0b9e0c7a1ccc59b044645642aa8cd8869b02fc1d783b31afe089618b86e3074e0d346b885870a8a08946a3402980a60dd41d783b31afe0c5c014834b087232c21bacb79069f054c658431f80a603ac62a8d3501de35cc06a834f1afe0c5c0a98cb10302189c014c31f005215146a3434f879201ac18980eb18aa0ecc0428d3501de35cc06a834f1a8e1e7c32186490da2039433d838f1af2161c67e8ec51b050d3e2a28585096245a20f1c1e31ae1040e0be8d0d02062e8a19ec56717810c7e1a682e7075e2de465842ff97822ccc1c08f211af5038633a80e11e250bf65708a67015627d217dc399077d0be6291839f082e214217ac53b05b71c1c4f042d7843e236c26042cd81be06b2163c63b0acd0b1645e811914450af64ac89eb03ae269a15dc44706ea1564370871709410ad62639102855b05fc02180f7010e01ac1eb8247016a193c331864502da026c25b83af074909ee25b84ec84e7003414c8d191a72339407386ec84cf1f344c742658c222a3c030426384fe07bc3ae8e9884af075c363424f90260e141bc8bb8849317c42f482cc838f15f40e380611575071e52889e703a615f42bb81c7049108460068210849315f455d41c7838e2ac42fb86c90912144c3e5423b93ce3a5c5284231841a2d8c1d59103074a0b7405f85230126033c5e580d10afa003464c8e05045644fc030810d216a18347bd8f9f13162e9459b4213874a034405f8212841b083405f821996c60e92106c20d0a82024c71883ab074a0344109c0cf0589084650b895105a22792106d097021a15f464f80bf1ef60cac2918061041a15dc09681cd216a0c5c89d8353042210dc53584390c1e11fc8a5898b141a2aec1098a468423327c05f8f8f06a6084420781f484234314108421385a22ada108d07b16d23692106c20d212e043464f832b01a2033c678420d9c623e4c79283a48413124c24541fd8be637b408787f683eb07d44c08951113a1b944b641f596d222f445788b511d6234447f81d706b607bc6a541f184ca157c8a241ed80d6022c1e78e7a83cb0404757841a8327104c5e8412d825a2fba0c2c46f0ed905d66f59043077505c628b855282830ed46ea82d8826f1574804413594ba42ea098c3c707621d7a07fc65d0db6114c1ea90c30f15036e4bf876f12cd031600f8b7e818720641bd883e81732e541bd8d1a81230db46d6406396d60182017d14312110036006802f00c615e42cf888e80c700340178285011a0074048802d00c615f40ef8c2f00c220dc40587e911061efc3cb87db012e08840eb8c4a80c7003405b801d1bae036a017c00d018a030c06080b7005e007405c87e50f62079416b88790c0e1e3c5d386c110ca0d3c4128dd706d2018c2bd861f10ed018e42e806281b702dc06280c30182217400e802d0f8a09ec0ef8412813f2b0c2468a8681032f641b9883e80df2f6442f8375107d01b640c80e301b5018e0378b04804b206c1bd83811b79005e1ad8912801b00347758081004a03fc030800d013e0b3c83082c10aee38c41b68d971f26064c0e382ad00c60e2458081311e2225842e1817109f20c142a2842d15962e2c5a5806d031637e400b4131a0be084a031c13105ae27dc4f68063116d04c64b7889f00c6256a07fc2cf001a020404f8577026a03fc097c50f17a6008c1a283bb03e237a207fc025001a027c04085770282071c16781350d024184342850f09be1c8407f87bb1e7e170a07fc4d5059e43f487d81ed030a2e340248413065225bc18f8966813f09cc0124081804a02e409b40639c160cb43784025801a3bac006820d0412018c167857720c2027c04081311ee61ea427c82990a26143c24484f703ea05d41608655029204341b4886d1576098c2168b5b131609ec0c480d5035e448c33c80ff0cc21ae409782db13963444012890883eb2eb48f0814d12ad05d62bb87a909ee08ec0ac84c50b8a38c41b4882117162422098c577059e188c7be816309120ca44c58cbb13963444540890903ae07d2040c20d00c615dc104809f059e003411d90610f52182c040884f1c623e4c160817102622d340fe851282630564892898b04222422040d0fb059e381c3118f950102056409882b70ffd02067bd80bf010104c687d82cf02c604c40ac40818a1e03c427b808105f2244204fc2cf001a0834031857720c2082404f8175109e3a0c1e141758a420cf41a282191bb605d210cc60b03ff2cbc8c4417582c60c1429a409f8f52148487d82fd0a26143c0f6874907360da4069817507860eec04f84c30fd505d6290860b059e0d142fa87190fd63ce40fd85c91c2a2e34098c2c71315018e0068eeb04620b3c006820d0492084c031827720c207fc46287bb041205d416086230caa1afc0988547021a0db417785d521ba20f40a2814907ce044426a8a9f11a2279452782bd154905d6118800d041a0924109806304ee41840ff88c5041205d20ffd115049e07fa0bac50f1fbe13542898489059e084c83080a50f760f741f284e304ae05d410c42578ca605347bd8fe921ba151a10cc277059e0864182826684333ea41678545203a086410888d111aa2b4c12b42679f5209dc85a813103fe0ca410c821111d6237c47f88d110ce0c7a10cc91b113a)) (q (ReplayFast.packedGroup 6 0x3f0c6bf41cb85de0c2a083cd3501da35cc0758bc11afa0f2403580c901aa02fc05e80411c3201e42a486370c8218ec36886fd020e173c2e98d851e5e171c6bc85870316473c2b78d710b3635fa083c6db0ad6111469a80ed1ae60f2403580c901aa44141fe8d7f09f204a46868087030e039400d86a11af236141cc8d708057000405f802a80fb13e4431402b88c6096c7ef40019b060004005c5011a6900066c180011afa002c62a8d350056021403583cb0192035405f818d00fa004c73d864f0dea067474083f717820ebc1d983b501de35fc6bd8d7300a6089203ec02b0796032403e8bc101de35cc1208d71020e1be437b8e790dd619140e58d7f06260ecc875824d071a114c68684b703ff05e466f41cb817a166c0a0879f1f32351a0a0c3af076a1b8c18b8d7a820f032406a83f707fa0ebc1d985cf020e35fa03ec18d0796032406a80bf033a1be439383f7075e0ecc1da8d7f1af6327c25b84dc80570f2c06480d51b0a00ac6b980ef178201f46bf83b303960fda03ecd85005635cc0778bc11a6a01ac064807d02821a240e5c19d0df105060158d731a6a06340778bc10796032406a80bf0b5a05046bd819d0df21c9c1fb84dd075e12dc64f419d81920b1a03ecbc11a6a021406480130c6e159a015c08500d6032412385d305ca34d2005c0011afa01ac6c180c901da35cc69a800b1afe022c0158d85048e174c172402b9afe0c4c69a80ed1ae603ac5e0806b1b0603242d4802b00fa35ea015c3cb008204c41d88c470df21bdc01582150dae1bac12083370e6215ba03ecd7f011634d40c680ed1ae603ac5e0806b019201f46b882410c660b942a485cf238901f602c8d3501da03ac03e8815015f2f040c981cb1a8d01f60c680d51dc5002e69a818d01da35cc03583cb0192035400586370c8218ec36d86fd0d4201f41fb80e91ae20c341d786e31b09002e69a818d01da35cc03583cb0192035400583f707fa03a41d785cf1b0a041c6b886a1015e39e403e41078dc622842ad8c8a815f34d40758bc101920276004916480fb03240768d7301d236141e580d507fa173c0758bc10e9a15248e2400b9a6a03ac5e080c901aa07fc0768d73048e09046c28d710b362e3c0768d73048235c41238d8501d601f45e040019b060f2c000800b1afe0c7404e8c5501d603b45e08d73048e090409b8d851ae21be4371863b00fb0ee41b88d7b032601f204ecd830796032404e86470c9618ec37e81371ae603bc19e409d9b0600040058d7f063a02dc04e8bc101de35cc69a8247048236146b886e30b360ebc700879f16f2351c65881070382286a04ec00b1afe02bc1e580c901aa02fc0ce86370c821c9437e83f7075e0ed4278809d1af50676064856680170f2c064800b0df21bdc31d86eb033a35cc07680ef067a31520cec245048e35e46c2819d0473032c6bd419d8ef612dc25c819d1a19002e06480d507ee0ecc1d88c551af603b46b98247001500066c183cb0002315407580ed1ae604dc5e08d35019203540ffc0650df21bd431d8013000601e209bc0c901aa0ff407485cf1b0a15748e240019b060f2c06480d5017e02140008cdf00ce065c39786570dea1cb41fb83af076a0ecc6bd8d7f09e2027625b84db088a3e42000c0011a69002e0658d84800302146c183cb019202f409b844503fe1b4400980650002002c5e080ef1ae637ac6bf83b3013a0e3c11c82350b0e351c7cc8d7083ff032406a86f507ee0ecc0fecdeb1afd04de6c1818d010a0f2c06480d503fa1cbc81586f5096e0fdc1d783b3026d07f60648817103a11ac28840c9817e03246c0838506fe0de45e08d7b1afa03bc0758315019635cc62a8d3506d236142e98505088a091c1d18d8303fa06343b681ff08e6019c66f43a3819236041c28bc101de35cc1bc8d7d06fe35ec0658d85048e0f3405f831506d2111469a850501d6315404285d301aa02ec7a18cdf00ce06243178363035a0ecc1a6ccb105ff040c6bf41fd819236041bf8d7b070a2f0402983791afa0c5407781fd061507fe1e5808501aa18bc81583af076612dc09bc4f11afd03261a680bf0192032c09b855d1af611ac23182ff06a6337c6c180ef01d635fc4048b8900ce35cc62a8d3506ea190c36880130ade09042c38f091ae103261a680d5017e36141d18d8307aa35ec79083151f2218242a484690ac21114235845f19be019c0cb83d7019235cc0768c551a6a14041b18cb1087207fa1b1c1811ec643520fec0bb017a02dc3e08300819302ec05e80b704d2032462a80590f820c0418540c99b0a174c12382691b06065c03383cd01aa02fc0428c8d06c61cac6bc85b30b0e088c6b887d50192404c0fe819287af0f3406a80ef01d635cc62a8d35048e0214734802887ab0e8c6c183cd01aa0e045e080ef01d635cc62a8d350ba60ed41ba850120710e8e1e6834d01aa2e148ae8d7b1afe0e0404583b1178203bc075814d1a6a35cc62a8cdf06ea091c03381891cd10d3606a8b331afa03bc075806b07920dcc6b98c551a6a35ec04280290c8a0c7c6c2824707410c7e0778d7300d60f2469a80eb18aa0214014864301ca35e432586fd0da21a44322805301aa0d3418f8d83074635fc1898571071e12dc2c3887f19fa13e46f043a381de35cc69a80eb18aa02140728d7901aa0e646b882410743193c0c4839b829a) (ReplayFast.packedGroup 6 0x3ac62a8001000634d40228ec70cfe1bf4002802b062a0c5c6be8d7f07661aea002cd350002000c0228505001e2f040758c5501de35cc0028c3c808b062c0c48d7903f2337a015c0eb18aa00042f585f1016e01140218d4719620414269400f80ea00ac007816080f7060408140478b3a3432007cd350056337c0c4807500ca000406a8b851afa0f240ce80ed00b235cc03d863b0d4235c40e680470116021c6bf8d0d021e003a023c00100ea34d45c28d7d033a03b46b980650056337c0c483c901aa016403d863b0d4235c400185f1008e35e400d8d8504461b344ce407b80ea000405781c3108d011e03a8d35170a35f40ce80ed1ae60f240158cdf0312019400180e50cea01f4400402b80ea019469a80030002032406a80bb03f2042c0a18d79051200ac6588163007a2e1403c8d7d0c6e0f240ce80ed001e35cc6bf808b01c900ae00080030176042c0a182890292313c8c488751f89002625b8046800b00042f585f1017a08d40044003888a000c6bd802b1782458431b86db0cba15ac6be846308ee36040028cde808f1dec6bf402b800635ec22280c901aa03ac0158c551a6a35f423184771b02337c282818906c632c402780470c8e198438a83e3093e34342118c72808f2f940be87ad1a1900ae0018d7b01d6315402383b5088a15ac36e86eb0c8a06da001c003079a0f246c280cb1af9002689f8d70800711140018d8108c6119c66f8009178200ac69a40099afa032406a80ef1ae634d40c48011048e0c7a001c0030012122400085eb0be202dc029807b09060c543e08e3880f701ec0004009800600045e0800919be01ee15b8e38801334d428280d503123a94002cd350312111406480d50e9e001400440039a6a35e40018bc101de0c2a001c18b0006315406480d5007600ac0048d808007032406a80eb01da2f046b98d35031600ac6c0800900060382015c463048235f2004c5050a19000606480d5000200ac6c080b51782061462a8d350a0a02c46bd807b01e6002407491651af218f40c5884481e70f341e483c71b0a35f46bf846f08ea0ee461140e980f6061462a80b11af601640158d81016a2f0469a850501da35cc00080c901aa00248b291870c82173c2e986fd1b0a0fdc79783af20361552004c07b088a02c46bd8d35016a2f0400080b7007a00fc6588d47001236140748d7d053a337c23c847103c903a6058823880130014004800300f611140158d81030a315469a850501da35cc00080c9048e03a45c886f919be39e423b835f1af901ee09b8d7d0792061462a802b1b0202d45e08d3501da35cc00080c901e6459400180e100f635e2070c0650316039407040f38056360469a85050002035431e867b00f603cc6bc407b817e144c03d4137816235ec05f8f90816300ac6c080b51782061462a8d350a0a03b46b98001020e458431e86410cf61bf409b80b11001072e1e38d7e830b34d405a8bc1007600ac6c08001019214148b286390c7a1904322867b0dfa0fb468681851af6072c1d783b304b5072e06480d501762de404d83f719620f1c17f4185816a2f040158d81007603248b286410dfa18e43228505000202ec1da8be502622de41a64103820632c205ac02b1b02000406480d5017603ac62a8d350a0a02d46bd83b5030a06040be8cb11a1a040c1198d7f096e0f1c328877a830b03ac62a80b51af60ed40158d811a6a141406480d517ca1924325867b0dfa0fdc0588ec6816b02d46be8001017e0c540c28368816b03ac62a8d350056360400080d5016a35ec15683af076635fc18b913b056a12dc686817d030e0b24117816d196203f40e542c98a0a19a472b42ad879234d40758c550056360400080c90d761be437b8e790dd619145bc8cb1036e00241af824d8896072e0a28cde836f03ac62a8d3516f232c406a80bb013609340be84b7028308cc68640b59a6a03ac62a83b50d761be473c86d721de38f466f8145196100ae000802b1afa072c62a82e5016a35ec1da8d3501de35cc06481411b0a0b9c2b9414180d60f241da81b71af2032406a814110fe3f1427c844507ee374c2b541b79a6a03bc6b9808501ca190c1ba4141876a032425b81411a1a131c6bf8699088a0bba0a0c3b51a6a06dc07b834e816b0b9469a80ef1ae6072c62a8085005635f41e4806b0002035405f805305920ebc1d98d7f062e44ec15a834b096e343421c8187196208bc15686631b0a02d40a0880685930b940778d73039631540158d7d01920b246a3879f0c961bf42b9831f863e3612164c2e5039631540158d7d0002032416482ef9a6a0f2406480d510c613e41fb82e78dee19141ba42c980a61194233845d1d5e0b242f985431e9e0b9c811882e85cb00040158d7d039634d40cecc5517820f2406480d5033a19e437c82151af614241fb83ed075e0ecc163cd0d04b744f46bf424d81aa02ec5bc809b0ae20d3210ac3c9076a1fc20e5c02b1afa000406480d501d603b45e081071af601640e580af00f200f4658843915a9072e000802b1afa041c6bd83c90192035431b86410dfa072c1fc83fd075e0852120c44508ce089614e8cde842b13e436d869100b203b46b980c9017e02ec05b8ab90fb2032405f82251afe218c22290ea83971b6c000802b01d6041c6bd80ed1ae62f046be85cf0ba636140e58d791e5e15242aa8ed90866)))) (q (q (q (ReplayFast.packedGroup 6 0xfa064c0c91afa111406b8cdf08ce360c69a800f19620604280803a81af0a7469a403f9f86315406483171afa0f24222800f1962014c1a583af007e360469a8b791d461aea01fc00f1962053469a8cdf16f2062401f864281930c5c2228d7d001e32c41bc8b331b02014c1f484a90696315469a814d075e2de466f86470cc24352058c0010162032403d40b19b060c5c6f580b109e212dc222800f19620f2c06b8cdf00160fd206bc00f08d6013c7d78053069502c66f5844500020ebc1dc8c550162337c7bd804e8163003c6588197211e197c32280b0819345741c28d80816f11dc6f540b5888e114c1cd8d8081632de469a409d813a0c541b483e10a1d02be0078cb10346067c66f8d351a1a05ec14d409d8a2635ec27c8d35013a2f0401581fc813b37ac1cd8d7b1afe0ec427c800f19620624154807d8d023152015d1611d9604c2007c02b0a26003a03dcf7b178100ae03d807d005635ec02e8439062a462476490c7020a11348be852119b900ae03d8153178200ac1e583c71b0645746bf407d80023d1a03dc001001e054c5e084f91afa2ccc1e480e3005635ec21c807b075e0fdc37c863b0ace3d1c62a407b805635ec071800f09f200047c790c718aa0c5c2b38d7f0c820ecc542402b801e13e401591611d961d7a03ac3af0772072c1fb403b81ae159c01d863d1b0619ec3bc404f97820e14599846b1b0101062b380d71d5900fe36d865d06be0054095403b81ce00ec2b386390c7a191433d809b1ffa0fb41d782c68053063401486fa8037000400d82451b0a1ef46bc402b80020ebc1da822718a9003e69a802b007e12b400081531782003c6bd80751e8e35ec8b086410dfa037c62a83b5042a35f46f583bd151100fe3e5802b001e01d46bd402b801e35ec6c0807b17820e0c3e5800f1af600040158c8f1ec213b425b8bc122c218dc368877b1afe0f7482d84f48057360c64786111b0234d40078d7b09fa0aec6be8deb1afe00ac5e083830d9612dc1ed402b801e35ec0a28cdf08920dfc550400f800201740278d7d001e00fc6c080411b06111c0154041807e01040078d81152a013c6be8379154209346aa88b2807f00fc1d78041001e34d40a48cdf0312054c5e080df096a013c6be8b3307920a742298d8300fa201418c831b062e403c6bf84b709a200642b8819f0da213d437a83e507f2361468b884c80fb35f41e480df096a15f455c85450af2351c8a386370c7218ec36d86d10c8a01f46bf8fc30252315406c8d0c80fb0c4c0f69129071e16b42c3807c807f054c5e08041001e34d406f814919be12d4244804f1afa01ac02e8329022a431c1a4830d062e35fc04583cf16660a742298455089e15f43d284310dfe1c6c71786151a8e3dbc01f914704fa18dc31c85e50db61b440dc874d0c4a146c07e84bd0725003e0278d7d088a003c0a98bc10292089469a400f888a013c6be8d81015e2f0400783af1a6a0f241be86bb0df239e431d809d06bd003e0278d7d0082000486383171afe003c7c78c54815f01740008dd680fb0fcc6c2402b95420df4015404f80ba0104764831506960ebc0278d0d231200c4082810119be01f42908cdd165e180c54a89ee80fb0c541a9836d06d641ac7918b971afe111406883c51b060f8c25c865f0dd60e4411687d4809f010402e8c7280830104027816100f700047b0404f808236040278385028a2f02027c0411b02013c6be80af1b0613ec0a2807d178201ec6f540af9e863f2c6fd407d9afe360c7d08aa302f243da03dc0411b020e140278d7d0846111423b8d8309f6127c38a8d350cf20634400404f808236041bc8d350a0a2aaa020c041075e12a40274041887235ec03a84230952054c5e0804122c218e436a81b1066a35f418881fc80eb0e040a98bc0809f10e46bd842300ea35f40a98deb178235fc1c0804122c20ec4188804e80eb10e46bd842300020dcc1878153044e2f0462a804122c20ed4027cd570c7100ae6eb8bc0801f0df48b18566801303748c2809a80070ed41594001801231540758bc101da35cc0018d831a6a035400780011ae1003e0c68501079621142c54001800202f40e6822a8013000c6c18d35031a14041e580c901aa00ac1fb86fb0cf606a40078cb11a6a002405d817d028100ae1da802b1af5003e0018d831a6a14041e580c901aa010c0c0800f1af600ac818809a8057002405f83af0766327c6bf4009800600042f884b700121332014c67b1001002600086cd1af2000c6c1819901aa34d42808009035d003e1da903117c900260018d83031a14041e58675000b1c9426e4003800203240018d35008a00146bd800f1782010477280031f8a00a462a8d35001234340bd8cb1000204140028d7b001e041c5e091610c6e1b4425b877b1afe0c748c680731f9500260028d7b001e2f048b086370da2000405d810f1c5a2f5c0044029800a35ec0078bc122c218dc3688d35000202ec0be807b1a1a35fc0878e2d096e1dea007c0051a6a000405d80eb18aa003c0be81811a1a32c40878e2d009e04940a98fca801f00146bd8001000634d402280d501d631543138be4800b34d40078bc100a603ac62a80051b0200ac0778d730002035418586cd1a1a3b6c014402b82fa06046868cb1087231ca002c00f178203ac62a80011a6a02ec002817d215e3432002c00f1782) (ReplayFast.packedGroup 6 0x3c658804b0712458470c86370db619a42b585fd00be13e40948d0d010e03dc0c3817b0cb205b40b586211b8a1024140851d0eb1017e00a8d7b22c218f433d83c900d6013c69a80e70126003c6588001015e034c11f805f03d2343202fc087030e05ec166404f9a6a039c6c1818d0a0206bc026c6750076010400a8d7b0cf218ec8b08bc11cf2360c023c0b50ad5010e00a8d7b06e601066f58d7c807f0ebc7ec403b888a00546bd80090db619742b58d7d08c6035c6c14015801e32c401d801518a900ee02c80010772028a004c04700763154004804d0082360c01f8d0d1b02003c658800101460ee42218d7b06fe13ec213804f093e128c2228611013a010c104404f801e32c407b87131c8e010c798404780763154004804d0082360c6c0800f196200046be844701460ebc1dc8d7b0ad61b4c71e40098082360c1c48008808705ec69a4041801e32c401d8c5500820ee46bd8443075e00fc68680f7000202840078cb11b02109c025837f009a015c5e08d4722c218e436a8e470672047c0ee903a8083003c65880411af60f7401f8d0d007631546c08043004601341d28bc1096e0e0c2ce8d34808700ec62a80010145010601d8c5500023e3a01fc03f1b06131c343403f807631541c480091b0213ec1e5800f1962208c1d783b91af60dfc01f83f70df2198487884c519bd00fe0738d3480132f0407180088077003c6588015800634d2005c00f1962000e0c08002801336046bf8093001e32c45e0803d00020e1427d83cb00f2461c31b863d0c821b6c32e86e90e2e1bf487883f719be0ebc00a800b1af6109c2ac849f1afa111469084f12232161c25b85490aba00246c280d3047e443a00acd7f07be17446c2400b9b0213ec5e083850796003c658803d00f2190437e83f7075e18dc32e90f119be18f438b91870b9e024c0328001193e12dc7df800901a608fc3678d0d02120d247ca80670fee35f40308447094100260078cb10336011c69a4003801235cc0398bc1000600fc02f800f1962002c07b8d0d01ea337c2a280150ea208d40f140159782017c0478b33070a013c18a862d1b020db47f184330b690026039800f1962002c07a8cdf0006002401d8073002a2f0201fc0730012032403d8bc1001e32c400580f519be000c004875100772ccc02783151ee60da2005c0030012003c65880430016360401d803f00e62f0402085670ea20ebc31c8e47023a108c717807b812a000406489ab046d019e1d78ab900ce0d246f583ef00be111403084a080e703640014067862e1ddc278403f86f202c46be403b8016000c0078cb1008636046bf83b3007603645e0403b870a0102005c003001203740078cb10086002c5e0803b1afe0ecc7fe80410c8e2ccc32d8661062a2e1408e8d830846035c31683691ee6032201dc00b1782000c01f8deb1666005669a80030a1200ea005c48900060ca406e800f1962014c69a814d19be002c6be83c9002a35fc18b8073007e019a039c18900860aa472483af0f0d019e049800901ba13e42808d8307ba04a4686806707d60fbc55c406780ce003c65880430002026c4218351047e20ec6bc40158792019c06e8043010a0ecc189809b0f72191c321865b0cc218a4368811b21aa0a0c1c7844f08aa147c2f2400b800634d40a68cdf0312003c6588b8501c2360c6f585011afe0ecc154400381ba35ec5ef8be51782192433d800306fe36040a68d3519be142414d40039af62f94323865b17be2f041da800f1962010c04a800b1b02000c2128015023601cc6be80e11bd60ef4465407397ca191c36b8e790c860ed4042806b061e15ac16c83370c4217f40ea82831d0900560078cb101ea0e6a001cbe50c8e196c06e80430006005408e400b97ca191c32d80dd084e3cc400a8002801303740078cb10086002c6c080091af60dfc2138be50006191c00a80828013002c6c085cf001e32c4021800100e635fc1d983c700120e1403d407380e60c540058d810b9e003c6588043016202dc6c184fb079600248c383af178213c40298776816f01cc005800f016e0572039c00b1b02173c0078cb1008635f41bc83c900120ecc6bf83171a6a0f240078cb100860de400483b31afe0ebc06e85050b2e1bec33d81a907da063468682b51b05002e2e780dd001e32c40218073001611140708d7d01ca35ec01f8d35029a35fc66f83b321aa3e1c04d40e587920392070c0dd001e32c4021846308d6360c66f80d701ea197c3228e4717ca026c08e8d7b075e108c0298f368017173c06e800f1962010c0708d7d1bd635fc1d983c70136190c32586d10dfa0fec0748b85001503a627c8deb1afe35ec3bd84b709da002e0058d8281c3173c0078cb100860f240708d7b01cb0ed41b9800881c301cc06cc0011ef501ce2e780dd001e32c40218bc117be35ec0398567008218dc32083af076619a437e8d7f007e37ac6be83c907fa13e406c8d83025244ec68684b7045e34d206cc6891a6901ce5e08bdf1af6173c06e8b3301620c545c28d7f08c2360c7fe83b30c8e192c33086fd07f613e406b90430ac2155c2bd8315096a10cc03985f281af003c658844508d645ac66f40c99782351c6b981930e1d00fe18b8445001e32c401f80b122ba11ac6c18cdf032e423c32f8df30c8a18f42b38bc100a634d4254879516f100fe0648bc10952)) (q (ReplayFast.packedGroup 6 0x42c400b80d30346069427483c3068200547be857d058615dc3078159165e1b9a00bc279002b144c25580030bae005400b83bf073e148c2a3857d0a1e144c2bb8fe1220213541428fc509ee3dec3de819f0086254c18584ef02aa09bc5b488d2808716a4244830b09de0b3c0aa826f018600ca00bc0030a4600547d6857d0a8e0ee404c850f2162144c2d280171f8a175c1308031022617a41ff9127039a03542bb90270d020ca42d48fe10b9e13e4373804315420114167814f0606063c4a98207037606bc33f86fd008e0104467404786ba0ff2022c19312a5010e7f084d50912010c12f8303001a121c05c885702f600ca021c489210a0c2c16780330082010c17e891906b6364410389648087137c30987630ec21aac3858e2514d227dc8658ae280832d0c53d8a0516221edc57b40339202004c26f861311da09743b040178266119489f40158006143c28985451c1a0f0c02b80a11f8a41a40ef4003802a000c019805100ae0a1402280f1036a253c0234003808600cc2bb852322020dbc00a857d00c200844a28b430a8e014c009805900ba008c14280f1002e000c287401796d2010441f4015809600cc8308523104615dc021910106de071c02680610a8a137c0308eb90582144c7a4850f0912005426a808111da240446b801711c101360e3804b0066375c830857d0176148c85888230aee010c880836f09f2007c373850f0a26055c0a69127018e151418580810602237c46a832d04e5011e2919101008d012e287804b006615dc29180270bae0a142b680f10f7a06d427282311601012e83080c6802722740098206808b175c019c033050a15dc2ea9175060a143c11883dd09ca1eea019c5d51f51007e00f80331f263502021c5230086151c0228b4f21c9011602185bb0aee011419282190a462c042a3404588ae0112023cb011c620e92022c5230086151c2bb8027041a2c02021cb9f0a8a115c19590b5025901065a1896d06b6254201fc5450aee0f0c02b8bd2807b263448f890b03ba24ca01dc6a712fe00ae4e281d7140500a61df908b0131006e006861f148900563a382b4802723ac1ad88d0802332bc65a820b16f9003e08c88f0801715ec6854009935a342c69d800912be27c40058a1f001a15ec52d8aeb20e21e7475a400b80122ba44af89f103b23a6435787350af63f5457540098afa34ea002c9fd12f20b4451b4003833e0ad40da8fa8800334d4000800b18aa006c6bd8003075e3e3a001c00b18aa000c03280088007001428080e7000635fc0c6808b001e004c768400f803635ec0148cdf0056003c0658d85048e00ec6b9400f9afa003c59983790021003e0018d7f062618ec73c80e7001e32c43d0801520ee2f02015c0050a02039c0c6813c8053001428080e7031a00a46b9803b1b0a3a940078cb101ea006c6bd802b000900ee12983051af100a6002850101ce000c6bf83d1031a022c2ba80291b0900ae86a878b088a214c6be4029801e32c407a801b1af6001428080e7031a06bc06586791afa19843c5401b801631540028501000635fc0158008802b02d40024011829a3602002c0051b02000c6bf800f1962000400580e70a0a31540088bc1007a00ac1c291651af6190402c86fd00ea028a008c00b00f900166c180050022002c03e8b328023003c6588d8300522f0401e80df00f2190437e86370cd2197431d8011000635fc0028d7d079e01ac045800b18aa016400a8cdf01ea0624738872f0036067c0d28d0d1af20bc40b540159b0600440058c5500b2023400a8aa1000a35f40018d7f079e0c4c0078cb100522f0401e80df00f218dc36d83610bfa190437e863b00d6122404580010346006c0c38045031634346bc81091fc61ef415f8d851d5e152c01b81b30c4203e407d8ef50819006e04680031afe0f3c18986db06c201ac04580010e5e08fc00d80d31ae60f946c285ad007e0fe2014c0d90023000c6bf80051afa0f3c18980151af600ec00886f70c7200a41b0806b01164584073910517820e842e78549047e16b47e38d84807735ec0018d7f000a35f41e7800f196213e407383b100560fdc5e086f70c8a2de403e4029802a000c6bf80051afa0f3c36e8e790df2004427c80e707620fda008c0031afe1bac0084015800a35f40018d7f001e32c4222846721d6012c66f401184f61dea002c463013a118c1f083690046003c0008dd7055e0562001c00f196234d4002800318a9001600a8d7b000a00ec31b916100131a045e04005808234d400283af001e32c400a8d7b00223434043818702f6010c01480090126000411f80d3034a35e4129824b1b0a166c5f3822c80870dcc1e4806b01ce3b5c30f81ac8023002400080930052067c069823f098e00546bd8373079234d407390e919be062477c80108053001400a8d7b06e60f2469a80e7075e360c28083f70df200a473c80471781002600280151af60dcc1e48d3501ce0ebc0078cb107ba0e5c6c1804d031a14040d483f702f61bd468680ff03fd001669a80151af6003c658800101ce002406783c507ba360c026818d0a0206a40bd8823014634345e0801f22c238b431b84b70009002669a80151af600240078cb1009e010c222846308ce35f466f83c906e63d6c025cdf521a9010e020804310462f02021c3c9002a35ec187806b0086013c26a8d3501ce) (ReplayFast.packedGroup 6 0x21ba057c2a310f5028e0e690a2813f349c687854d1a49027662e8c810a9a31e2042c88d101a006404380850fda1e645c986c30ce612c47ce884a8137356430e897b0546026c59a8bb50e721acc00689ff20e229ca04dc61d12f60764151800d14e6026c59886b70e721acc74b89fe813718743088a7312f6076467f82a3001a14cc67c821f13fe07841388cd300fe0ca40b38e0d1635024e0068613150617643d1408b85463a9a032c06513fd01f6049839c80f7168433385a480e731745b0820f18cd00b601688f680db07bc6c6406984b2388200cc2e3003100fe034912a807b17fc131403583b60ccc14986af0d621cd417a40198032323c4fb8019125a00d42be801900da0b7c4f389d514060d6c1db8990806b006401a861f1c3a27fa01ccfd315f900d6505801980da377416f807d003200fc03e801905be291200cc57d003225fc2be801900da0b7c03d8a3c803318642f4803d1c3a01b401c85e71bba323c16f80730032076c01a86b70e6e1ce438386b3011628645168cc9013500d64cb80351349006649b827f12a6145c4b7897b07d61a344ad801912e901ce30c85e9007a15f401c8c8f05be0274039843b01b501ce16f8ddd0c3200e403685e9007a02746478035148628b435a809a806b076c13f81ef05a201cc0008873006a09d204ec953156a076c44287390d66022c50c403d9bba323c16f803d013e15f404e9043155e078401d824e813f00f403e82df013e28ec2a28ab9013a262470e8c8f1bba410c03682df14520d6c51a8491049e2adc10b8bf8813f01f40368ddd05be00fe01f8988807b0b7c647809f013a3774821853303c200f41278a18813f01b428b8329007209fc72e8d3f0a7102767be808d1ef501f670e807d0b9e01b403d845080fb01f46ee8c8f05be28b404e85451432410c04f80a3091a418451240a380da323c16f8a2d14320d6c49b8d6d03ae265a04fc2df155102762e78dde813710ec512407d80fa0b7c70e8aa880fb187c03e4095891a361a03ec2df1bba18642f3806d0b9e01f4047ce1d12f500d61b6836f006a0812046ce39061501f60f782d10afe00045ab854680db377470e807d0afa01b203ece1d00fa377464782df03c22c445208b31130600ec1688d6309222ac2045c2d10355020e5888a4115ee2ac44c18401091a0b446e54081874e45e203ecddd140900e601c8ddd140a01f401c8ddd00f3240408c8af680db2cc430f8b40807301e4036803900fa259c16889f280fb18642f48115087900e630c81150bd210f403c806d1bba0b7c4b381ef007101e603c811900da227c03dcddd05be00fa03cc06d191e27dc70e89ff125a01d403bc4010afa279c50183210e7639fa03ace1d190500fe0f7803e80e707bc16881db00022d5c6b1407186620e1a036c619022a17a416f89d5087a289408c88be80d713fc2c2406794ba418417440659d3a29ca016c4d711dd0076016801d03bd017e08c805d83b60a5c0d082db0d6101663498060809f40140018eaa809b2b7451b404b854e0022023c52316022d8c109404583b61c42021c2d103de000201fc2d1007300045bb83430615008e48a88ea802f3eb403040038046115c830857d000600e400b8909007e2af44f5809f057a2b0c4eb8a54807f00cc57f8a0d15020cb485d80aa807315f455d80038aee00e400b806103a618440118f931c62000c7ba917907fe137c09a80290c261d8c38086ab209e08ec214842b065a18d436489ec8007005c0018fc90a1d00e60118411080a005c2a280608053003460240238a1e011401183050bad008e2be803f0aee2d0c0118003002e3bac3da804500860b3c26a8687037e00e428d802914ce29b46438a54808715f401f857716863bac02280230006005c4c587b50752135418582770a261a1c0e781bf091200e428d90610b1e010c006821105a228ac8438a10808736cc0218d94808b3bac001870d0aee033201fc5771dd6000c01f85d7019a1c32021c90f0442269c45789bb02ce12fa01ccacf164629f448189c7012e059c61b4023804615f400e802d002e223c0ef8060804715f401c84e7000600e40218a0d002e008c54040438aee00fe00b80611c6241ac00183a9002e01842a28f931e2229641848043001a41841608826807316a42eb4033941a003481a402993162c9c48489cb1742059c839402385022b5c5a38b17164e242440889ca802f15f4001850f007e15dc0149159008a422c1ee80a100460eb44a784f3047e3d1c5b5851308ae0d142a3851507a60e2401c86811fc2122426a85cf025e09dc32682dd059e0c0c0a781f10b52063c0198b43002e2b1c5a58acb16b601dc15087fb00830b144e9403389be184c3b187670d561c043a1873f214e00cc02081170a9e15440de8047154228bc54b4047a2a60d6c5ad835710b218aa022c03f07860d04289850f00060e5422b8577077e0f7429f8bf5129e0ca418b83d322b20e247f0848909aa30bc3dd85d720be16a403887bd061643ec167815503ea3e0c30786130be61d8c13e86ab0e86429c1488635008a00ce01988d2808b01b405589a0807f000c01f404390121e9c5444017949e2acc4d189e512a2146c61040158a4a151a001c0150a46000c00b8e8301da151c1a280a0802f0054001852321620a141848577002e07ac10140178006143c17d82850a46))) (q (q (ReplayFast.packedGroup 6 0x383c6f580d480df00b460540598116018401680290c2201bc02c8b6b060e122408a8f830c261d8c355861b19761e4c522406f805a012e014804f008f18442968190805b00a4045804f000600b4012c6110c3a39bc0258d58803f022c2bb801f021a00b40e9804f0006024c01480e90c261d8c355861d13fe362c02588b8803f013c0458003005a024c01485770c2203a430987630e020ca4012808b003e00b4001804f01260be40704025808a0d6469d401f811600b40308e2f011601841428047003e18440458577005a183c00184b500c238c45cb8d970582074c027811100a2375c8a48eb901763d24264806f01bd007e04580610a4600b400f8417004a37b414685f2804b022c03080250a4642c4702408d8222013a012c08b1e92013c001802d012600a42bb80e90c261d8c35580610a4638c45cb8d97003e0b040e98025022202340a5848517ae01bc2b288b6811b022c03085771c622e5c0278025011a0442012c08b21ca1754222857700c200b47188b971b2e0b04137804f08da11940128157011b014404590e50baa019e0468dd6804b2b2c563876b16b600945e1824301ea0f2c066402d811618442bb80670a46005c7188545005a026461590ad1d72070c03d88551f9612a430740998a8a0a147dd8046805b022c03385770a46005c7188b970a8a074c7c18611000600a40278049095e1a2c30780990886110424483ff0c261d8c355871d005a3aec1e08389019218744ff8d8b1171032602284c102ca2e2a016c00309da01147a48389004a1dac216802d02f6130204ccf931c620a1420d84350221019e045809900ce245c7a3909a80cf022c03085450192122430b80668193022c001806103a615dc7c1802901a50266045857704f2417a045c10301160a8c02780990126115c4244099854603fc06485fb05a621841698537141d022e0458eeb0bba0a8c08188490a6e0114151850f09aa3f1404c83890e062bd2081d061011503fe1518a0281fb0cbc02740fb850a2534291840f0c0a14c207cc4ef0a460b7405790b10e9503de1c0804e81e70e1402740f186f6013a077c01b0306086a076c331009f013c70e804f01da15ec57240ed9562013c077857d01da2ae2077c9e712a62abc0ed8aaf12a6006c69887390d6608ea076c04f0032187c2598aaa81d7026c065404f809e2abc55d82a3009e2aec4d280850ec6003455782b113cd013e0278aba8127126c04940e98bf617dc51083d911760a9c50a40e58c3a1d8c4ff82f314e5038e2ed89fe81bb045406e40e18c3a35a4004819514e60a1c16588ab119a2394713889881bf224c6b481f701be1b242fc861d11c9037e00685ca810310447188f93010209b454540dd8c3a0192016c02d11d903360cb80cc81b7274c0f7892a81b3048425a4083939e291a03cc0790105035e3298f7b0a8d005619f801481ab04440aa87a681a735a436481f6819f2fa4030409b819e026c04287630e021aac00680d300c2074c74b845901aa0a3c14b85e301ae186c2d580031425035e1658429065a230206aca530596230a069c0cf0136034c06a840703ae267a06ac09b019e034c2bb80d50c36258c0eb89ae81ab148406981d30a8e0d14194857704ca026c04287630e0200341658521085238241ff878d0fd5034e067809b001a02143b186ab1d2e15dc14b861b0b55033e04d85770a42005c00680850ec61aac0e98e9717e1026e6b48003197d024e24e8008810b18440428cff010a186c00690611dd6411c15c8612810b024c04284ab0a26024e042861d0c2221c44e0809b1d62024c244904905ba05bc02c40938c22187400689c101363ac430985f71f79021630e800d010a2c1c2fc82e90c250216006808500ce184c2fc89b713ee0774049408580062c342fc8613092a2aba01fc085007d033604286de819716040018582806b0ccc0ed801b006a17842f1853b19d610ba048c6bd0e36059c16b8f9a80ef075c84e4071946e28ac2488a16803701dc00d80711c3a32ea03bc01b190601c6038801b019602442c08019174e02e425989ff140a27dc03b89f2812315ec04840cb8afa0246048807081930a8c51e40c7800635a2038c00d13aa006e014807105a2003400d8ba7017215f451e8a25143219bc516401b818e0b4400d40c780320b4400684b3147102e6258801881230b541688a0c80e300341688a46808b2a9c05c8975008a2c9c03881690ec61aac0638b1f13f6076c04840c780e2011459380b913f6031c03088ef0596048457340c793f6011459380b900e205a43b186ab03a6024674b8a6e80e301145938975001a0b545184045808a15ec0638b24808b02e459080c9163e0114518800d0f220b8458d902916060fac1ad8ac500e212c419d809080e30d6c2fe8975017201c4573404592ea032458f8b2113f6011439e8321174e2c0a064c0c70afa2c92063c61f1c3a2c6a05cc0c7164e126c24e849515ce2c6c5818783106227ec0148115065202e45b289bc818f122400c40c38b360ef205ccb1f00063c1205bc7ab00c902d63e8892a810338c47c980808163438414b40af84f20c2a044c6b7168633e42dc821f2066175a043c9eb116a025c4c74085816a02140438089015e00343f687c30c3a21bc001887b03b6334c40640af815e000c0588084815f02bc04240b5810a186c44440b18c3a) (ReplayFast.packedGroup 6 0x5c0568077059e019c035804a80ef12a403b807d1ac604bc3458d611efa2e0203ed06100f901de83084a900ee01f600d80c1173901de03b8d6280d3040c0348a3880d70304000858100d62e1c2dc80a30bad01a607e810313fe01a44e040679cde02043e940639cde07748cb405980fa0162000c0c1000204dc05680010f0615dc37784a90182018c2a2919701062e7407a81ef1cde075c74c86af0d1e041c0798d4c80c72294000c0010a8a1a2a000c037000212a420780150aee42fc2f5868b015a0bac2db80631bee3c8c1a980d10dde073c7bf4063818200dc00084a900061a2c5ce8577024602b4031815106121bbc3b8812f040d018e0b08f7d00cd00060908123000215dc01bc0c10515000606080f5015a051400a812702021f9c01b85470872032c03181c9028e2e7400d80db000201de0798bb280c70304056812702021f9c2c184c50a8e29ac23c80d308f6032c00a803701ea051c09c806304de07441148301015e0c2c7878b9d003604c2031c02d0096031c023806301aa059c03b4061852e0a5400d827f00c104de3c18cfe8183129c00c40ad8d1612a409b8eeb1f4a158c1f0817311160d1c19f813f1f9202b40608f14827f04dc306840f1ea2079a09ec103138104de360868b09520ca42898e6f232e005c00681dd04e2031a03fc2ed009501ee03d811900fd04b61ef878080fb01f404b8a1c81f7020414840ef81da057a073cb71025a330a05ac02d0232018a01fd0611c3a02d40738119007e3442073ce1d007e32ea05ace1d005e00fe8308e1d008200fc2894041816a037201fc01b1c3a000c00b81e10076173c27c80411a5e04dc0658269060a17542a48d5d1ace039c0c583cd04a606bc33e86750e5600fc07785b2808312ac2448e1d20c203ec001801705ba010409e80ed011504f6034853d13e60c8c4fb4137803604541858d2f026e1a0462681810cee01ec45b80fd04e104de0ac8bc9032504d6014843c8267026c26b80b281bf000c5ce4045822e2f1402280df0062449a098c0010ee5013e1b9804e825f0de4027412d86ee013a095c383009d04a61f8804e824b0d6c027411f892e013a08ec4b70755046e25b8176808b13440224117873e0112089c4e10089044620b804481c70034071410f803604fa03bc01b00ed00160068004807b006c01e410b8036095a084c01b0d29041e00d821c820b006c7b340db80364152040c28104fe0202000c01b020a036c000410583ae010c03e410387d6013a00bc017167d036e00b80da81ff005c83e4087802e021a019c0170065022600b80888083005c02040b5802e02d2038c01700e1013600b804c8047005c0114005802e001207dc01704cd004e00b801281eb005c5a140eb802e0af2072c0170d45038600b8ba081bb005c44e40d5802e262a067c0171361033600b8b48818f005c54040b3802e2c5a04dc0171675022e00b8afe810b005c4cc4081802e284203fc01714bd01f600b899480f7005c463406f802e2502031c0171211018600b893480b3005c45e4051802e2592025c017168d012600b8a46808f005c4e5402d802e2832014c4110089005e06a81030c36005c0638a0a803f000c7374017803e005c0f080590ec61aac028402591ce046456d401f81fe005e02385bf000603d400b81d7009600a4012801e802f2c7400b807f03a601240168029010a1d8c35585648093000c00b807f03a600a4037802581ca021200bc04b0a4600a458e8003005a02143b1852f0d561c740128017068203ec580804919de414c1c484bb0089009658e804f000600a4012405180520354501853700760a5a023c0470116011c04287630d5600a406a803b14063a5c53c4047809614a4031809b083a01f4030804719e63f744208f5500f62ffc75c80510165011e031809b0096107414285770be2011c3e0836709564532023c04f00521364023407d809614a403e8345019e015c1e1407d8096018c04d841d050a25342bb808100fa099412a803709560334238850a819b0d94181824880fb253414285290a8a033414487c100fa0c9a066c2850a8a12bc20c81c121ca1574059c4ab011902062af81fb0b81018e027806f0aee00a4023404b819a02cc07580850ec61aac02581050052020406e8062810303340828107010102ce02580eb010a1d8c35581050052038403081d301650386025804501d602143b1871d0d5603340828029122e0484445811503a6019414b80e081d7012c01682a4819b012c01480cc81671874071404b82120414308804b016603ac037404b820a000c0254109820a01840e980030c22042404287630c361ca458e8cc70d36241c04b823d044229fa084c105000600a4027806f008d041e2088fb9068200a42578092820b0354081c8fd01fe2bd406a804f0206280a07fd06101fd040e01482a681ff184406a8eb081eb187406a897b12fe000c4aa40e99f760112070c8b713b63aa44fb40d5854602143b186ab001a14cc06a899b00763a5c4c840d58546038400680850ec60ac406a869b0e6614cc01d815b14123f5429e8a0506520f0c6318cf881c30a8c04287630e6614cc01d888481ab035458e40df8996011206ac2a3001a02143b182b1197d034e3e48044819b009402740c9865a013a04ac6b10e0e02540274059810a016204cc1dd052d024e1a0868b009e)) (q (ReplayFast.packedGroup 6 0x357c8218349018a3c646b080f11766014c340838a8017000400c80fd01da078400581530d0205346978ca9189a169c66d400b81ee2eca001c0010026001c2bd8579002a262400d80031c3a00244798b2901da017a001c001174e000400a80270af215ec00589890036004c0018b0901da0172001c9890036004c87180030161002e000800709f2002a00ac001002a15ec70e8450802b00042bc8007002a005c29b400f807e004c003800f0011005e0038015007e004c31a80171a010056000802d003615e40038129002a00c45b9916910d233040768028806300042bc8007003232a432a8153100a00be5d980f71abd005600085790af600541aa402d800215e42bd801303b638741aa40299c3a0022012c0010026001c5d38024804f00042bd80238026001c57e8119120d008601f8013000e439c004401f9c12332c076889a803b187c474401781da042200ace1d0001004e00080131cce0052009c017000203b40098019091227dc70487050e6a2644076877f1259005e00389f2802b01d40004013974e0002008c57d08a1001e05c8000800b0db403b40039312076c53a4001800a418467f8003000a00042bb80070c1618c40258017173a39bc08780c6800f465c00180110026012c7c28389022e001c20480331cdd004e00185770076005c5ce801b00cd00460f98011002e00ec00980fd0a7a1ce4359810301c5004e0088017173a006c03481f2802315dc0014007800a000405940038b0200140008007000600440098e3106da2e7400d8015087205540a98076802b16040038003000a004c00e8011002a42b40e0805b1f261f9c0008e3106da007c06b8f11017a02ec05f88630bae3f342e680d3005e071200fc545011900560098581000a0004718836d068212bc0468581000a0d04009801d002212bc7c980011c6210d420d860f001a024a009c581000e000c0028001002603643494013800e16040028001002a0db4008800301ea455c0598125232e2e7473781d700623142008c0050b02001c001800100422dac00a836d002204d45ce80130612055c16e86ef01ca081a009c0050052015407a80130036001400080e518d5004e00d80050002008c04381251ac203ac0eb813c802300842c080050022004c21f85468027004400280010b02001c001827b0266008400a836d16d603d43ee8b9d0036009c16e80f5000a0004377801318fe31740f7807080270014000802300b204940364011800a00042c08007000609ec0998021002a0db45b580f5003e1f742198b9d0036009c0ab82dd0c1e43d41848011002601cc0c081ba804f00140008daf18e20494011401f800a16040038003004200545b5810d023a1ed400f4021804200140008581000e000c2a280e904f604cc718836d0a823e4c0e9811b16020e240178fb9095e0ffc25d871f0d5a00b401385a10b7a426c02b80a1006a003416e8076806b02ec18080811ebe02ba013c581000e15040138005000238c41b68545003a074c07a8ebb0382030c8518e11013a027c07c804701020184082817f01b900ce0028001026612ec38f86ad010204145ce402f825a1e046a98b50804300142c08007000615140748e31122e04746cb801f80960014000827b026600c40d381f2800f0a2c002c00719660012003c0c7000e006c1558004800f00142e7808b19fe00bc01b808501661d6c26a863f02250016037801f019a001c08a82dd02aa0b0401091971a7600145ce915703e600c40eb8c3918a600d42838017216a15dc100804d189100860378e6e800f01bc65c800700420016066801f059e01bc737800501f61ac438386a90d7a02046d28d3b232e2e740eb8033085610c429585df065203b400b80630aee012c02080f50b5e031c2d8810b05da012413590cf007900ce0379048800b03340378e6f1a76020c019800480430b7400f400780de32e403791971a7607cc01880070fba1b6405380a51b2e008405e822b019232aa018d1971b4a025c0f9401f8062007c0f0404180961abc3a280e10b21007e01880cd0582000c00f81d300821aa48cb8d3b173a264c6d2801b00a22c040218a7300fe045c2b6875303e5010e0668003003e00c40e98041173a0b0469d8993003601442bb8523004e03d40218da5232e1aa4718807d0166031c024860d00fe04ec16183652262452402285a31eaa01aa028d0a101c232da00fc0cd003e0784018c06f1cde01bc028803103ae465a018c0cd00de014400d8d3b1b4a264c6548031189a34bc0be8d070f5a3594281809a80631a047a38f3f231a1e240c9803105ed01be037802d019a000c01d8003002e00fc077406f80a20334001803b003600fc00b89f3019e0264357873500de2ed4025406f8006005c067803f0036026435787350d3a0222028c0cd0122037c5ce803b002e01bc028892d007e03b42c440918912144c5ce407f8d7a100c0b3809100fd021601f80951d390116291804480fb02c4871808503ae01ba03dc42b0f5e0192020c07b001a006c020806080f73a5c03d8296808b0444022407780ee2f6c0788da680ef013c07b8bdc80d7039c6604033823e00cc3ef400591ee002400284030f261f7c60786af0d1e03b424c811f01fe04ac00b81d7020e15dc0264063822e0eea01bc0b50115000600081e1006e0304000801720c2018c060800120c2) (q (ReplayFast.packedGroup 4 0x26000800b011d0016000800b000e387400c8489000a003c010800912621004006807a801f00140058937001e002c00680130022227c86589428023002c0038966801f002c00386b10e0e003c4b3800100260064244801e801f00040058e1d00210016000800b000e38745d38013003212244b4889712ba24bc08c800d127a02ac74e80ed0d6225ac383800480170004007800b0afa006c00980170252005400e8e9d14fd007600386b10e0e00e200ac0010016003c00b81290afa005400d8007174e0064244801d0d621c1c56f8005800a10aa00ec0010016003c00b80130afa006c5d38e9d02522992002c0010afa2e9c0018013003212242f187c7065203240028129009e2b040ba8cc2800b00045d38003000e006432a81530009005e000801b000e38745d380190912002403286b10e0e10ac2008b06802b000400d80071c3a2e9c00c8489002a002405b88e4802b000400d8ba7003a001c00988c921c62382007c001001e387447b800b0c3e00042be8022801f0004005857d000e387400981191a15002e000800b00362e9c00180130032122400381e10056003c1949043018a35848c48ca9004a049447c825115e1003e00081e1000600646af802f02a632a4027800f1ac23f84054400b83c2000400d801303b6002c0018ba7000e) (ReplayFast.packedGroup 2 0x82e30002002c5d3896f0016001c4b380090016004c0018ccb113d000e002800b00261c243598003220e227a001c0010dfe1c2c382873f0802002400286010532002c0038ba70006004c00c848900f2049422d829f0c3e26242be817112fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31142 : (runProg 6 (evenMask 217) (s31142,get4 s31142 0) p31142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h127
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s31142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5406 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z6882,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z178 76),Z4702,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z7035,Z2238,Z2238⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5050 u63 63) u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5794,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u40 Z2463 40),(R Z7303 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3708⟩,⟨⟨Z663,(R Z5185 u84 84),Z663,Z663⟩,⟨(R u40 Z1831 40),(R Z6749 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7593,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4487 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5468,Z1032,Z1032⟩,⟨Z2131,Z6901,Z2131,Z2131⟩,Z3317⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4921 u78 78) u86 86) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1358,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1358,Z1358⟩,⟨(R Z2267 u12 12),(R Z7074 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3545⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1701 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z7359,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R (R Z5251 u86 86) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1911,(R Z6783 u80 80),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z7727,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6937 u80 80),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3359⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1387,Z5722,Z1387,Z1387⟩,⟨(R (R Z2320 u46 46) u61 61),Z7129,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z538,(R (R Z5113 u84 84) u93 93),Z538,Z538⟩,⟨Z1755,(R (R Z5867 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2590 116),(R Z7471 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5297 u63 63) u86 86) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6808,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2864,Z7827,Z2864,Z2864⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z4648 u63 63) u127 127),Z87,Z87⟩,⟨(R u71 Z1171 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z6978,Z2219,Z2219⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5020 u63 63) u78 78) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),Z5759,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2428,Z7235,Z2428,Z2428⟩,Z3647⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5151 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1788,Z6728,Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z7524,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5354 u90 90) u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2021 71),Z6844,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4414 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,(R (R (R Z5414 u63 63) u90 90) u127 127),Z972,Z972⟩,⟨(R u57 Z2095 57),Z6887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4727 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z7055,Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5056 u63 63) u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5804,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z7317,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨Z2731,Z7605,Z2731,Z2731⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4500 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1062,Z5478,Z1062,Z1062⟩,⟨(R (R Z2157 u46 46) u58 58),Z6920,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u7 Z304 7),(R (R Z4928 u78 78) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1368,(R Z5691 u100 100),Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z7085,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3563⟩,⟨⟨(R Z514 u12 12),(R (R Z5081 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,Z5840,Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z7398 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5267 u63 63) u86 86) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1921,(R Z6789 u80 80),Z1921,Z1921⟩,⟨Z2825,Z7742,Z2825,Z2825⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6946,Z2196,Z2196⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4978 u63 63) u78 78) u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R (R Z5737 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2339,Z7152,Z2339,Z2339⟩,Z3609⟩,⟨⟨(R u76 Z576 76),(R (R Z5129 u84 84) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1759 u100 100),(R (R Z5872 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z7492,Z2613,Z2613⟩,Z3821⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5311 u63 63) u86 86) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6812,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R Z2875 u127 127),(R (R Z4206 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4662,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1182,Z1182⟩,⟨Z2223,Z6993,Z2223,Z2223⟩,Z3441⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5026 u78 78),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2434,Z7254,Z2434,Z2434⟩,Z3661⟩,⟨⟨Z615,(R Z5158 u84 84),Z615,Z615⟩,⟨(R Z1813 u100 100),Z6734,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,Z7532,Z2652,Z2652⟩,Z3863⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5363 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u40 Z2035 40),Z6849,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2956 121),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4469 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z978,(R Z5429 u93 93),Z978,Z978⟩,⟨(R u121 Z2115 121),Z6891,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3071⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5668 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2247,Z7060,Z2247,Z2247⟩,Z3517⟩,⟨⟨(R u65 Z431 65),(R (R Z5062 u84 84) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R (R Z5810 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7332,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3725⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5207 u63 63) u86 86) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,Z6761,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z7639,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4526,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5487 u63 63) u127 127),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6924,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3327⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4936 u63 63) u78 78) u86 86) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z7097,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3569⟩,⟨⟨Z519,(R Z5095 u84 84),Z519,Z519⟩,⟨Z1726,(R (R Z5846 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z7404 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5275 u86 86),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u40 Z1925 40),Z6795,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2838,Z7755,Z2838,Z2838⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4602,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2206,Z6952,Z2206,Z2206⟩,Z3385⟩,⟨⟨(R u71 Z332 71),(R (R Z5000 u78 78) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1396,(R (R Z5749 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R Z2346 u110 110) u125 125),Z7179,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u76 Z586 76),(R (R Z5136 u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1763,(R Z6716 u80 80),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z7503,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨Z859,(R Z5322 u90 90),Z859,Z859⟩,⟨(R u7 Z1992 7),Z6829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u40 Z2886 40) 64),(R Z4221 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4672 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1205,(R Z5570 u93 93),Z1205,Z1205⟩,⟨Z2228,Z6998,Z2228,Z2228⟩,Z3451⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5036 u78 78),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1564,Z5774,Z1564,Z1564⟩,⟨(R Z2450 u127 127),Z7275,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3675⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5168 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1817,Z6738,Z1817,Z1817⟩,⟨Z2658,Z7568,Z2658,Z2658⟩,Z3875⟩,⟨⟨Z938,(R Z5375 u90 90),Z938,Z938⟩,⟨(R u40 Z2047 40),Z6857,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z2963 121),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R (R (R Z5453 u63 63) u100 100) u127 127),Z987,Z987⟩,⟨(R u121 Z2123 121),Z6895,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z268,(R (R Z4914 u78 78) u84 84),Z268,Z268⟩,⟨Z1341,(R Z5673 u100 100),Z1341,Z1341⟩,⟨Z2254,(R Z7069 u80 80),Z2254,Z2254⟩,Z3527⟩,⟨⟨Z459,(R (R Z5066 u84 84) u86 86),Z459,Z459⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7354,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨(R u7 Z725 7),(R (R Z5233 u86 86) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,Z6772,Z1900,Z1900⟩,⟨Z2758,Z7682,Z2758,Z2758⟩,(R (R (R Z4119 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z4552 u63 63) u127 127),Z35,Z35⟩,⟨Z1088,(R (R Z5493 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2177,(R Z6932 u80 80),Z2177,Z2177⟩,Z3352⟩,⟨⟨(R u71 Z319 71),(R Z4959 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1381,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1381,Z1381⟩,⟨Z2310,Z7110,Z2310,Z2310⟩,Z3583⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1738,(R (R Z5851 u63 63) u127 127),Z1738,Z1738⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7445 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩,⟨⟨(R u1 Z821 1),(R Z5285 u86 86),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,Z6799,Z1957,Z1957⟩,⟨Z2852,Z7778,Z2852,Z2852⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4619 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5542 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z6965,Z2212,Z2212⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R Z5012 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5754,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2408,Z7203,Z2408,Z2408⟩,Z3641⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5146 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1770,Z6721,Z1770,Z1770⟩,⟨(R u116 Z2643 116),Z7515,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3837⟩,⟨⟨Z877,(R (R Z5338 u90 90) u93 93),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6839,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57),(R Z4246 u86 86)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4688,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1228 96),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,Z7019,Z2234,Z2234⟩,Z3471⟩,⟨⟨(R u1 Z395 1),(R Z5042 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5784,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2454,(R Z7297 u80 80),Z2454,Z2454⟩,Z3691⟩,⟨⟨(R Z651 u93 93),(R Z5176 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u40 Z1823 40),Z6742,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 Z2694 116),Z7588,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3931⟩,⟨⟨Z943,(R Z5395 u90 90),Z943,Z943⟩,⟨(R u40 Z2053 40),Z6865,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u57 Z3021 57),Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4368 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4716,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1244 57),(R Z5653 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z7046,Z2239,Z2239⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R Z5052 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5795 u63 63) u127 127),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u64 Z2464 64),Z7308,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3710⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1833,Z6750,Z1833,Z1833⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7594,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4490 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5471,Z1044,Z1044⟩,⟨Z2136,Z6914,Z2136,Z2136⟩,Z3318⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4925 u78 78) u86 86) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1363,(R Z5680 u100 100),Z1363,Z1363⟩,⟨(R Z2268 u12 12),(R Z7075 u80 80),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3547⟩,⟨⟨(R u76 Z481 76),(R (R Z5077 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1703 65),Z5833,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z7361,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩,⟨⟨(R u71 Z749 71),(R (R Z5256 u86 86) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z6785 u80 80),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z7737,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6938 u80 80),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R (R Z4968 u78 78) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,Z5723,Z1388,Z1388⟩,⟨Z2332,Z7130,Z2332,Z2332⟩,Z3595⟩,⟨⟨Z545,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z545,Z545⟩,⟨Z1756,(R (R Z5868 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2596,Z7489,Z2596,Z2596⟩,Z3803⟩,⟨⟨(R u65 Z845 65),(R Z5301 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6809,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R Z2872 u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,Z4650,Z88,Z88⟩,⟨(R u71 Z1172 71),(R Z5553 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z6985,Z2220,Z2220⟩,Z3427⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5021 u78 78),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5760 u63 63) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2429,Z7245,Z2429,Z2429⟩,Z3649⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5154 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1790,Z6731,Z1790,Z1790⟩,⟨(R u116 Z2648 116),Z7527,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3859⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5356 u90 90) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2022 71),Z6845,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4416 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R (R (R Z5416 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨(R u57 Z2097 57),Z6888,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5663 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z7056,Z2243,Z2243⟩,Z3506⟩,⟨⟨(R u65 Z427 65),(R (R Z5058 u84 84) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5805,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7320,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3716⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z6756,Z1879,Z1879⟩,⟨Z2735,Z7614,Z2735,Z2735⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4502 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5479,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6921,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3323⟩,⟨⟨(R u7 Z305 7),(R (R Z4930 u78 78) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z7087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3564⟩,⟨⟨(R Z515 u12 12),(R (R Z5086 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1713,Z5841,Z1713,Z1713⟩,⟨(R u121 Z2547 121),(R Z7399 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5268 u86 86),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1922,(R Z6790 u80 80),Z1922,Z1922⟩,⟨Z2826,Z7748,Z2826,Z2826⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4587 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z5523 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6947,Z2198,Z2198⟩,Z3380⟩,⟨⟨(R u71 Z329 71),(R (R Z4991 u78 78) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R (R Z5742 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z7154,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3610⟩,⟨⟨(R u76 Z580 76),(R (R Z5131 u84 84) u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1760 u100 100),Z6713,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2625,Z7494,Z2625,Z2625⟩,Z3822⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5312 u63 63) u86 86) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6814,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R Z2876 u127 127),(R (R Z4208 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1194,(R Z5560 u93 93),Z1194,Z1194⟩,⟨Z2224,Z6994,Z2224,Z2224⟩,Z3443⟩,⟨⟨(R u71 Z361 71),(R Z5027 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5769,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2440,Z7258,Z2440,Z2440⟩,Z3663⟩,⟨⟨Z620,(R Z5159 u84 84),Z620,Z620⟩,⟨(R Z1814 u100 100),Z6735,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,Z7539,Z2655,Z2655⟩,Z3864⟩,⟨⟨Z917,(R Z5371 u90 90),Z917,Z917⟩,⟨(R u40 Z2041 40),Z6852,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z2957 121),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4472 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,(R Z5447 u100 100),Z981,Z981⟩,⟨(R u121 Z2117 121),Z6892,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u58 58),(R Z5669 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2248,Z7061,Z2248,Z2248⟩,Z3519⟩,⟨⟨Z436,(R (R Z5063 u84 84) u86 86),Z436,Z436⟩,⟨(R u1 Z1672 1),Z5812,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7333,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3726⟩,⟨⟨(R u7 Z720 7),(R Z5216 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R Z6764 u80 80),Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),Z7648,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5489,Z1077,Z1077⟩,⟨Z2164,Z6925,Z2164,Z2164⟩,Z3328⟩,⟨⟨(R u7 Z316 7),(R (R Z4946 u78 78) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1376,(R Z5703 u100 100),Z1376,Z1376⟩,⟨(R u76 Z2287 76),Z7100,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3570⟩,⟨⟨(R u76 Z522 76),(R Z5096 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1729,Z5848,Z1729,Z1729⟩,⟨Z2560,(R Z7412 u80 80),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z811,(R (R (R Z5276 u63 63) u86 86) u127 127),Z811,Z811⟩,⟨(R u40 Z1928 40),Z6796,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2848,Z7758,Z2848,Z2848⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R Z5532 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5001 u63 63) u78 78) u100 100) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1398,Z5750,Z1398,Z1398⟩,⟨(R Z2347 u125 125),Z7185,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3632⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1764 u100 100),Z6717,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z7508,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨Z864,(R Z5325 u90 90),Z864,Z864⟩,⟨(R u7 Z1993 7),Z6831,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u40 Z2888 40),(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4674,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u32 32),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2230,Z7009,Z2230,Z2230⟩,Z3456⟩,⟨⟨Z387,(R Z5039 u78 78),Z387,Z387⟩,⟨Z1565,Z5777,Z1565,Z1565⟩,⟨(R Z2451 u127 127),(R Z7293 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3677⟩,⟨⟨(R Z647 u78 78),(R Z5170 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u40 Z1819 40),Z6739,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2659,Z7578,Z2659,Z2659⟩,Z3881⟩,⟨⟨Z940,(R (R (R Z5381 u63 63) u90 90) u127 127),Z940,Z940⟩,⟨(R u40 Z2048 40),Z6859,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4484 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u52 52),Z5462,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u121 Z2125 121),Z6897,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z269,(R (R Z4915 u78 78) u84 84),Z269,Z269⟩,⟨Z1346,(R Z5674 u100 100),Z1346,Z1346⟩,⟨Z2256,(R Z7070 u80 80),Z2256,Z2256⟩,Z3528⟩,⟨⟨(R Z461 u12 12),(R (R Z5071 u84 84) u86 86),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5822 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7355,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,(R Z6779 u80 80),Z1902,Z1902⟩,⟨Z2761,Z7686,Z2761,Z2761⟩,(R (R (R Z4120 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4554,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5496,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6933 u80 80),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3353⟩,⟨⟨(R u71 Z320 71),(R Z4961 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z7111,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3586⟩,⟨⟨(R u76 Z529 76),(R (R Z5104 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1743,(R (R Z5852 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7446 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u1 Z823 1),(R Z5290 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6802,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z2854,Z7799,Z2854,Z2854⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4620 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R Z5544 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z6967,Z2213,Z2213⟩,Z3415⟩,⟨⟨(R u7 Z337 7),(R Z5013 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1417 u12 12) u32 32),Z5755,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2423,Z7205,Z2423,Z2423⟩,Z3642⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1773,Z6723,Z1773,Z1773⟩,⟨(R u116 Z2644 116),Z7518,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3839⟩,⟨⟨Z879,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z879,Z879⟩,⟨(R u71 Z2016 71),Z6840,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57),(R Z4248 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R Z4691 u63 63) u127 127),Z164,Z164⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2235,Z7024,Z2235,Z2235⟩,Z3472⟩,⟨⟨(R u1 Z396 1),(R Z5045 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5785 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u40 Z2459 40),(R Z7298 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3692⟩,⟨⟨Z653,(R (R (R Z5177 u63 63) u84 84) u127 127),Z653,Z653⟩,⟨(R u40 Z1825 40),Z6744,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2697 116),Z7589,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3947⟩,⟨⟨Z958,(R (R (R Z5396 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨(R u40 Z2054 40),Z6866,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u57 Z3022 57),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4376 u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5411 u63 63) u90 90) u127 127),Z969,Z969⟩,⟨(R u57 Z2091 57),Z6885,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4720 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5655 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2240,(R Z7053 u80 80),Z2240,Z2240⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5053 u63 63) u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5800,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u40 Z2472 40),Z7309,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3712⟩,⟨⟨Z705,(R Z5188 u84 84),Z705,Z705⟩,⟨(R u40 Z1836 40),Z6751,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7596,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4492 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5472 u63 63) u127 127),Z1046,Z1046⟩,⟨Z2145,Z6918,Z2145,Z2145⟩,Z3319⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4926 u78 78) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1364,(R Z5685 u100 100),Z1364,Z1364⟩,⟨Z2269,(R Z7078 u80 80),Z2269,Z2269⟩,Z3550⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5079 u84 84) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5836 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z7380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5257 u63 63) u86 86) u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R Z6786 u80 80),Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z7738,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z6939 u80 80),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R (R Z4976 u78 78) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R (R Z5731 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2334,Z7138,Z2334,Z2334⟩,Z3596⟩,⟨⟨(R u76 Z574 76),(R (R Z5127 u84 84) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1757,(R (R Z5870 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z7490,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5302 u63 63) u86 86) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z6810,Z1977,Z1977⟩,(R Z2873 u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4652,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5556 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,Z6988,Z2221,Z2221⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R Z5022 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1458,Z5766,Z1458,Z1458⟩,⟨Z2431,Z7249,Z2431,Z2431⟩,Z3651⟩,⟨⟨Z599,(R Z5155 u84 84),Z599,Z599⟩,⟨Z1791,Z6732,Z1791,Z1791⟩,⟨(R u116 Z2649 116),Z7528,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3861⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6847,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,(R (R (R Z5417 u63 63) u90 90) u127 127),Z975,Z975⟩,⟨(R u57 Z2099 57),Z6889,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4731 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5665 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2244,Z7058,Z2244,Z2244⟩,Z3509⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R (R Z5806 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7322,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3718⟩,⟨⟨(R u7 Z714 7),(R (R Z5193 u86 86) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z6757,Z1893,Z1893⟩,⟨Z2738,Z7615,Z2738,Z2738⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R (R Z5480 u63 63) u127 127),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2160 u58 58),Z6922,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3324⟩,⟨⟨(R u7 Z309 7),(R (R Z4931 u78 78) u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z5696 u100 100),Z1372,Z1372⟩,⟨(R u76 Z2278 76),Z7088,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3566⟩,⟨⟨(R Z517 u12 12),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1723,(R (R Z5842 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z7400 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨(R Z782 u32 32),(R Z5270 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1923,(R Z6792 u80 80),Z1923,Z1923⟩,⟨Z2832,Z7750,Z2832,Z2832⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6949,Z2200,Z2200⟩,Z3382⟩,⟨⟨(R u71 Z330 71),(R (R Z4995 u78 78) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R (R Z5746 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z7167,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R u76 Z581 76),(R (R Z5132 u84 84) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1761 u100 100),Z6714,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z7497,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5320 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6815,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R Z2877 u127 127),(R Z4214 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1195,(R Z5564 u93 93),Z1195,Z1195⟩,⟨Z2225,Z6995,Z2225,Z2225⟩,Z3445⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5028 u63 63) u78 78) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5772,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7265,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3665⟩,⟨⟨Z621,(R Z5163 u84 84),Z621,Z621⟩,⟨(R Z1815 u100 100),Z6736,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z7548,Z2656,Z2656⟩,Z3866⟩,⟨⟨Z922,(R (R (R Z5372 u63 63) u90 90) u127 127),Z922,Z922⟩,⟨(R u40 Z2042 40),Z6853,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z2961 121),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4474 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5449 u100 100),Z982,Z982⟩,⟨(R u121 Z2119 121),Z6893,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u116 Z3105 116)⟩,⟨⟨Z247,(R (R Z4906 u78 78) u84 84),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5670 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,Z7064,Z2250,Z2250⟩,Z3521⟩,⟨⟨Z440,(R (R Z5064 u84 84) u86 86),Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7334,Z2507,Z2507⟩,Z3727⟩,⟨⟨(R u7 Z722 7),(R Z5220 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,Z6769,Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),Z7651,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5491,Z1079,Z1079⟩,⟨Z2166,Z6928,Z2166,Z2166⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R (R Z4950 u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨(R Z2289 u100 100),Z7104,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3572⟩,⟨⟨(R u76 Z523 76),(R Z5100 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1734,(R (R Z5849 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7413 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R Z5283 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1937 40),Z6797,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2850 u63 63),Z7763,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5540 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,Z6961,Z2209,Z2209⟩,Z3388⟩,⟨⟨Z334,(R Z5010 u78 78),Z334,Z334⟩,⟨Z1403,(R (R Z5751 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2401,(R Z7193 u80 80),Z2401,Z2401⟩,Z3633⟩,⟨⟨(R u76 Z588 76),(R Z5138 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z7512,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3833⟩,⟨⟨Z873,(R (R (R Z5326 u63 63) u90 90) u127 127),Z873,Z873⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2911 116),(R Z4228 u86 86)⟩⟩,⟨⟨⟨Z141,Z4682,Z141,Z141⟩,⟨(R Z1207 u32 32),(R Z5574 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,Z7012,Z2232,Z2232⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R Z5040 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u32 32),(R (R Z5778 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2452 u127 127),(R Z7294 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3689⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1820,Z6740,Z1820,Z1820⟩,⟨Z2665,Z7581,Z2665,Z2665⟩,(R Z3903 u84 84)⟩,⟨⟨Z941,(R Z5388 u90 90),Z941,Z941⟩,⟨(R u40 Z2049 40),Z6860,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3018,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4485 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z994 u52 52),(R (R Z5463 u63 63) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z270,(R (R Z4919 u78 78) u84 84),Z270,Z270⟩,⟨Z1347,(R Z5676 u100 100),Z1347,Z1347⟩,⟨Z2259,(R Z7072 u80 80),Z2259,Z2259⟩,Z3531⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1698 65),Z5826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z7356,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3735⟩,⟨⟨(R u71 Z745 71),(R (R Z5248 u86 86) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,(R Z6780 u80 80),Z1903,Z1903⟩,⟨Z2764,Z7693,Z2764,Z2764⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5498 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6934 u80 80),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R u71 Z321 71),(R Z4964 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,Z5715,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z7120,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z531,(R (R Z5106 u84 84) u93 93),Z531,Z531⟩,⟨Z1744,(R (R Z5861 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7461 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5291 u63 63) u86 86) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6803,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2855,Z7800,Z2855,Z2855⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5548 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,Z6968,Z2216,Z2216⟩,Z3422⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5014 u78 78),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5757,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2425 u63 63),Z7208,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3644⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5148 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1782,Z6724,Z1782,Z1782⟩,⟨(R u116 Z2645 116),Z7522,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3840⟩,⟨⟨Z882,(R (R Z5352 u90 90) u100 100),Z882,Z882⟩,⟨(R u71 Z2018 71),Z6841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57),(R (R (R Z4252 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4694,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,(R Z5582 u93 93),Z1235,Z1235⟩,⟨Z2236,Z7026,Z2236,Z2236⟩,Z3473⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1584 96),(R (R Z5787 u63 63) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2461,(R Z7299 u80 80),Z2461,Z2461⟩,Z3696⟩,⟨⟨Z654,(R Z5181 u84 84),Z654,Z654⟩,⟨Z1827,Z6745,Z1827,Z1827⟩,⟨(R u116 Z2703 116),Z7590,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5401 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2055 40),Z6878,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u57 Z3032 57),Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4408 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5413 u90 90),Z971,Z971⟩,⟨(R u57 Z2093 57),(R Z6886 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4722,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5661 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z7054,Z2241,Z2241⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5055 u63 63) u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1637 96),(R (R Z5801 u63 63) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2473 64),Z7310,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1842 u52 52),Z6753,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2719,Z7602,Z2719,Z2719⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4494 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5474,Z1049,Z1049⟩,⟨Z2151,Z6919,Z2151,Z2151⟩,Z3320⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4927 u78 78) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1365,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1365,Z1365⟩,⟨Z2271,Z7083,Z2271,Z2271⟩,Z3551⟩,⟨⟨Z493,(R (R Z5080 u84 84) u90 90),Z493,Z493⟩,⟨Z1706,(R (R Z5837 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z7396,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5266 u86 86),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1920,(R Z6787 u80 80),Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7741,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z6942 u80 80),Z2194,Z2194⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R (R Z4977 u78 78) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z5736,Z1390,Z1390⟩,⟨Z2336,Z7145,Z2336,Z2336⟩,Z3606⟩,⟨⟨(R u76 Z575 76),(R (R Z5128 u84 84) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1758,(R (R Z5871 u63 63) u127 127),Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),Z7491,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3818⟩,⟨⟨(R u65 Z849 65),(R Z5308 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6811,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z2874,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5557 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z6989,Z2222,Z2222⟩,Z3430⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5023 u78 78),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1461,(R (R Z5767 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2432,Z7250,Z2432,Z2432⟩,Z3656⟩,⟨⟨Z609,(R (R (R Z5156 u63 63) u84 84) u127 127),Z609,Z609⟩,⟨Z1805,(R Z6733 u80 80),Z1805,Z1805⟩,⟨Z2651,Z7530,Z2651,Z2651⟩,Z3862⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2024 u104 104),Z6848,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z2955 121),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,(R Z5425 u93 93),Z976,Z976⟩,⟨(R u121 Z2112 121),Z6890,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5666 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2245,Z7059,Z2245,Z2245⟩,Z3512⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5061 u84 84) u86 86) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z7329,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3722⟩,⟨⟨(R u7 Z716 7),(R (R Z5206 u86 86) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,Z6760,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z7627,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4518,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5486,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6923,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R (R Z4935 u78 78) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2281 76),Z7092,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3568⟩,⟨⟨(R Z518 u12 12),(R Z5093 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1724,Z5845,Z1724,Z1724⟩,⟨(R u121 Z2550 121),(R Z7401 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5274 u86 86),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1924,Z6793,Z1924,Z1924⟩,⟨Z2837,Z7751,Z2837,Z2837⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,Z6950,Z2204,Z2204⟩,Z3384⟩,⟨⟨(R u71 Z331 71),(R (R Z4997 u78 78) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1394,Z5748,Z1394,Z1394⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7173 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u76 Z582 76),(R (R Z5134 u84 84) u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1762 u100 100),Z6715,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),Z7498,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5321 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5565 u63 63) u93 93) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,Z6997,Z2226,Z2226⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5035 u63 63) u78 78) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R Z5773 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2449,Z7274,Z2449,Z2449⟩,Z3670⟩,⟨⟨Z625,(R (R (R Z5164 u63 63) u84 84) u127 127),Z625,Z625⟩,⟨(R Z1816 u100 100),Z6737,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2657,Z7561,Z2657,Z2657⟩,Z3868⟩,⟨⟨Z926,(R Z5373 u90 90),Z926,Z926⟩,⟨(R u40 Z2044 40),Z6856,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u121 Z2962 121),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4477 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,(R Z5452 u100 100),Z984,Z984⟩,⟨(R u121 Z2121 121),Z6894,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u116 Z3117 116)⟩,⟨⟨Z267,(R (R Z4912 u78 78) u84 84),Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2253,(R Z7068 u80 80),Z2253,Z2253⟩,Z3524⟩,⟨⟨Z446,(R (R Z5065 u84 84) u86 86),Z446,Z446⟩,⟨(R u65 Z1692 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7353,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z6771,Z1899,Z1899⟩,⟨Z2757,Z7669,Z2757,Z2757⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5492,Z1082,Z1082⟩,⟨Z2171,Z6931,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1379,(R Z5705 u100 100),Z1379,Z1379⟩,⟨Z2295,Z7108,Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1735,Z5850,Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7416 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5284 u63 63) u86 86) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6798,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z7769,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4618 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z6964,Z2210,Z2210⟩,Z3390⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5011 u63 63) u78 78) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1409,(R (R Z5752 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2402,(R Z7195 u80 80),Z2402,Z2402⟩,Z3635⟩,⟨⟨(R u76 Z592 76),(R Z5142 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1768,Z6720,Z1768,Z1768⟩,⟨(R u116 Z2642 116),Z7513,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩,⟨⟨Z875,(R (R Z5337 u90 90) u93 93),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4242 u86 86)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4684,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 Z1217 96),(R Z5575 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,Z7016,Z2233,Z2233⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5041 u63 63) u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5782 u63 63) u127 127),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R Z2453 u127 127),(R Z7295 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3690⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5173 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1822,Z6741,Z1822,Z1822⟩,⟨(R u116 Z2693 116),Z7584,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3915⟩,⟨⟨Z942,(R (R (R Z5389 u63 63) u90 90) u127 127),Z942,Z942⟩,⟨(R u40 Z2052 40),Z6863,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u57 Z3020 57),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4486 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z6900,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z286,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),Z286,Z286⟩,⟨Z1349,(R Z5678 u100 100),Z1349,Z1349⟩,⟨(R Z2264 u12 12),(R Z7073 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3534⟩,⟨⟨(R Z464 u12 12),(R (R Z5073 u84 84) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1700 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z7358,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3737⟩,⟨⟨(R u71 Z746 71),(R (R Z5249 u86 86) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,(R Z6782 u80 80),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),Z7705,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5501,Z1129,Z1129⟩,⟨(R Z2186 u122 122),(R Z6936 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3357⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4965 u63 63) u78 78) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,(R (R Z5716 u63 63) u127 127),Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u61 61),Z7121,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z535,(R (R Z5108 u84 84) u93 93),Z535,Z535⟩,⟨Z1746,(R (R Z5862 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2589 116),(R Z7470 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),(R Z5296 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6807,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2863,Z7804,Z2863,Z2863⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4636,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5549 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z6976,Z2217,Z2217⟩,Z3424⟩,⟨⟨(R u7 Z339 7),(R Z5019 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),Z5758,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2426 u63 63),Z7217,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩,⟨⟨(R u76 Z596 76),(R Z5150 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z7523,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5353 u90 90) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2019 71),Z6842,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4698,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1239 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z7031,Z2237,Z2237⟩,Z3475⟩,⟨⟨(R u1 Z401 1),(R Z5049 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1585 96),(R (R Z5788 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z7300 u80 80),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3707⟩,⟨⟨Z657,(R (R (R Z5182 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R u40 Z1829 40),Z6747,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7591,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6880,Z2083,Z2083⟩,(R u57 Z3033 57),Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31142 ok31142)
