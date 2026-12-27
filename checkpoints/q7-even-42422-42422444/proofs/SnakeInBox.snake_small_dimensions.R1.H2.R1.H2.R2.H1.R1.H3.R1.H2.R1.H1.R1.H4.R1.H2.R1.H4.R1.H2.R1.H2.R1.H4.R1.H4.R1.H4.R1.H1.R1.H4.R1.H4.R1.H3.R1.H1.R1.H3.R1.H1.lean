import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s22237 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100063612026934) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 7453160220494521352200) (lf 32438747504683) (lf 32438747504683)) (lf 14430134419) (lf 3375445)) (node (node (lf 42334217805837) (lf 1053958869493825620) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869924) (lf 6789077436038792790028) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 69825364451415) (lf 1008892087498440732)) (node (node (lf 5704491029) (lf 1130525561656688652) (lf 5704491029) (lf 5704491029)) (node (lf 1548445) (lf 909808493555744788) (lf 1548445) (lf 1548445)) (lf 1859763) (lf 123154362826848)) (node (node (lf 103914386186381) (lf 1130525563669954602) (lf 103914386186381) (lf 103914386186381)) (node (lf 99739700883462732043010058) (lf 828755793682972704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3375389) (lf 963864886311043116))) (node (node (node (lf 1597579) (lf 1008908579166224442) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 882780298318970888) (lf 1417261) (lf 1417261)) (lf 65426780905495) (lf 3318163)) (node (node (lf 385055) (lf 1053962167626055770) (lf 385055) (lf 385055)) (node (lf 93696104730989123407855654) (lf 6789149493632830849036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101321437) (lf 1008900883591462956)) (node (node (lf 118209782145171) (lf 1130496975025029142) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752224440) (lf 828744798566613014) (lf 12752224440) (lf 12752224440)) (lf 16577642678) (lf 9329164408)) (node (node (lf 6375596059) (lf 138001460625470) (lf 6375596059) (lf 6375596059)) (node (lf 8634058124478159274122) (lf 6789149506826970382372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195179) (lf 819754096684089396))) (node (node (node (lf 11074084997) (lf 119855223881800) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 7231952413996934955016) (lf 3288719403) (lf 3288719403)) (lf 1835222) (lf 3285391)) (node (node (lf 7600842271574581133446) (lf 1103458883646619656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 6789077440436839301140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1612353544697692198) (lf 837769595577647158)) (node (node (lf 1261038684136980488) (lf 137999044706330) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 46734412161093) (lf 7453313350578433622038) (lf 46734412161093) (lf 46734412161093)) (lf 211114689232992) (lf 918820094346887196)) (node (node (lf 6644097059) (lf 5534653800828964536328) (lf 6644097059) (lf 6644097059)) (node (lf 1695823) (lf 7453376409769309945894) (lf 1695823) (lf 1695823)) (lf 3473717) (lf 981883682867068980))) (node (node (node (lf 1630343) (lf 1008918475173527628) (lf 1630343) (lf 1630343)) (node (lf 167129056116752) (lf 666609712812425228) (lf 167129056116752) (lf 167129056116752)) (lf 9224362949183415074970) (lf 3219847)) (node (node (lf 1812111379) (lf 1130504670667014152) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 855765297221861396) (lf 105016045559979) (lf 105016045559979)) (lf 974899) (lf 9060679752)) (node (node (lf 120409073868947) (lf 137999715794980) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 7453223280784909303834) (lf 56630687899719) (lf 56630687899719)) (lf 3244301) (lf 810742498980167724)) (node (node (lf 56628540137507) (lf 7010429355525432049672) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388905489) (lf 999910174259494960) (lf 44535388905489) (lf 44535388905489)) (lf 3162439) (lf 100064014434358)))) (node (node (node (node (lf 548883) (lf 100064014827574) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 6789095448238279049224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 186922681647124) (lf 3490133)) (node (node (lf 81000834017453136398098442) (lf 1008923972329013334) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112755220) (lf 6051225687487578062860) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 123710025162959) (lf 85769960259591)) (node (node (lf 810733704834072708) (lf 1103473178103300116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 7453313349478921994260) (lf 1564735) (lf 1564735)) (lf 2007221) (lf 123154631426144)) (node (node (lf 990878240020267148) (lf 134703730999344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 891813885987192864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3522845) (lf 1008900881242652716))) (node (node (node (lf 7158066364012550996100) (lf 102262635282490) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 6125057697579801018376) (lf 26941055082509) (lf 26941055082509)) (lf 14430134423) (lf 3424613)) (node (node (lf 1302673) (lf 123153356210272) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 909804095509233676) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 94567329103916)) (node (node (lf 963870386419851398) (lf 1103492969447112726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1540280) (lf 6272631657866327261206) (lf 1540280) (lf 1540280)) (lf 2056379) (lf 7527082315773431414812)) (node (node (lf 12819095707) (lf 134703328395332) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 7453250307880231714852) (lf 42336231399437) (lf 42336231399437)) (lf 3440941) (lf 954862082686779444))) (node (node (node (lf 13221601413) (lf 8456536136) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 7231979435594699227144) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3424627)) (node (node (lf 3288473613) (lf 1130485978969063432) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 675621313334919188) (lf 66524279136309) (lf 66524279136309)) (lf 199018786078794) (lf 100063611633675)) (node (node (lf 50031738740763) (lf 134703462531104) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 7453367393773962166294) (lf 117111747289283) (lf 117111747289283)) (lf 3227907) (lf 963856090218020892)) (node (node (lf 11476983971) (lf 6272523563778688778248) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 7453313361573549899818) (lf 5302214727) (lf 5302214727)) (lf 3408183) (lf 98964100382772))) (node (node (node (lf 9731907717) (lf 112158642585676) (lf 9731907717) (lf 9731907717)) (node (lf 3557187619) (lf 666609713886167052) (lf 3557187619) (lf 3557187619)) (lf 14832853149) (lf 3408255)) (node (node (lf 5570256915) (lf 1103490769484300296) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 81369229426708) (lf 105015911211163) (lf 105015911211163)) (lf 1666396739890462770) (lf 112159515148364)) (node (node (lf 8043618171440365453450) (lf 1130507971215212582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113263053914246) (lf 909811792090628122) (lf 113263053914246) (lf 113263053914246)) (lf 3211535) (lf 819749698637578284)) (node (node (lf 819750800901554310) (lf 666607517010395144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396644407632502292496) (lf 882806687403638840) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3490121) (lf 954863184614424630)))) (node (node (node (node (lf 1204357) (lf 954865383637680186) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 7453178234893030866952) (lf 129205167038635) (lf 129205167038635)) (lf 14295916693) (lf 3424599)) (node (node (lf 112711552868493) (lf 117656200724566) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 7010456379322219577356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008928926708908190) (lf 85771236130844)) (node (node (lf 7822230220957683957892) (lf 1103486372243030036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719070564040734) (lf 882786896194338836) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8121147447) (lf 8053882891)) (node (node (lf 990895282651824268) (lf 138003608223792) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 129206375243971) (lf 909831583300042784) (lf 129206375243971) (lf 129206375243971)) (lf 3293473) (lf 94566053871660))) (node (node (node (lf 2483101701) (lf 1008918473160097864) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 7453223270889304653832) (lf 95119232770189) (lf 95119232770189)) (lf 14430036119) (lf 3359079)) (node (node (lf 1433739) (lf 123153759010912) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 828739302619283468) (lf 105015642841239) (lf 105015642841239)) (lf 128658095751330) (lf 954862086377865268)) (node (node (lf 3825393685) (lf 1130525562327777302) (lf 3825393685) (lf 3825393685)) (node (lf 13356277955) (lf 8191093041535610290198) (lf 13356277955) (lf 13356277955)) (lf 2007229) (lf 819740902141902876)) (node (node (lf 14966841503) (lf 1130514570432561222) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 7453340379872779288612) (lf 112713566560397) (lf 112713566560397)) (lf 3178801) (lf 918833286741590068))) (node (node (node (lf 1105927) (lf 8456699976) (lf 1105927) (lf 1105927)) (node (lf 1433771) (lf 8191237149027105013768) (lf 1433771) (lf 1433771)) (lf 1558297154224209946) (lf 3252619)) (node (node (lf 5435957257) (lf 1103472077786349576) (lf 5435957257) (lf 5435957257)) (node (lf 1515703) (lf 693635709696950292) (lf 1515703) (lf 1515703)) (lf 15772442795) (lf 954865384912748602)) (node (node (lf 85232590957989897477251082) (lf 138003608223776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112163408068740) (lf 765696601867157530) (lf 112163408068740) (lf 112163408068740)) (lf 3449251) (lf 85769960849436)) (node (node (lf 1351717) (lf 5534689829625983565832) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 909820588586516522) (lf 14966972619) (lf 14966972619)) (lf 3473723) (lf 1053941276905127988))) (node (node (node (lf 221195) (lf 963886876543598676) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 7305577262904345001996) (lf 12550856883) (lf 12550856883)) (lf 14832804045) (lf 774704907143184412)) (node (node (lf 14161191059) (lf 134699301863432) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 738671708118220820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2007219) (lf 116557561659476)) (node (node (lf 18143888236557) (lf 1130525563401519142) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 828746999200677914) (lf 44535120453701) (lf 44535120453701)) (lf 3326223) (lf 94566053642284)) (node (node (lf 1515687) (lf 6051207670890045292552) (lf 1515687) (lf 1515687)) (node (lf 6107603027) (lf 8191264197013148352568) (lf 6107603027) (lf 6107603027)) (lf 3375437) (lf 963870384271835190)))) (node (node (node (node (lf 1335431) (lf 981886980193992762) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 765686706262507528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9003002017000365523092) (lf 3440987)) (node (node (lf 7527046280383705464964) (lf 1008926171754922074) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930791) (lf 855760899175350284) (lf 34638441930791) (lf 34638441930791)) (lf 6510338129) (lf 954857688331354156)) (node (node (lf 5838659603) (lf 134700107169812) (lf 5838659603) (lf 5838659603)) (node (lf 12819292335) (lf 8191264177221939052564) (lf 12819292335) (lf 12819292335)) (lf 7986798679) (lf 128650914381835)) (node (node (lf 4228128799) (lf 1103490773108179006) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 909835981346619424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227943) (lf 1053936878858616876))) (node (node (node (lf 4630618117) (lf 116556688949320) (lf 4630618117) (lf 4630618117)) (node (lf 95119165653132) (lf 765686706665242632) (lf 95119165653132) (lf 95119165653132)) (lf 135804116066455) (lf 3441003)) (node (node (lf 1695879) (lf 8456700004) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 8191264172823892541452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603336999258325028) (lf 98964099989515)) (node (node (lf 2214764553) (lf 1130504671874973722) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 7453250300183650320406) (lf 13624729795) (lf 13624729795)) (lf 1720444884563509310) (lf 1053928081825792028)) (node (node (lf 2617548835) (lf 138002265931850) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 7453250308979743342630) (lf 112713499443340) (lf 112713499443340)) (lf 3309873) (lf 954862085102796852))) (node (node (node (lf 581639) (lf 981896877006602316) (lf 581639) (lf 581639)) (node (lf 1369121227842879504) (lf 8191264170624869285896) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122610245001371) (lf 3473785)) (node (node (lf 9731940489) (lf 1103475376321282056) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629418) (lf 7453178241490100633620) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1925295) (lf 102262634921995)) (node (node (lf 102814874558611) (lf 1103489671851704356) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 909811792090497050) (lf 1630279) (lf 1630279)) (lf 3227913) (lf 1053928083168247836)) (node (node (lf 10773132750418740527108) (lf 6124985639985762959368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1827023) (lf 909828284765110320) (lf 1827023) (lf 1827023)) (lf 3277119) (lf 8264979114614571089974))) (node (node (node (lf 1269899) (lf 116556286427220) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 5682272791614206427148) (lf 12550824083) (lf 12550824083)) (lf 53332690034775) (lf 954848892238331932)) (node (node (lf 14161240211) (lf 1130484879725854732) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 6789167512429386874900) (lf 12685107373) (lf 12685107373)) (lf 2023603) (lf 117656804900950)) (node (node (lf 1279038238836817932) (lf 1130512369530224682) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1477220814650114056) (lf 882795691481792544) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3490073) (lf 918828890037256236)) (node (node (lf 1351817) (lf 6789077433839769534472) (lf 1351817) (lf 1351817)) (node (lf 14295916739) (lf 8191246189211708604484) (lf 14295916739) (lf 14295916739)) (lf 3539277) (lf 1008906380142968886))))) (node (node (node (node (node (lf 286725) (lf 100064014680118) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 675614716265152520) (lf 58827831877675) (lf 58827831877675)) (lf 14698569875) (lf 3391829)) (node (node (lf 80999653353768227677749252) (lf 116556689244244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869908) (lf 7305586270103599759372) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 123710025195735) (lf 1008892087766876188)) (node (node (lf 5704687637) (lf 1130485979774369812) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 81369229557780) (lf 12685058221) (lf 12685058221)) (lf 1728691) (lf 123154362843232)) (node (node (lf 103914386137229) (lf 138001460478000) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291179273090748661770) (lf 909820588183601184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3440925) (lf 963864886713696300))) (node (node (node (lf 1335443) (lf 1008908579568877626) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 891787497707929608) (lf 26941055131685) (lf 26941055131685)) (lf 12618104422856248672326) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 119855224127578) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104730989123407855638) (lf 7453232280287582666764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101313244) (lf 1008900883859898412)) (node (node (lf 819742003734659206) (lf 137998776008726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752224440) (lf 891795194289324054) (lf 12752224440) (lf 12752224440)) (lf 206716307161144) (lf 774704905868115996)) (node (node (lf 4228112407) (lf 1130525565012131902) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 7453232293481722200100) (lf 1679437) (lf 1679437)) (lf 3244331) (lf 837768494790950964))) (node (node (node (lf 13221568645) (lf 123153356161096) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 7305739390291907379208) (lf 3288719399) (lf 3288719399)) (lf 1835220) (lf 3482023)) (node (node (lf 1187857) (lf 1103463281693196296) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 7231799298206673846292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400238163494748198) (lf 1008906381149601846)) (node (node (lf 1269787) (lf 138000118136864) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 828744800177422358) (lf 55530505183301) (lf 55530505183301)) (lf 3162371) (lf 954848889621086236)) (node (node (lf 11476967587) (lf 5682227753418909384712) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 8191264187117543702566) (lf 5436465227) (lf 5436465227)) (lf 3506485) (lf 981883683269722164))) (node (node (node (lf 1122313) (lf 112158239916108) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 6051198665889813790732) (lf 1466419) (lf 1466419)) (lf 15101305051) (lf 3416479)) (node (node (lf 5570207763) (lf 1103486371437723656) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 882786895388737556) (lf 103916399648939) (lf 103916399648939)) (lf 811091) (lf 9329115208)) (node (node (lf 6862900449933387776138) (lf 1130525563267301412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98530627489893313900199942) (lf 7453232287984164061210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3293453) (lf 810742499382820908)) (node (node (lf 10846928735012479320070) (lf 7231790284410349322248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750363153) (lf 7453340390867895566392) (lf 53331750363153) (lf 53331750363153)) (lf 3227975) (lf 8265060179407863906358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886979388538938) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 7010456377123196321800) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1531270608053633044) (lf 3539285)) (node (node (lf 112709673787525) (lf 1008923972731666518) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 6125012663782550487052) (lf 99517816152213) (lf 99517816152213)) (lf 122610245099727) (lf 85770967646236)) (node (node (lf 954848892909928580) (lf 1103475377126588436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 828743700665794580) (lf 69823216705591) (lf 69823216705591)) (lf 8523817079) (lf 123154363039840)) (node (node (lf 990895282651873428) (lf 138002265882672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 113813212455107) (lf 909828284765110304) (lf 113813212455107) (lf 113813212455107)) (lf 3178785) (lf 8634085127377715462188))) (node (node (node (lf 1089541) (lf 1053944575440011322) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 6272631650169745866760) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14967038151) (lf 3457381)) (node (node (lf 1433745) (lf 123153758863456) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 7231952416195958210572) (lf 101717107859607) (lf 101717107859607)) (lf 7181492323) (lf 94566456066059)) (node (node (lf 7896026205551422750854) (lf 1130514567211335702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 738672805482364950) (lf 1597507) (lf 1597507)) (lf 2056413) (lf 810733701544968220)) (node (node (lf 14966579355) (lf 138001863278660) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920104460) (lf 909817289648767012) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3457325) (lf 98962757976116))) (node (node (node (lf 11074183301) (lf 8053899336) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 7453340364479616499720) (lf 4228243495) (lf 4228243495)) (lf 50033349713947) (lf 3473779)) (node (node (lf 5435957261) (lf 1130488177992351752) (lf 5435957261) (lf 5435957261)) (node (lf 8120639543) (lf 8191029990041315360788) (lf 8120639543) (lf 8120639543)) (lf 199018786078762) (lf 100064887242806)) (node (node (lf 50031738707987) (lf 134703730999328) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289221) (lf 882787995705966614) (lf 117111747289221) (lf 117111747289221)) (lf 3252619) (lf 981870488727535644)) (node (node (lf 12013887651) (lf 630578717843881992) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 7453340383171314171946) (lf 6375989323) (lf 6375989323)) (lf 3359035) (lf 98964503035956))) (node (node (node (lf 79174032212100) (lf 1053954471044661324) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 6789068428839538032652) (lf 3959873587) (lf 3959873587)) (lf 15101305045) (lf 3178881)) (node (node (lf 10134659219) (lf 1130512367248523272) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 6272631656766815633428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2023669) (lf 112159515197516)) (node (node (lf 8043618172539877081226) (lf 1130512369261789222) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117661100425350) (lf 7231952423892539605018) (lf 117661100425350) (lf 117661100425350)) (lf 3244303) (lf 837764096744439852)) (node (node (lf 12416508069) (lf 8191020976244990836744) (lf 12416508069) (lf 12416508069)) (node (lf 12396644407632502259728) (lf 7453376419664914595896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195211) (lf 954863185017077814)))) (node (node (node (node (lf 1335429) (lf 8043744288718243676218) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 693629114774667272) (lf 102816082649251) (lf 102816082649251)) (lf 14832804037) (lf 3490135)) (node (node (lf 112711552966797) (lf 1053959968602800214) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 7453178237092054122508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1008928926440472734) (lf 810742500255236140)) (node (node (lf 954862087519248516) (lf 1103489670777962516) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325111) (lf 7453376399873705295892) (lf 12819325111) (lf 12819325111)) (lf 8523800679) (lf 9329115236)) (node (node (lf 1302559) (lf 1130512370469748792) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 891820483057057824) (lf 129207314784459) (lf 129207314784459)) (lf 3227941) (lf 94566456524844))) (node (node (node (lf 4630585349) (lf 112158239719496) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 6272640657369000624136) (lf 103915460059277) (lf 103915460059277)) (lf 16577650839) (lf 3408231)) (node (node (lf 1695883) (lf 8053899364) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 7231979437793722482700) (lf 105015642742935) (lf 105015642742935)) (lf 55531981545509) (lf 1008905281637974068)) (node (node (lf 2214780937) (lf 1130494776270176282) (lf 2214780937) (lf 2214780937)) (node (lf 13624713411) (lf 7453232285785140805654) (lf 13624713411) (lf 13624713411)) (lf 1810621) (lf 819740902544556060)) (node (node (lf 6509830173) (lf 134703462613062) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849485) (lf 855774094523088932) (lf 121509793849485) (lf 121509793849485)) (lf 3211569) (lf 918833288083767348))) (node (node (node (lf 73735) (lf 954875279242330188) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 7453376393276635529224) (lf 12819226791) (lf 12819226791)) (lf 1558295504352788506) (lf 3375481)) (node (node (lf 3288604689) (lf 1130493675550572552) (lf 3288604689) (lf 3288604689)) (node (lf 1515701) (lf 6789095454835348815892) (lf 1515701) (lf 1515701)) (lf 15772246187) (lf 963872584167505978)) (node (node (lf 85232590957989897410068490) (lf 1130494776941264932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 116561454579844) (lf 84665616826394) (lf 116561454579844) (lf 116561454579844)) (lf 3514795) (lf 85770363502620)) (node (node (lf 29140078338083) (lf 5682263782215928414216) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695947) (lf 8191264189316566958122) (lf 1695947) (lf 1695947)) (lf 3506491) (lf 1053941277307781172))) (node (node (node (lf 352267) (lf 981901275053113428) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 7453151215494289850380) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 810733704162213916)) (node (node (lf 10403111059) (lf 137997836746760) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 7453232284685629177876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056439) (lf 981902375571374166)) (node (node (lf 15944730714125) (lf 138000118186026) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 7453340374375221149722) (lf 40136939708425) (lf 40136939708425)) (lf 3227927) (lf 94566456295468)) (node (node (lf 1368201) (lf 6124994647185017716744) (lf 1368201) (lf 1368201)) (node (lf 6107619411) (lf 7453376422963449479230) (lf 6107619411) (lf 6107619411)) (lf 3440973) (lf 981884782378696758)))) (node (node (node (node (lf 1597575) (lf 8634058113476532584506) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810634) (lf 74770012176392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1761367) (lf 3473755)) (node (node (lf 7527046286980976582794) (lf 119854821310554) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638441930775) (lf 891789696731185164) (lf 34638441930775) (lf 34638441930775)) (lf 53332689952801) (lf 963864887317676076)) (node (node (lf 3691241495) (lf 1103503964429336596) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 6051225692985136201750) (lf 12819292319) (lf 12819292319)) (lf 7986798647) (lf 128652189565034)) (node (node (lf 6375612447) (lf 1130512370872401982) (lf 6375612447) (lf 6375612447)) (node (lf 8634004080183119200394) (lf 108857020432416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3260711) (lf 1053936879261270060))) (node (node (node (lf 2483200005) (lf 117655797940296) (lf 2483200005) (lf 2483200005)) (node (lf 103365704237196) (lf 7453250292487068925960) (lf 103365704237196) (lf 103365704237196)) (lf 9076798001593970114710) (lf 3457387)) (node (node (lf 1433759) (lf 128650914381926) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 5682272796012252938260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603336999258325028) (lf 98965375615028)) (node (node (lf 3825475605) (lf 1130511268944838682) (lf 3825475605) (lf 3825475605)) (node (lf 15235342531) (lf 909809593067372566) (lf 15235342531) (lf 15235342531)) (lf 1040505) (lf 85769960620060)) (node (node (lf 2885984291) (lf 1130525565817438282) (lf 2885984291) (lf 2885984291)) (node (lf 120960038027404) (lf 909818389160394790) (lf 120960038027404) (lf 120960038027404)) (lf 3375413) (lf 954862085505450036))) (node (node (node (lf 1122439) (lf 1008918473428697164) (lf 1122439) (lf 1122439)) (node (lf 1369121227842879504) (lf 999873890375827464) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9224371956933029675210) (lf 3506553)) (node (node (lf 9731932296) (lf 134699301601288) (lf 9731932296) (lf 9731932296)) (node (lf 1414164371814629402) (lf 693635711844433940) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15705161902) (lf 102263910498362)) (node (node (lf 120409073885339) (lf 1103490771363348516) (lf 120409073885339) (lf 120409073885339)) (node (lf 47833655337027) (lf 6272631660065350516762) (lf 47833655337027) (lf 47833655337027)) (lf 3293449) (lf 85770363666460)) (node (node (lf 11611185315) (lf 6272559592575707807752) (lf 11611185315) (lf 11611185315)) (node (lf 44535523156041) (lf 101160438923312) (lf 44535523156041) (lf 44535523156041)) (lf 3309887) (lf 837769594302578742))) (node (node (node (lf 1400971) (lf 116556689080404) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 6051207673089068548108) (lf 1482805) (lf 1482805)) (lf 69825498701915) (lf 963856091224653852)) (node (node (lf 7748434236364146507923) (lf 1103475376589717516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 7453250299084138692628) (lf 12685107357) (lf 12685107357)) (lf 2056403) (lf 119854821228555)) (node (node (lf 1279039888305586188) (lf 1103492970789290026) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1663051) (lf 891802890870751264) (lf 1663051) (lf 1663051)) (lf 3195163) (lf 918828890439909420)) (node (node (lf 1515657) (lf 7010438362724686807048) (lf 1515657) (lf 1515657)) (node (lf 14295916691) (lf 909834882237677636) (lf 14295916691) (lf 14295916691)) (lf 3178833) (lf 1008906380545622070))))) (node (node (node (node (node (lf 548869) (lf 1053942376416755766) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 693629111553441800) (lf 58827831894059) (lf 58827831894059)) (lf 1744981) (lf 3424597)) (node (node (lf 81000833945388945089052676) (lf 8634058128869695373398) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363446580124630417428) (lf 7453160222693544607756) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 123710025195727) (lf 85771235917852)) (node (node (lf 46732801187861) (lf 134700106776596) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 7231952420594004721684) (lf 12685058205) (lf 12685058205)) (lf 9224480056518695862450) (lf 123154362990688)) (node (node (lf 121506572181645) (lf 134703462531120) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385855918090) (lf 111055640854560) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3473693) (lf 981879284820557868))) (node (node (node (lf 1597587) (lf 102262635266106) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 909801896485847048) (lf 26941055131661) (lf 26941055131661)) (lf 12618104422856248672278) (lf 3375461)) (node (node (lf 1187979) (lf 123153356193888) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 6789167508031340363788) (lf 101717107957911) (lf 101717107957911)) (lf 1859683) (lf 94567060668460)) (node (node (lf 963857191810515078) (lf 1130507970141470742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1556668) (lf 909809593067241494) (lf 1556668) (lf 1556668)) (lf 2056427) (lf 774704906270769180)) (node (node (lf 6375596055) (lf 1103490773510832196) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 8191102056431446442020) (lf 44535388921925) (lf 44535388921925)) (lf 3260715) (lf 837768495193604148))) (node (node (node (lf 10000375941) (lf 123153758814280) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 7453313342881852227592) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3359091)) (node (node (lf 1140957193) (lf 1130484879457419272) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 7305586274501646270484) (lf 1515577) (lf 1515577)) (lf 1925227) (lf 1053942377691824182)) (node (node (lf 50031738724379) (lf 16844718112) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 7453340372176197894166) (lf 55531042054213) (lf 55531042054213)) (lf 3187075) (lf 954848890963263516)) (node (node (lf 12013838499) (lf 630578716770140168) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 828755793683021866) (lf 5436465223) (lf 5436465223)) (lf 3522869) (lf 1008905280631341108))) (node (node (node (lf 4899020805) (lf 112158642569292) (lf 4899020805) (lf 4899020805)) (node (lf 3691421747) (lf 6124985642184786214924) (lf 3691421747) (lf 3691421747)) (lf 14832853205) (lf 3359103)) (node (node (lf 1812127763) (lf 1103489669972656136) (lf 1812127763) (lf 1812127763)) (node (lf 103916399583387) (lf 891794094777696276) (lf 103916399583387) (lf 103916399583387)) (lf 811059) (lf 9060728904)) (node (node (lf 8043492070650799079562) (lf 1130496976098770982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 7453250302382673575962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3326221) (lf 7896026213243641315372)) (node (node (lf 10847144907794593103878) (lf 7305577260705321746440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553310987325458780586000) (lf 7305793459875714990136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293511) (lf 918834387595395126)))) (node (node (node (node (lf 1106053) (lf 102262635036730) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 7231817306008113594376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 186922681532436) (lf 3359063)) (node (node (lf 95118293082253) (lf 117655798054998) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447573) (lf 6272586616372495335436) (lf 103916265447573) (lf 103916265447573)) (lf 1008928926708973774) (lf 85769960259595)) (node (node (lf 954862087519248530) (lf 1130496974890811412) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11732412989545260630046) (lf 7453340371076686266388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8121147495) (lf 123154631475296)) (node (node (lf 990895282651873420) (lf 16442327088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 120410416455883) (lf 101160438923296) (lf 120410416455883) (lf 120410416455883)) (lf 3211553) (lf 1008900882584829996))) (node (node (node (lf 872488965) (lf 1053944575842664506) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 738665108900970504) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 16577716439) (lf 3506533)) (node (node (lf 1695889) (lf 1053965466160939104) (lf 1695889) (lf 1695889)) (node (lf 135802102669463) (lf 7305739392490930634764) (lf 135802102669463) (lf 135802102669463)) (lf 15772442819) (lf 94567329153068)) (node (node (lf 2214780949) (lf 134700241387542) (lf 2214780949) (lf 2214780949)) (node (lf 4765294659) (lf 6789140491931134230550) (lf 4765294659) (lf 4765294659)) (lf 2056381) (lf 810733702887145500)) (node (node (lf 12819095703) (lf 1130525565414785092) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 7305739405685070168100) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3506477) (lf 98964100153396))) (node (node (node (lf 13221666949) (lf 8456552520) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 855758701360300040) (lf 11745452199) (lf 11745452199)) (lf 1558297154224275530) (lf 3506547)) (node (node (lf 2214731785) (lf 134699301470216) (lf 2214731785) (lf 2214731785)) (node (lf 8120639541) (lf 6051225691885624573972) (lf 8120639541) (lf 8120639541)) (lf 1630361895557480490) (lf 100064618856502)) (node (node (lf 85231410240267290920763402) (lf 138002265882656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 116561924366530) (lf 891795194960723990) (lf 116561924366530) (lf 116561924366530)) (lf 3318163) (lf 1008892086491807772)) (node (node (lf 15235113123) (lf 6789032397843495747592) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 7453367404769078444074) (lf 6375989319) (lf 6375989319)) (lf 3391803) (lf 98964100399156))) (node (node (node (lf 1138699) (lf 1053954471447314508) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 7010429357724455305228) (lf 12282405043) (lf 12282405043)) (lf 15101305037) (lf 9060286475)) (node (node (lf 10403094675) (lf 1103492968507588616) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 738671705970737172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2007267) (lf 116557293224020)) (node (node (lf 1286173) (lf 1130514568285077542) (lf 1286173) (lf 1286173)) (node (lf 117661570228358) (lf 7305739400187512029210) (lf 117661570228358) (lf 117661570228358)) (lf 3260687) (lf 837764097147093036)) (node (node (lf 1368229) (lf 5682272789415183171592) (lf 1368229) (lf 1368229)) (node (lf 1728595) (lf 891813886658396216) (lf 1728595) (lf 1728595)) (lf 3244363) (lf 8265105215404137693238)))) (node (node (node (node (lf 1597573) (lf 963872582892437562) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 738665108095631368) (lf 129205167022243) (lf 129205167022243)) (lf 14832803989) (lf 3359067)) (node (node (lf 6346382602072256233604) (lf 117656200872022) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 765688905285763084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1004422578034032798) (lf 819749699509993516)) (node (node (lf 1237015) (lf 1103490770289606676) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 891794095449096212) (lf 12819325103) (lf 12819325103)) (lf 8523800663) (lf 8456536075)) (node (node (lf 2214846491) (lf 1130525564609478712) (lf 2214846491) (lf 2214846491)) (node (lf 129207314800843) (lf 909834881834975264) (lf 129207314800843) (lf 129207314800843)) (lf 3162407) (lf 94566053888044))) (node (node (node (lf 1409392645) (lf 112158642372680) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 7231871349203642138632) (lf 103915460010125) (lf 103915460010125)) (lf 122609976533143) (lf 3359083)) (node (node (lf 1302663) (lf 128650914381924) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 7453340366678639755276) (lf 135802505322663) (lf 135802505322663)) (lf 195719848542276) (lf 98965375451188)) (node (node (lf 3825475607) (lf 1130496975293464602) (lf 3825475607) (lf 3825475607)) (node (lf 14161584323) (lf 765694403246637078) (lf 14161584323) (lf 14161584323)) (lf 137455329837244) (lf 837755300651417628)) (node (node (lf 10625756950164884652048) (lf 138001997496390) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 121509793800333) (lf 882795692287361060) (lf 121509793800333) (lf 121509793800333)) (lf 3244337) (lf 918833288486420532))) (node (node (node (lf 188423) (lf 954875279644983372) (lf 188423) (lf 188423)) (node (lf 1433767) (lf 8191246156226359771144) (lf 1433767) (lf 1433767)) (lf 121510733373595) (lf 3408249)) (node (node (lf 5436088337) (lf 1103473177297993736) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 7010456383720266088468) (lf 1531963) (lf 1531963)) (lf 1126029114627145898) (lf 981886982677020730)) (node (node (lf 102815008792731) (lf 137999715532836) (lf 102815008792731) (lf 102815008792731)) (node (lf 954875284410613892) (lf 828746997589868570) (lf 954875284410613892) (lf 954875284410613892)) (lf 3383707) (lf 85769960865820)) (node (node (lf 29140078338053) (lf 666607513789169672) (lf 29140078338053) (lf 29140078338053)) (node (lf 14966972615) (lf 882806686598234160) (lf 14966972615) (lf 14966972615)) (lf 3522875) (lf 98964503199796))) (node (node (node (lf 614411) (lf 1008922872817385556) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 666609716033650700) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 819740903416971292)) (node (node (lf 12013723795) (lf 1130525561388253192) (lf 12013723795) (lf 12013723795)) (node (lf 1548475) (lf 747678907372978196) (lf 1548475) (lf 1548475)) (lf 2023651) (lf 117656804851798)) (node (node (lf 18143888187405) (lf 1130504672948715562) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 7453376403172240179226) (lf 44535120453641) (lf 44535120453641)) (lf 3277079) (lf 7822338316140471222316)) (node (node (lf 12416491657) (lf 6272568599774962565128) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 8191264200311683235902) (lf 14430150867) (lf 14430150867)) (lf 3457357) (lf 981884782781349942)))) (node (node (node (node (lf 1204363) (lf 981886981401952314) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 828737101985218568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 47834326425623) (lf 3490139)) (node (node (lf 7527046286980775231620) (lf 119855223963738) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 909804095509102604) (lf 31339772698647) (lf 31339772698647)) (lf 6510338081) (lf 963864887586111532)) (node (node (lf 5838921751) (lf 137998775877654) (lf 5838921751) (lf 5838921751)) (node (lf 860289795624386718) (lf 7453178242589612261398) (lf 860289795624386718) (lf 860289795624386718)) (lf 7986667575) (lf 128652189614186)) (node (node (lf 2080595991) (lf 1103492972131467326) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478226456714) (lf 111056043720736) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3309863) (lf 94566456688684))) (node (node (node (lf 9463472261) (lf 117656200593480) (lf 9463472261) (lf 9463472261)) (node (lf 103365704188044) (lf 828737101985349640) (lf 103365704188044) (lf 103365704188044)) (lf 15101255893) (lf 3506539)) (node (node (lf 1695903) (lf 8456700006) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 675621310113693716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 195719848296484) (lf 98965107228724)) (node (node (lf 3825377289) (lf 1130512368456482842) (lf 3825377289) (lf 3825377289)) (node (lf 15235375299) (lf 7231952421693516349462) (lf 15235375299) (lf 15235375299)) (lf 1040481) (lf 85770363273244)) (node (node (lf 2886000675) (lf 138003608223824) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 7453313359374526644262) (lf 990904631520952460) (lf 990904631520952460)) (lf 3391797) (lf 963869284357554228))) (node (node (node (lf 1237127) (lf 8634085144969901506636) (lf 1237127) (lf 1237127)) (node (lf 1369121227842879504) (lf 5534689831825006821388) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9224371956933029675162) (lf 3539321)) (node (node (lf 1204243) (lf 137997836484616) (lf 1204243) (lf 1204243)) (node (lf 1414164371814563866) (lf 765693303332274196) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 974947) (lf 102263037575179)) (node (node (lf 120407194820755) (lf 1130514568150859812) (lf 120407194820755) (lf 120407194820755)) (node (lf 56629748359235) (lf 738675004505620506) (lf 56629748359235) (lf 56629748359235)) (lf 3178765) (lf 7527082324569524437036)) (node (node (lf 810742502000967812) (lf 666607514862911496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53331750412361) (lf 909831583300042800) (lf 53331750412361) (lf 53331750412361)) (lf 3350935) (lf 837769594705231926))) (node (node (node (lf 1663115) (lf 116556286443604) (lf 1663115) (lf 1663115)) (node (lf 31339638579237) (lf 6272568601973985820684) (lf 31339638579237) (lf 31339638579237)) (lf 69825498701911) (lf 963856091493089308)) (node (node (lf 1220629) (lf 1130507969470382092) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 765693305882492948) (lf 1548469) (lf 1548469)) (lf 2056371) (lf 119856096542810)) (node (node (lf 86322065875085) (lf 1130514568553513002) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 909817289648668704) (lf 50033081294923) (lf 50033081294923)) (lf 3277083) (lf 954857687056285740)) (node (node (lf 101166211170440) (lf 7231799291609604079624) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698602707) (lf 999906875724660804) (lf 14698602707) (lf 14698602707)) (lf 3211601) (lf 100063612010550))))) (node (node (node (node (node (lf 286739) (lf 1053942376819408950) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 6125012661583527231496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 186922681647172) (lf 3473749)) (node (node (lf 81000834017446539126980612) (lf 981902374564741206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387137825643986964) (lf 693631310576697356) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025195679) (lf 1053928084040663068)) (node (node (lf 117110136348821) (lf 137998641659924) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 7305739396888977145876) (lf 12684992669) (lf 12684992669)) (lf 2007253) (lf 123153356161035)) (node (node (lf 846763051944411276) (lf 138001997414448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291233316286277107722) (lf 882806686598234144) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3490077) (lf 981879285223211052))) (node (node (node (lf 1597603) (lf 102263037919290) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 74772159660040) (lf 24741897609229) (lf 24741897609229)) (lf 14967038163) (lf 3391845)) (node (node (lf 1187975) (lf 123153758847072) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 7453250294686092181516) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 94566053412875)) (node (node (lf 963870385950048390) (lf 1130512368188047382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1556664) (lf 82468741054486) (lf 1556664) (lf 1556664)) (lf 2056411) (lf 6715425576528734748700)) (node (node (lf 10671579287) (lf 1130512371275055172) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 6789167521225479897124) (lf 44535388921869) (lf 44535388921869)) (lf 3309867) (lf 918833285130944564))) (node (node (node (lf 11074117765) (lf 8053882952) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 828737103596027912) (lf 3154468903) (lf 3154468903)) (lf 52232909905947) (lf 3391859)) (node (node (lf 2214731789) (lf 1103464381204840456) (lf 2214731789) (lf 2214731789)) (node (lf 3825655861) (lf 7453160227091591118868) (lf 3825655861) (lf 3825655861)) (lf 58830516477995) (lf 100064618807350)) (node (node (lf 50029859659795) (lf 138001460477984) (lf 50029859659795) (lf 50029859659795)) (node (lf 55531042086981) (lf 7305793441184017317910) (lf 55531042086981) (lf 55531042086981)) (lf 3195139) (lf 954848891365916700)) (node (node (lf 15235063971) (lf 6051162634893771505672) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 909820588183650346) (lf 6376005711) (lf 6376005711)) (lf 3359031) (lf 1008905281033994292))) (node (node (node (lf 9740205138888510980100) (lf 112158239932492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 6272559594774731063308) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3383707)) (node (node (lf 3422773267) (lf 1130511267736879112) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276699) (lf 909808493555613716) (lf 105015911276699) (lf 105015911276699)) (lf 679987) (lf 112158239719435)) (node (node (lf 8043618172539944263818) (lf 137999849750566) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 963883583311200390) (lf 8191120065332397817882) (lf 963883583311200390) (lf 963883583311200390)) (lf 3162383) (lf 819749698234925100)) (node (node (lf 12282290339) (lf 7453151213295266594824) (lf 12282290339) (lf 12282290339)) (node (lf 12396576851988690042896) (lf 7453367412465659838520) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3342663) (lf 918834387998048310)))) (node (node (node (node (lf 1138821) (lf 102263037689914) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 7305604282303086018568) (lf 102815948431523) (lf 102815948431523)) (lf 14295916741) (lf 3408215)) (node (node (lf 112710479126669) (lf 117655798071382) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 6789095450437302304780) (lf 101716973625493) (lf 101716973625493)) (lf 1008928926708973726) (lf 85771236081692)) (node (node (lf 954862087049461892) (lf 134700106907668) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11732696719070832541726) (lf 7305793440084505690132) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 8121147479) (lf 9060679780)) (node (node (lf 8117414155484147122316) (lf 16844980272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410282221763) (lf 891817184522125344) (lf 120410282221763) (lf 120410282221763)) (lf 3277089) (lf 1008900882987483180))) (node (node (node (lf 1409359877) (lf 102263038083130) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 6789140484234552836104) (lf 103915460059301) (lf 103915460059301)) (lf 14967038103) (lf 3539301)) (node (node (lf 1302667) (lf 1053965466563592288) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 7453313345080875483148) (lf 105015642841255) (lf 105015642841255)) (lf 15772442787) (lf 837768496066019380)) (node (node (lf 1543675913) (lf 137998776270870) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 7453223278585886048278) (lf 5033746499) (lf 5033746499)) (lf 2007261) (lf 810733703289798684)) (node (node (lf 14966579351) (lf 1103492972668338246) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920055308) (lf 828752496758816804) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3522861) (lf 98964502806580))) (node (node (node (lf 13221798021) (lf 128650914381896) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 7453367386077380771848) (lf 12819226795) (lf 12819226795)) (lf 1558297154224275482) (lf 3539315)) (node (node (lf 3288473609) (lf 137997836353544) (lf 3288473609) (lf 3288473609)) (node (lf 12416639157) (lf 6272586620770541846548) (lf 12416639157) (lf 12416639157)) (lf 15772442827) (lf 100064887291958)) (node (node (lf 85232590831888008332066826) (lf 16442327072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 738675003700281370) (lf 954875284410613892) (lf 954875284410613892)) (lf 3416479) (lf 1008892086894460956)) (node (node (lf 8338730055520019054755) (lf 7453115184498247565320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 7453376411968333201450) (lf 13893198023) (lf 13893198023)) (lf 3440955) (lf 98964503052340))) (node (node (node (lf 106507) (lf 112158642733132) (lf 106507) (lf 106507)) (node (lf 12550840499) (lf 7231790286609372577804) (lf 12550840499) (lf 12550840499)) (lf 15101304989) (lf 123154362793995)) (node (node (lf 12013707411) (lf 1130514566271811592) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 6789140490831622602772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2007251) (lf 116556286296075)) (node (node (lf 18143888236565) (lf 137999850012710) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583311200390) (lf 7453313352777456877594) (lf 963883583311200390) (lf 963883583311200390)) (lf 3293455) (lf 954857684640268332)) (node (node (lf 12416508041) (lf 675614713043927048) (lf 12416508041) (lf 12416508041)) (node (lf 5839167571) (lf 909828285167910968) (lf 5839167571) (lf 5839167571)) (lf 3342667) (lf 963870383869182006)))) (node (node (node (node (lf 1204359) (lf 8265123232001670463546) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 747672307484590088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14295802005) (lf 3391835)) (node (node (lf 7526974222789667537028) (lf 1008926171352268890) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 828739301008474124) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 837764098019508268)) (node (node (lf 3691175955) (lf 1103492969312894996) (lf 3691175955) (lf 3691175955)) (node (lf 12819325087) (lf 909808493958610964) (lf 12819325087) (lf 12819325087)) (lf 8523800631) (lf 9329115238)) (node (node (lf 2214846487) (lf 1130511271360757822) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 107757508788256) (lf 129207314768067) (lf 129207314768067)) (lf 3211559) (lf 94566456541228))) (node (node (node (lf 2483134469) (lf 116556286296136) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237220) (lf 7453232278088559411208) (lf 103365704237220) (lf 103365704237220)) (lf 135804653068439) (lf 3391851)) (node (node (lf 1433735) (lf 128651317035108) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 7453376395475658784780) (lf 135802505322647) (lf 135802505322647)) (lf 195719848542244) (lf 98965107179572)) (node (node (lf 3825393673) (lf 137999044444186) (lf 3825393673) (lf 3825393673)) (node (lf 15235326147) (lf 6789167513528898502678) (lf 15235326147) (lf 15235326147)) (lf 8523604031) (lf 837755301054070812)) (node (node (lf 1335331) (lf 1130525565549002822) (lf 1335331) (lf 1335331)) (node (lf 120960038027460) (lf 6789167522324991524902) (lf 120960038027460) (lf 120960038027460)) (lf 3260721) (lf 954862083760619572))) (node (node (node (lf 319495) (lf 963882478497087564) (lf 319495) (lf 319495)) (node (lf 1564847) (lf 909801896888844296) (lf 1564847) (lf 1564847)) (lf 122610245066907) (lf 3449251)) (node (node (lf 5436219409) (lf 1130494775062216712) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 7305604288900155785236) (lf 34638576050203) (lf 34638576050203)) (lf 1925327) (lf 1008908580441292858)) (node (node (lf 120407194837147) (lf 1130507971080994852) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561924366468) (lf 855768595756744730) (lf 116561924366468) (lf 116561924366468)) (lf 3178761) (lf 1053928082765594652)) (node (node (lf 55528894341157) (lf 6051198663690790535176) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695943) (lf 891813885987192880) (lf 1695943) (lf 1695943)) (lf 3211583) (lf 8043618185729653817398))) (node (node (node (lf 1155211) (lf 1008922873220038740) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 8191020978444014092300) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 837755301926486044)) (node (node (lf 14161207443) (lf 1103463281961631756) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 765693303735009300) (lf 12685107381) (lf 12685107381)) (lf 2023635) (lf 117657073287254)) (node (node (lf 1279039888305635348) (lf 1130507971483648042) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120437257) (lf 8191264180520473935898) (lf 44535120437257) (lf 44535120437257)) (lf 3326231) (lf 8265060173910305767468)) (node (node (lf 1515685) (lf 675614714117668872) (lf 1515685) (lf 1515685)) (node (lf 14698586323) (lf 7453376426261984362564) (lf 14698586323) (lf 14698586323)) (lf 3490125) (lf 8634085132875273601078)))) (node (node (node (node (lf 1335435) (lf 981886981804605498) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 855758700152094728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 52232641372183) (lf 3539291)) (node (node (lf 253969) (lf 119854821326938) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 7453223273088327909388) (lf 34638307581975) (lf 34638307581975)) (lf 6510223393) (lf 981879286095626284)) (node (node (lf 84023517546408279781031942) (lf 1130494776001740822) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819341497) (lf 765694402843901974) (lf 12819341497) (lf 12819341497)) (lf 16577650871) (lf 8456699915)) (node (node (lf 4228112411) (lf 1130514569895690302) (lf 4228112411) (lf 4228112411)) (node (lf 8634058123378647646346) (lf 999910174259494944) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3326247) (lf 819754096281436212))) (node (node (node (lf 10000343173) (lf 119854821228616) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 909801896485978120) (lf 1433647) (lf 1433647)) (lf 1753300) (lf 3539307)) (node (node (lf 1695919) (lf 128651317149802) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 6272568606372032331796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1612353544697692230) (lf 98964502642699)) (node (node (lf 3825475593) (lf 1130514567479771162) (lf 3825475593) (lf 3825475593)) (node (lf 1613893) (lf 7305739397988488773654) (lf 1613893) (lf 1613893)) (lf 991329) (lf 918820093944234012)) (node (node (lf 3422871587) (lf 5460866824533992112136) (lf 3422871587) (lf 3422871587)) (node (lf 120960037978252) (lf 7453340380972290916390) (lf 120960037978252) (lf 120960037978252)) (lf 3424565) (lf 963869284760207412))) (node (node (node (lf 1368199) (lf 1008918474770874444) (lf 1368199) (lf 1368199)) (node (lf 167129056133136) (lf 5682263784414951669772) (lf 167129056133136) (lf 167129056133136)) (lf 9224371956933029609626) (lf 3187075)) (node (node (lf 1543675923) (lf 1103483072902791176) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 828743699054985236) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 974931) (lf 102263910547514)) (node (node (lf 120409073901723) (lf 134701180911652) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630151028807) (lf 6789140494130157486106) (lf 56630151028807) (lf 56630151028807)) (lf 3195149) (lf 810742497637990444)) (node (node (lf 1368103) (lf 6789068426640514777096) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 909835981346619440) (lf 53331750395977) (lf 53331750395977)) (lf 3547567) (lf 100063611781174))) (node (node (node (lf 1155085) (lf 1053958869091172436) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 675616913140924428) (lf 31339638464533) (lf 31339638464533)) (lf 69825498701903) (lf 981870490002604060)) (node (node (lf 3557007381) (lf 1103490769752735756) (lf 3557007381) (lf 3557007381)) (node (lf 1548461) (lf 828743699055116308) (lf 1548461) (lf 1548461)) (lf 1859795) (lf 119856096591962)) (node (node (lf 103914386186389) (lf 138000118448170) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979623499) (lf 909818389160312864) (lf 58829979623499) (lf 58829979623499)) (lf 3293467) (lf 954857687458938924)) (node (node (lf 1400875) (lf 7305586267904576503816) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 999907975236288582) (lf 14430134467) (lf 14430134467)) (lf 3342673) (lf 100064014663734))))))
set_option maxRecDepth 524288 in
private def p22237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c643c91d043603444b68221190e262a4aec44905ae257466c82511aaa355e294807b0a4a094410f80270a4e0f4c1d04d558a4a26c41eb84da92bb0b5c0a483cd089201c429385250a52253403e83d3073a0e841d1802706562574652897f04a2087a652c0710a9703441ba854a92bb1494294823f048a32924a6c0530a4a14a44a6897d1372033403d891d04a2087c1ba896d0386092c4ae8d4d814600c46a645718ae2028a6a9c931089224aa6a8c5270a4a266c4d18c290892267a66cccd9089226026a7c0a31a9b159c32f855700cd352e20b8442921b250c0b7890c9a93014c01580669a8f107c4954d458146159c32f855700a600cc1b98066982f126c60b4d43844609626a0c41f192134fe2b380a29a7b32f4698824512ed327664e89ba98e331c40f24d2b9a56028a69dc6630c8f191c2744d398486097a69bc2d7061934d6215899a9a67090c49b494580c62512698c2490482260a697c0cf04bd34b605e80bb19dd25160668cc7128934ae2b685d98c821762694c1a919f931e600580a318f2151a63ec6210b4d2556292852912aa25cc03d8c7c9a4f01740d7842f0249348e0cf80711a4534960758cdc8bcf17742f34d23861a05342ed86210afd31466288d088abb15740514c1781460fac60b85669a4325cc16b89829a3f01ec48e4d1d8a7e211268ac3f308f2113a103c073040d247629285291a29241e33485cd8cc61732481c6410b4917fe62d80ed18d2241c4818139123915962ff85dd0ac9346e0418d198b4e18842b14d178a761f4a68ac1c9049a087a67dccfb117d319663281b48adf15bc05146038cc6180a689c2670505344613382da997332e46354d0f99ca33f2686c6510b3231aa685c1bd041a168433085b304bd342613382809a0f14ec3e84d058a52095c681c1a90639165616283288a8b31ac2a285949a030b441904cff861233f6296832499f714fc4574cf9807a036467bc05b00d531a60d38c6899eb01fc0c84cf384d60c2c16d4907826604bc4834c15982a232a678c78509021e02672cce518d933be29284da99db0904121896499370f642484c8b80aa26044bc8c9b034a322a675c32f001533a629481ad05520c72673c0d9195d31de0768c7698c702a40578c6299cb095c2928ce119c702f426d4ce18a52333266ec05d035a337266fc52509b60f046334cdd8552048a667c267199d336e0518c790b413366293852512fa30a44bc4cd780f6093c2948525043608846434cd5814616e62dc8c6a99a719442cc4cd18ca21562648c0550146324408f4ccf8502313416d45cb8cce172a666c2d10639332e099894c999302f418e4cc781a6033c4674cc58412330e2d08c9304b5157e330855e99830a5c6354cbf896e31d62748c750c4932f605185670a8b15142d8825e9977011c04a4cb98412165c65bc6610b4132d601e806a8b7316e42cc4ca387aa328a2aec5670cbe1572659c049013132c6064822904b532be03b803d012932b62b580a2995719442f14ca987a21252653c1bd03c9329610f89729947149c64f4ca180ae14a429281e318d606dc4b9824f043d327e21a849498d301e46344c9d985226da64dc0dd01ca31dc49a4c998106325e12c8c958abe324e33085b2992315cc2dcc6510ad515362a685b8991f06740d08930991b01c403989349917107c08f4c898c8215f2643c24300ae319a642c297184b096461281e29907197c2ca4c818cc215ea63fc52d0a52149411d823d00f6093c63ec1c3043d152e1e280590342028c2b3856b0a8a152c2fd85e307ca11e41b14c7b814615ec63cc6610ad131960518c650b15059e03c816698ef06a462d4c758cce1912639c5290a4a31be03d8c6e984301f4610459d8a9a167231bc6630c6d31c62ce80a30a9a15ba634c5290a4e31a2637c24f043531b6296832898d706f40f14c6981e605aa633c259014616c4632c65f0acd318e022809498c314a462fc0a901560c7262ec417021d316e294852718b301e40b54c4d989a172a62bc301186d31560a2817698a70a0c628c6550b7b198c2de4c4f8a320d8421145c78cce171a626c6670b7519261f884088c2f119c29a4615823a0a8a302c64909d1160e2c185818cae18122bcc6150cce16022a7c11d089e185c2a7860f0849154e2a985789897113c16d861d0c46174a624c6010c23199c30a45518c2211342a886188ccb1804306c6670c1915562aa86650a71311e29482ed05de09dc10c4c458506310e2e18c418aa618242044c3f850630f62c185bf8cae16fa61dc2f5064930e60118025096130de23a808f031930d608e842498670c0429a4c31849e085a617c24d043130b62338393076d30ae1f7840685170bb4611807b0386093c10c422f838608bc10b40ef851603bc0844c2980fa0f3c19c83a08523142416982fd0521309e0758108984b165432f85b085e314a417c82f0984714a4178457585fe14d20e3c6410ae907160e281c70a090d9e03083cf06cd30861e883a0983f0f640604c1d88da0eea60dc3c307d1306623683be905b1494294882c982f197c2fd4c1591de112447a448f80c20cc41b4448d891e02f42464c1388ea30461838534981f13ec2778301181b11d429a4c0b84a2086a604c1c9042d189e3318626980f11b429a4c0586fe114a601c6670cc90fee1fc83fb005130060e4824d03d1) (q (ReplayFast.packedGroup 6 0xdd40388053014615ac32885e30ae600241f383eb132a04dc49843eb8bc2351a1f3c991083e248a130c359130225f4490832f1916107c2bb85e706c502ce1e983d9015a02cc1ba814700e2014c23e8d310146159c2b4865f0cc2155c2fd857b1a920fac1f383a304c226ec4d183a705ae24040a8816d012d09862b586510bc60dd40a380530a4e34d44cf832f04c20d8a23ec3d307b2052c68f8375028e01c4029852712ee26044b982450146159c4a6865f0bf60fac130c47d1081052e05f8d2d00a614a41ec814b014206846a2897113220c7414b82610a8a2602130c0bf01661494294821f043606dc1108c2482970f6405f80711a5a014c2948739063a0a5c0a589711322090c05185b912b9052e13081ff0296202e676824712cd052e1308d2d017e14a439c831d052e0f4c0388053014615ac3288599121a17840a5896c8bc301c402980a30ad619442f185690cc217ac2b3865f0bf60dd40a3832f07120d8c20d8cdf04060fac24b881684c314a405f873907a602cc1ba807100a61494405821f0436008c0e1822112ba178412189530062019c2ac86510b6a09822f0c0bf017234b4029898b12aa0cbc01880670aae197c2f083630836107c092892292bb149405f80b30a52202c10d822100a6028c2b586510b32319c486cd2d017e14a418e8297016632844b3480b80a625cc4b2824319791ce61ec80bf01660dd40a380710a4e14a448689a30e72260416b880a921b02fc059837500e2014c292852912ba243410f81c3132e25a44c18957048635324cbc37500e2014c4d680a30ace197c2fd849907d525761e980ad01660dd403880531a62028c2b3865f0bf60fac1f38d350746267c4c183a7074a319c47e895d132d24361e9814700e234b4029897312ee09140518569129a198420d841f0af6243449049b587ae26d24dec3d9137900261b18009065e047c49548178a4e14a440f881708fa204a675c99b12f233ac4db4d45833e06844d14d35828e149c294894d05ae11f440f4cef848e31aa675c2d70a6e207a674c6610bd50e7603e839c993b149c29283c707863272643c1530002019a4a6c0530ad215ac33086510af6178c4a68362921b02e4092819f017e02cc03885250a52008c06e80eb043e054c0a782d7121925360cf814700e20024197815305ae25320a3c945190e051c66ac52519b1051e66a81470a4e34b4643849519fe34d266accd5190e33fc29289a119b3095c26d49b98146159c2b5865f0ca2155c2f189b906c5335629381471a5a321c2488497092a106c67f8ca586ea0f140298cef04ae32941b1832b065e32cc4cf4ccb85660c72659c5270a4a0e8603e83a0994b178432f85fb07d5321e1ec81468a97067c038854a93730014033496387b2258c4d8c25519dd258e2938d2d07b212544d68963085626e44d883c3136926e61e483c5137126b6122824b12cd258e69683d9033e01c40298525014615ac32885e312c626b44d38978935b149c1ec84950836067c0388ca3135625942a58920935714944d3c25109b5258e2938d2d07b2125420d80530a4a2534197836306ea136c128897e8a97039414f8c908297014c63541478a4e14942a5814700fa30a41e983a1136e0ccc4d6803306e626f4038805301a20f14677823f04ae268c0cf8d4e828f152c4dd807100a626f406883c3028e08fc12b89911346067c65e414799de152c4dd89bd01a234b40298529016602b41eb89b7065e0dd44d589a3063a0a5c0a389810296028464782b312e215144c8414b86ea152c4dd80d1029601c402989630786269a4b1c2411321051e6968529063a0a5c4de80d100e2014c292891d043e25c40db81c312c600c403385570cbe150c005814719a926ae2a583d7136e0dd405680b3078603440a5807100a6067c39c89810492269e05185670ad2197c33085fb0b420f9c1d1837f074a0e9c10589ad120225761108cb28e73014c2928529123a087c4b881c3049635344b1454b8a9608fc05f80b10892068403880530a4e149439c8c29073a0e841d1832b066625744c789b51356033c1e68d4492bb0684038805301a20f1c65280a3134e159c1bb89518cbe17ec1f3473980a626e44c580d1078e32f22a5ccef19fe152c22481a100e234b429483c107ae0f4c4d8899f19b226e418e8d5301a20a5c072841f192209044c5454b8892068429284db00e2149429480b307820f4c4dc8c8712f9052e0a5854b126204cc4a8454b92ba01c429385250e7201f41e9839d07420e8c1958ccb047e095c4d0854b1aa1332e39c83d319dd1ce6224814b1996354a0a5c14b02921ce46748d55134533564de8071078633ac66a898099d726f41e1807119ae2642674c0710a4a14a416b898100f624741288d57043e25c44dd81b70386092c4b18031137a014c29280d10786028c2b484db0cc20f5c2a38ceb136d1ce64ae87391aaa354266cc9b9078e356239cc149089225741e68cd900e2149c2928d5900fa0f4c1ce83a107460cac39c823f04ae32944d047398a4a01c40a48449079a356403e852707a60e7429583a106660efc19583a300ba34b4060808f0e7233a44d04739828a0dd465282050e71356669680530a52267c4dc825701a20c7414b82b312da33561238cd499b333646ab89771aab095c674cce918d9336603885250a5225f44cf89b900f6) (ReplayFast.packedGroup 6 0x7d4635829917b101ae2a282450bc607645b280711706034c2be8aa702e2198c0358326830f062429981868cc700ac0208ba904523262035c05d0cc603ac09180a900d5198e5538afb006a2e0c5b2817101a601c464c82290bd707d45d441d9848a01cc0de857d03b22a4c5ac822504bb08242d086610b6609720ecc1bd00e6091416b820d03b217aa323c0c9044a05c400045eb8b4619442cc8057048a17ac635822505322aba2ffc0dd01d611f42ff817102de29ca2ffca9d02e62b9a0ecc1bd03b20894111859383ea2a7a0ecc24500e60b5c10685a10cc216cc2d186510b26097454e80c9000205cc0ec803f15cd000603982d7041a169c310856308fa0004041425d848a09720ecc16d153a05cc57380eb021209ec1478b7d006e07622f7c29918d517ae2d086610b66168c328859900ae0914635829917160976069825c88fb01cc0cf82d708fa05322f1c24517722d8c039819f05ae2dfc069857d154608940b8820b0b4e18842b1857f0bc515f602e857c8bb701cc2ed45dd992616822aecd1b041515162a2855d177e2f745e58b451722177409a8be28bbb2dcc5c880710bc2034c2ee45e1844607d45d845dd837a15ae1218cc48abb15745b48bbb178e2cec038819f05ae092c0de829f0ad608322aec24519f217742ae8b39154e0a7c2f08ba9170604d40fa8bc88bc3032402b81b9045230922aec24500e606f42ae8b1d150a0b5c10685a10cc216cc2f045e3810600040a645e1844a032412d455d853e06f40398057048a157454982251971157614f81bd00e6015c12282d70ab917761228bb916c62a8c03982d7019208942edccc3041515f606c8cb484c32d8c13080d316fd098659980e5033e2ee416b8073048a176c0b6814d0afa19042d2820d03762e8c0fa82611a45176e06c8245195e15cc1108cc28a8b15145258b4502662e422dcc02703b915de2fd83e88a8b151451b856d166515ce0398077041a082c0dd822119762e8a2b6c13316fd15161258545053e2c7459d8a01167201c406782d71a1515162a28a11163a04cc5ac456b8b4219842eb8d3686df01841b745458496015c038854505ae06f42aec20d1a1a168a2a2cb3907d628ea263c225198911f61f3820c87d704cc5c143e7920615f21c2c6210bb509861308b3305362ef2130c29f05322d0210dc5dd0bdd081602a8057123d079666d820c82d701ec60541518446319a0a5c05703c9051e2b680a2814305b40a6409f8aba021a004ccfd02d609840a3809f014233f40048d2d00a614942948933126e052c03d8c73049e087c110831d036e32120a5c009028e027c0508cfd1a5a14a40a58934828f051c1028261028e00244998937048605420a3ccfd028e05ae696852904a60c741538c6c828f251469685270a4a14a410d823f070a01e4634816b0046087c4058146870b002469989328437086c130cd2d0bfd086e0048937127e24cc10d83c31281086e004893f00ea33f469680530a52028c66b856b126a194412b859919820c72102c3d313610546292852718520024696805307a6355c65980250666316c49d8937127a32340198373019e019c2ab865f0ace028c1e28940828f2484099894281cf028c4a885668013251467e800907823352059c3c11355002605980e7001234b42948257063a051c1208151052e01c44b782b3136224bc4da89bd01ca06746a0415181ce051c1208d2d016614a40a5c257063a0a5c0298544828f02cc12b80e7001234b4294831d052e014c292897f00f62474639821f12de08840db8243184902ce0598d1f028e01c40298d3d01cd02ce0598147833e06544a340b3816634c410280e681d307dc19040b381ce0024292852912de25fc4d0824b00f6094410d819f044202ca073c98f0013051c696852709fa13cc292852900120f041e283c3193a26c466a80e91852328c4cf896d01ce258a074c3c519fe266a073c2c312560b5c14f87d6816701c40298c668013002469685290166095c18e80e713620a9c15983d7132604dc49340e781ce3354696852904ae0c7414b807100a60f641eb896b136e090c0d08cd7014616e44bc40e7930e0f5c66a40b38012051c29385290166347c4d883d907ae33aa059c009016634b429380e701d2067c0ce8d451336327c49240e9801202cc073814700e2014c293852501d2266c4b48c291356090c4cf8977014615a433084db0af617ac05880ab18ce0884112822311fa255c0238099012a0e8c0b6838504060542074c0090166091410240e780e2014c1ec83d71a8a25ac4cd824b197902ce0a3807100a6149c29285291306261c0cf8c2907ae26ac4c589b112e634844d6881b103e028c26388190ad2144c33084bf0af618cc0a9866301d2039c32340098012149466c8009136234b429380b3033e351424a84910836125c65240b380120dd40388d2d00a614940a58d310146159c2b4856b0cbe198432885570af6178c2cc80b305ae25a46358067052e001426d8363016e106c08e81291249052e0a58261135a090c4b442618296081603880531979052e4c189731aae258c4cb89908167051c0388053190d00260a580bf1a5a14a41ec80091a8a332c647400987a60f640a58d1f017e0dd41ac81471a5a014c29384f30a4a14a427d80b3063a0a5c15382b308760984004824107ce221410288128013))) (q (ReplayFast.packedGroup 6 0x98454982250412168c669862084c306f41218261041a082416b8225156903be0db8cfd00020a5c15c8cf9036e33f400080ef16ca2f2c51d8071033e2e0c09c8afb052e04cc59c80eb019e090c02b813f1792349c5e982a503c606e40fb8ba8854b16742b783c717a103be0db824319f2015c67e8001052e01cc0de80ef14962dcc5c880cf0266065409c8621168a2c342cb859d196e15bc1048223176203ac022899d00ee33f46938bf5079a2fcc152813f17c50a96075805d055a0a94147810f082214140e2833b005103be0de80730486015c14b86210b2e166c2ce8cb70b1e1764106820905ae08841118a1116b22d8406781390266066456c8311163a15bc07580ef02da06d423f8d2716ed03be075804718c603bc0848125051e147c15d42b997ba2da45e3824905ae06f410682618b46334c0f1420b857213e416041b796c62efc5dc8bbb05ae09240db8aa3044a03242ed41b796c62efc0cf8bb904920b5c67e8001052e01dc1308a370ada2ccc02e8b7f061a04e42eb8af3196e0114075820d041606dc0dd822100522e8c2dc828f0afb04fc5de4261977e2eec2be82608c9f090466245b9802a16e2326c06f1931027e037809e8c87015c6384641807e33da2a5c24b0a950a2e294828a8c53002460a406780a6019a0a6c0710299078e02b81e2810f01bc043420980e608220a7c071029d054e0388152810701bc041438380ea0e0a1b1c05906c50d9602c8364823f015408f438180ea0e021c3c075070d02160378084811301bc044420d80e608321c4c0750711082e039820a8c0b195c30246238cae18a22efc65f1a7d150e32f85428bab177c2ea45c58bbe17122d7c5df0b5d16262ef85888c3b188c30e46138c46184a304c6230c1117de31185f68bd3188c2f445878c46161a31dc6430c7517d632185f48c57190c31545478cce151a31ac6670c6918c633386308b1f19042c7400b8cc2002a2a0c66b0a8113a632784e88c97193427446458c9613a22a3c64509d1002e2a3800a8a87150c005464785ae067c124830c8c43015c67745ff84ae33822f7c07b185d178e03d8c3081df012c077422f80f608ba1ccc07d0731027603b809c813301dc04c42958a120a521cdc07d07350e7e03e839e83d3017c0f4421f80f6087a10bc07b042d086603d82188bc301ec604421d80f60872176c52905d91176293845c89ab149426a445f8a4e117a230c52708c1116e293845a86d301841b4412380ba048a094c05d025104ae02e812a812f01dc04b409580ee025204dc0770135049e02e8126824b017409244198a0e1062149c50905250bce29482f285df14a417742eb8a520baa0b2c07902c9058e03c816282d301e40b4436b80c20daa1b6c06106d90d9e19c83668b57017c60045a7801223d22d0c00911e5166600488ee8aff0024475457b8012239a2b5c00911c115a600488dc8abb002446b45498012234a2a2c009119d097600488c884b7002446241d98012232a051c2350a690286120806b80e63312000c54500022efc5ee8b9116e606545e580710142292c09c8b0d01d6034c4ce805d0246049c0d78bf500d608841118bb1027e15ec5f1406b837a090c02b82090b4219842b480a3079a01aa050cb9117962f7405085e1064d02865b980d3037a01c42b5406b88622fca000c54500d6028412d8b69147e26245dd8bc7155201c40cf824b05ae06f4062820d0b46169c32886210b3215fc0ec8bd9170a05c42a4800116020884113857b1755096e122825b16c62a4c5b28b5900de08940de825c84b70914038855d04b628ec4bd8aa71706033c01681710272326457d822104522ea409f8bc90af70a3c02580eb00ba049c21484330acf07140ee425b80ae067c038824500ba0b5c0de85ff041a048c09385a1035e19842b485b30ace033c05180cf0af6089412d457b95720f342188ab68acf09145128647139d15760388245177228dc5bf8aa305ae033c0b8802d044a1572066c3cd014631c42b385690cbe19842ab854700ce0d7400540a180d615140508b69147e2eec5e38071033e0b5c029824b037a08342d085a70cc218842b4857f170a03340518549160203ac02e8123024e06bc5f083cd08622f7a2a4c07101c205bc0a640a180d615140508b65177228ec038819f00ae2e0c09c854915f515ce25680288a9303ac022824500ba049c09f8bc90a9200c40198ba9179a0a3c62e4549819e10c42178bcf17a60f3405185670cbe155c033837517a111f632185aa814301ac2a2805d0142015c23e8a1116b204e456c80eb0246049c0d78b770332033c0398245197a0f342188b7488fb06f402b8073048a017416b820d0b4219842b485b308fa15cc0758123024e15240678559848a097a2a4c1af033e09145128a5901a6028c1e6843114a511f61228073037a0b5c10685a10cc215a42d186510b3215642a4819f00ae038423e816f144a033c01780a3194e002c03383c106560d741b48b988ae7091403981bd05ae08342d086610b6634bc4f340a180e6091402e8a3716c62dfc067819f05ae04e457980eb0246049c05481af1786178c330857b0b4208342b980070141178e029856901460f342188bc083b3015c2f7418985fe08da035c54500d62da45dd8bc700e20b5c02b824b037a08342d186510b3215f45548b85018e05c400082271756) (q (ReplayFast.packedGroup 6 0x16122b1c46708c1131e024809688ff0e741d0833318310fae237819087cf122c1fe845a87ab069c079816286df0ff4231848308b50cde0b1816701f2116a19ac4af0ae50c362588504858311cc29a42498bce0d8a0f2c07304920b5c0f242b988da0eda152c10f08e60632147c3f10899071e02e81ad0181060e25384ba80d70c5c060403d836201aa01cc32d06c500ae26b80c0800300ac0008b6917b200e451f813f170900e65ec803901862e1409d8641160100e65dd8bc7048e33e45548b8502e200e40fc8baa800300ac0008183007a2f240e38a3b027e2e0a11ac2b906a5071e5e48b6500e2090c02b8b8301a6065409d813515f62ce407581ad024a048c6938431052e2f4c5e783cd0ade16740f181b908fd06160088cf681430adc158850480d7095c60f403d830606f4050802b007a2a4c5b781c7027e33e4508403d80e6060c12180570056000403580d3032a00f4557813502762a1453981ad01d6048c0928d27052e10c455c86210bb22ada01ec06b032a034c03981830486015c015800119f200f409c813f02662c245a081ad01d6048c0928d27052e10c45f886210bb22faa078c331085603361ea836e807b065406980730486015c5228135027628044f381ad01d6048c0928d27052e10c452c86210bb2294a015c001007a00ac5e38b85019a03c451f40cd95522eec1238b69170a05c4063803903ea2eaa01cc227061900ae01e80010306061401580d316ca06f412180cd152500ae0158039027204cc57d8d251671082613382d88073090c0de8039005a08d201cc13914e634940998a848057034c0158aa7147605c40fa8039006e2ea201cc24303ea0a945d4402b858200ac19a833680570b0401581bd01a6090c0968335139e279c1128171061a00e41048a31149e31f414784170ac6043c044802507460d3a19ac3e702e2034c19a43e78b26034c0e8864c866f273c50080351a4a279a160c1bd01a6090c11a89cf0c26164a11ac0d302e208941604185830600f40c28b65152606f4050418580d62e0a0c1cb63066e2ee201ec00119f200f451f8b8501e304e40998b011a4a2cea01eccf9000200f451d80f115f634941f58b3881e304e45c1403d99f200040e38235030a071c0788cf90b32000401e80c3037a0f9c6928133125217ac597858f0442060c147856c87cf065406180a900ae090403983e7027204cc56382a9025210c420d8b13078a0dd44dc43e782722c5a0c2ccf90002071c0c28235942204e456c8d2502662c720c2c1c701e2000401e80d3037a061469281330bd607dc5974185832a034c02b824100e601dc09c8133162e2b1c02e82a9035a04a40c2841b0862177c2b88b130aae179c1ba8067000a0d8a0e3c06b16b103c619b8b62807b01ac19b8001007a071c05580a9015a036452b804501a6065402b824100e632f46928a0101ca06540de8241078e0f1452c8a53046a0a5c3108597190232dc2158209092a124c111844508c61184518814f01e21044147816d022108d618e82d505ea308c1f3826f04f205b408441c780020cdc035803d038e034c47685990c2628c40c18234838f011467b418587822c5c1e38b190362168a01ec0d3032a015c1208073007a02a406c89e714ae05bc0968a01055204a4218842f14a629641e6849b18c900f60de8241038e08241108223007a06120e3c07701a6015c120807318fa175c4f3812d140201740d68650830b28c402385db012900f6069803c823f0a5c648406b866e06f432b80cf00d6193a066c073098d01ae32b80cf066e06f402b824100e600040668ae70cc62e2c692806b164a02ac05480ad033a03945ce85a5052e18842cb859b0b3a320465b81c70ade082408f83c70442088c20d8b9f16fa1254147856d088a06122d2cd25164a03940ce81bd0482163c110822316fa0a3c2b6816d0b4a199c10645a58b4a32240a6866785aa0c72331c073037a03345738057026e2c940d680eb02460494693829708622e7c3108b99034217662ce85d880d700040398241066e06f432b80cf019a01ac573418582da053a035c94b001201ac0c1c183030a14d2035c045019e06f41208095044201aa066c05701c200bc097813d164a2e2c15481ad025210c42178b99173e068406643e7829a0f9c1064235851e011c2b68097022608d4330c4710a69197e2a385ba8caf0cdc0de8657153a028611280c90141195e67c8a248ca3095c06083c107b215bc0d08a588aef177c2bb464f953a0894050464d837a01cc077864f044a2a7a309c1bd0bd70904111806a807b00f406c80730c9e088467385db813211d4180818a8bb30f342b745d7807a33da2d1c2570181163e0de80a08afb184c325433796fe000419b8a370afa04e45798d2502662cca2b6c0450212008c0ee433796fe034c67c8aa302e20cd6112824100e61934001864e861b00dc0dd82c18106346410442b9866e0cd428242618482097a0dbc5c70b7503be1208223037601aa000ccfd00020a5c0db82b901de06dc1308b83061a2f24160813f14750b065538b8316ca05c4160847f83f22ea2186caa717062d940b882c117520c3451d813302722ce457d80eb00960a3c084810f08e60cee180818c861b2a9c5c18b6502e217ac160c243055b032401b82a584521932020c04119ed09860db81bd048603bc67e8001052e) (ReplayFast.packedGroup 6 0x119c1c683e68d9f18ec30d46cb8c6a16ea362c2f5119d19762e2865d0a451b0636080ff02061d0a360c72b02021eda358c52905ea14d2357c3f50a3e1412142c345081a181c305862b0b8a12ec27282848d5b0d14351c4a90969137e26f84e118891a7e23784a28d3b0ff422d881908751a661a184b48d2f0d143eb469587260ef22fbc5f70c591a4e183809304751a1e024809c854712a4150c4b70537205c3174001927a000415186da80031a4c152868705420004354868f047224ac05880af00ee01e437480810d2a0a6c37e46958e261ba405880af00ee008400786b10de20d5418e8721068e0c2c559429b828a29e4547829b063a2a42349c2a1126d1a4607e84088a83177c2a046878d960a86367892b00021a5c29f82a10d061a4429d86b10d0e11ac38646878a7602c403b801f00f2255437580810d0e1a4a191ca8f044e2d7a150c0010d2e1a0c34a8691000224ac05880af00fa0074007807b00f20a84230831d09fe0c8c17e84d502221b12150c53b12aa1bfc3758145016201dc00f807905411a4e0f486928d0b01f403b8021001e1a1234ac00112411a4e5478a79053a2a2a343c1450dfd0a8604082a114f20a740f48a8a8d070c04194467f868e192e32586738c12101a338c6090c950ea656f8ad302e229aa150c07d00ee00840078079151e2dbc1d4834f16d508e62368954800324ac1628239000219cc49e869505a619c433f8473054119fe349826b003a003c03d80790d32043c08182830b76170c2e38609124e1a0c204467185a61a4c13582c50ce21a6434389448ce319fc150c6b10d3e0b4c34980790ce20a8407f81451576047434e853f087a1a8a34bc53b0d591a1e03e807907da0fc4230869e8d0b0d4c1de468387e21a7429f89328cff0a944984677896e19d631585c08ce7000449e86968897099407f828286df099414142a1803a003c1698108800308e4495800105421b02152c30100ee01e44a842a38a761b7a150c511058a01f400e800f00f60b4c35782650542042433b80ff050616ec2e1860d0c1214fc36b82a30da21ac436a843d0da604741f98425157e2b1c2248956854701f420488c907e21b4c1b786d480030b4c00082a186020a92000c01d001e0b4c0848239058a24ac03e807b00f21c7433a86730a2209ac48e895d04060b5c343868503ae34242dd85c705460a8429f811d03be1a0c33e800106de19fc2258547094a13524aec01d001e0424052807b12ba2b7455f813319ee276a4aec0a5001e01ec4ae8b1f025e33dc50c495d825a04e467b89f4923b19cc110800f003e01e40ee868503ae2b345a7812d16351c7600e800f05a60424495807700f21c7448e895712ba29e40968a86923b0b4c00e800f02121c7405880af00ee0b5c18e891c92bb08940ba8b5292af01dc03c8a5f044a2b424aac07d00ee0eea497c4a9096d1b1638e8203016202bc18e86c5125d1c7603d871d12aa05c40b98adc92ab1c7403b807b14ce05bc54a495188de06324a0c4a90406132a226c37f0899249e13589268d6301f403c8465128119e633c810101fe1ac233cc673020619e2493c51d023a0a8c55f82d715751bde28e861484731b6c11c89510d1e051437e86f708c624da37bc6db0472254434781450dfa1b2c03e8079124e117c23086f708ee0fb41fb86650de1254e2e186091191199628e811d02021094332840892a30c0416982a4929b12a4101837f0999251e1f88945820631124a1c283127f171430542a580ee00740078079054908e649f868f05a61aec4a18239128a1aa2152c2a5030d25164a281d70e25251603b807b00f22a245ad822516b9250e169800f003e0774180893a92830fdc230423980ee01ec11c493f927e05b403b801d001e01ec03c82d302121aec07f8a5f15a20894567493f8d5224f617f893b80ee01ec11d49378e1214f439049358c76174238ec07700f601e45468b5102ea2b3a362c6c506161c72499c07d0d3e0dbc35149318a7e1a8a497c07700f2247e48e891e925700740578122923b2474570817315311a4629d8690923f247c5ab46578a12195a494c47b089d249e03e8079124b0ff423049238a2209ac1648283036f06dc15146cf8a761b3a490c5330651247e56a8175152124760b7817114d9243602480989207137427184228397072c0e68504920314140e68c228a87015c0dc854291fb0e6c1d08467103523d61eb836c91e7070c10b45e787fa179a477c4a909750e961d383a514dd23ae025810e91cf01ec12780c08bbb0bfc048823a840f090412c85dd040d23861148c97010d20661e7881891bb2b2c2158ac491af0ba42f148d3887a0d3a467c31304e20baa465c4a7096d23261f78408918b18c43124885894e32fa40fc46b0a69206e1fe845c822703b40b1410d8226004408645838b0605e240cc33906d117ae311863886af17ac1d6434d869a00541ab48178b8a0a02409c5f50759202e1c9836e8faf180c31384b50e73138c203466b87ee1062333c51f0875198e31d84cc8caf0bf429a4651989a344a327c21105e119362c085ce8c27119c1c9845a8be311a42f345eb8c6a17c22f3c15b08b9176e1fb845a8bb30be429a45d78b0e169608281788b4716bc115459b84220baa2c9c26705bd163e03a80730b0b12a4266457387e2114a2b6c24f05d2340a1d5c3ab0bea)))) (q (q (ReplayFast.packedGroup 6 0x6fe5108a2706e2288a085c009000e018402d810b148629041b88a4682170024003806100b6078408581bf13ca016c030857f130106fe0038009037e042e00b800d08d611bc0858364837f045c12c8009037e078429a441d80ba016c4fe841586e2280a1b2c05b12ce27a212cc477017202d4030805d00b6006c00b84fb09e6149c12e8cb318b610ec20f86290de5078602d8017001a1424283810f118506fe23b85330945027e0998ac4801306fc1bb809f0012001c0308b150b4224cc0e0c017001a1054085846f0885021e1148086837f0184003809f00ba25ea062cac302662b8a04fc37506e6001c02e8258800f006c00683510036003420e800680cb04cc5304007838206fc08b805d000e107c56440078382045c0df83cd0d6e017c02e842115922bd40d2809f14ea0ec458b832f160601d412180cf00a232b40328cab12fa0d9400381e11921027e1d18b03018a00b402f8af500a2027c4bf442180b627a20e0c117037e0f3402d83750382126c4ea41c180b61b1c0e0805d13a206941d18051084215da363c06f00ea26fc1d889e6894306e40f141bf80c2016c2bf81bf082e1282361c60b0b8a0a2235bc06100b61adc20b86bd93be2c1c1ba8b0a8d6f233c48e805b06ea277c02d856b0941190e0fb803713ad16864d98377134915860eb82890a9719d425e44a1803600342a5442388da0d3a1afc2f902c5027e12181b90452027c043835f0ac2334c0a5435d80b615a2182c2ff0479074e00d800d0a0e0d4a08bc35d022e016c00d800d0846074c2d38a5b06e2190c52841d3822e074c1ae8423094216841b8805b00360034182856b0c862902182c01b001a1adc20b834f1a1e0c1235bc6b300b6005c006857b126d1ace00b800d0a12141c08745a183a6128408b835d00b6005c00685a111e224dc52346a1920612fa211c42306ba016c03081d314aa045c02d8061148602e405a8017001a125421e82d3021d108e1ae805b00c2074c52a84830dea016c1ae806100ba27fc08e84230d8e016c03082d11485108e02d835d00c201744ff8a43023a143c29186550ca616f430684230a760a0c36682cf0d790d76030805d06ba0ddc1b98b4d02662e6a1aec35d022d19be5c98375172d190e20b854b860a0d3a1aec01b001a0d7420ec41706a50d76030805d04b20dd44bd4259969604cc5cb41d38d6e074c38241d5860e1a820e9c53b0e15045e08b81bf80c2016c48989e4822f045c1ba805d12622ba208bc1bf00b627ac35b841b00b6017c4ec805d13a2230c4ef825b0036003408b8483094227544f480d512ce0f1446989790a6a274c2a5831f13c1045e02d805d13a2277c028866f13d20f140e0841d0c8615bc2a6870306ba27740fb89d70cde014416882d304b21b0c35981d303aa045a321c05b0843035c4ee441d80ba016c4e8819713a906fe02d89eb00b6017c4ec805d13a202e44ea89e912ce0f141b880d50dea0d8420e8421037e0704321806f00ea01c44df89e713a6116437441c180b6017c4ec824313b906fe02d805f13b206e40e081bf0c4a194c25c85230e1d190e0cb8642837f07040df85468deb1bd429d86f88d6f016c24b817f0d6e27a424b89769267005c00685350cae24ca4bbc97702fe1adc02d8a46860b005c006810f02161424182497d848601442b7859d022e078a35bc97d0d6e25de22184150a0e25dc4c0c017001a24de49b853492270174562813315c91ade0bf8061162a25f40bf837312262c4422184130d6e25fe0fb8af08d6f25dc2ba853f05a61ada489c01b001a141c1a9891292fb05fc585805d123a0dcc2218417167a04cc5c348dd86e62fa2211c4e709c2108a0bfc44107ba0ddc0bf806100ba23746a5897b968e04cc5c948dd87ba05fc02e83e30d1704e409988dc87c7018402e8b23025e2b921eec06102fe016c24f8a2282ff0dc41ba83dd07c602e405a805b0d16290452884430922016c472805d13fa017c51a897707ee119420c8441083605fc506854b14920a3618f853482ff016c4728017001a14d4146817f021125e605a801702ca1b5462c468b803600341a9868b12ef02e405a805b0a4e12442d3468b8826105c1ba868a8d6f1a9435b81d70e1d1a2e2838535016a029c02d8017001a1ac417f8301012a058c345897713aa26fc0b889d292ef25dc4e28173140925de0ba816f13851a2e29f868a92e7075c25e497192d2290a4b7c4a7096925b61f78c4e92d70bfc194496986ea0ddc5f2496780c2259c1ba8377161d259e030805b12a327941b889e28237017402d8950822f046c08b8c788cbf197c14049658cea12d24aec29b1195254649f895112ba258e4ef813513a1257602e805b0276255e09689f892a3017449f805b13de27540988a1c927f24fc09f813302722b0249fc93f15be04dc55e493f825e04f45904937851a24ce1808108926304cc09c8ac885ef0bdc29a4305860a3032495c103102e249e49f8d12923b018402e805b167e290c0998b88919f017402d88cf1686291c0998b8c919f017402d88cf140604d451348cf827e04dc593457d8a3215f46274817820623223a1c2430c851c8617c82ec886310c4092471d87ae0da237fc25319951bf605686eb8156136a374c3b10dbf0ccc1cc46d781c205cc0a7445788ae316236ac2fb18191b4e224815287ff0ffc19e85048da3) (q (ReplayFast.packedGroup 6 0xdec3b087c906ae1eca187c099022e07fc19c837b079e0414187853f0a761e6c43686eb115d107617a827106260bb2187c10503fe14fc29d875d0b0a18e431f85bf0c4616242d786d3083a0c3c231878f10c2075c0e9430f85aa1ac427789151212246c47b845d00b20f340a182e902ee24440cd80c7061e092c695475d8f26229c43286eb88c6020447b86b0879f345c1e7853b0f6a1f2c1abc081068e0d5c2c243cf8ebe0f3c3ae45eb89520d1c2c281d70bd612ea1adc1d701020d6c2c245a3804600942d146e9808e025a1d9c3b30dd21bd437549798cea0a1a375c2f90dd525de316862f0b8a18244b3c937050d1bae1e982370476011c3758096926f139c20549338c12103248ec1d30bee0eb2352c6a50a7a14fc441433d867a12c2489c53d1159240e3ad853d0e991cae3ea853d0f891ca61a38c2a8de71ca439583cf868e1bca19cc339079e0e6a374c46902b61ba2051c6f501460ece37a890281470be4294823704760f4c1d980a3074213c401282f105d606a40b2490388ce0e3417c85290aea13c4175831509b5238618486b68af315e42b945d98a52176232dc07d0052042432d48d38c72188c35148cf804a005408748c38c761612434c0fd0505213662682088e9f182431647438caa1c3e2de86030506139c204470b8b7e0a22382c3f10ae61c0e62484068de712a437984b48dff100409086668af315e42d246f989d614d2331c6630c351bd61e989a68b27164c6268d088de717ac26646e988ba13bc29385d88da70b241b746cd9a0e1f4a363c34511dd1b0e361840c849b1eec29d87b883930724126821e8d6f0bfc19246af8046058a355c38d134d1a9643a853b10ed1a5629d874e8ccb14ec3e341e58a1614443d04087833e079201bc037010d179e0d086d28b43119c34a457f8a0e1aba2acc3ef0cc90d76069855884b311a42d041e183561ada08fc03503c103962368684817306b437f40b788d2179a030c5270a5234a40b3401b8a52006429280b7043e005c05a8c5b191a017402d825d03b20394030857f0036149c05c83a10b320f241ae805f0aba090c12c85a7092a106c0ce8cfd198e047c18e40f9835603e2117c24f045d178612685e08133115c2f780988d37011c0ee4681873a0e6c1fb865b866610622f7c013002a168e10c80bf073516860ad845e8aa7056c2a1c45d0a06308a27dc07100e6164a22bc0ab015a0864013839a88470f6412880c0884308ac1d685af0bf1107603780730d561c54209c1d704550d7e2c781d706b7168c31f434f84e20aea0eac3d9036212420e9c34711dd070628c850f0a2a22f20dcc84d068621a20c0c87d068e219a07cc0f908ad05fe0dc824b03c5052e1fb845c828306ac089411b863a0bd46114117839217ba071c0f319b9032e2378c1080a3084411b403b80920252005c04319ed001e02e805b0196045c00389ef06ea01745934007800e04e401d800b0196045c00380fd00ba016c00d800d00a227040ba80e30842280c1a7835f08260642071c0070196017402d8051138205d401d800b01fa029c1af8a02814f11d40c8405180b6032c02e88c70076097408b8421084614d201dc0cb022e00ec19f8373083900ee005805d00b6032c08b800700a227bc4fe8a0300b6032c02e805f13e6046c08b8007078a05fc06a81f713e200ec0dc89f70486038c4e08181014e27b4183816f0d01038e0bf800702ea08a40ea835e80a3017427d400b80ba032c02d825d022e10840e981c10aea032c2a181170842074c0e0805d00b60974501811b000e27dc02f89f303ee27c40dc853501c600ec06b8243078a014400d800d014e270411486a500161a6c21e8352814f038c053805d00b601440068181013227b41d880e1140227bc197819518f1038e05b805d00b60064039806f00e227d44e089ed04660b9410b400b84860d841ad850f0e86052c29185970ca6196c005860d0aa6038c0a0819b0849150e08b80cb00ba001c27dc0fd06ea24c4593442180ba10741b983751695032e003812f01950f76238841881bf0dc452d40cb800e032c09684208197001c09680cb01be001a0d2c3f1080d037e02d812f144d032e003812d022e0dd408d805b019613ec4e28a1b0d8e0e8c1d88a2500ea0cbc2d0811706ea016c02f8a1701ae0f1400380df007606e42a1897d0bf606941ee83e889f7032c08b811b000e07041ba81d3014e016c0068545138a13ec04c8c11012d13ee1ba805b09f600ec2d044fb80b60dd44e283b1144a0cbc1d181d303820f1406f807500b6151450d80d7092e0fa429a85fd03ee13ea065c007022e046c065803506ea017c02d86c70746285c0fb8a1b142a090c47046c7803600341a846b788b205922d0c1f7142908be170822e89f7017c02d805119d2002c1c184c509f616840de81bb1451168602f805b146606e451544fb816e006411982188237001c07e811a8847006c00683b508450f8e0ee81fc822f001c27d80fd07c6045a27dc0070272045a0bfc49702fd108e209834e86cb119c1dd435f82fe1a020c0c0b5014e005c006818106be02520bfc49b02fd07860ba80c70109070600d800d08d6108a08bc05b00c2001c02e810b93fe04b451140098886110423883f50831001e003800906ca07840e0811708ee018402e810b0882110c208843b09e624ca210c06100b6) (ReplayFast.packedGroup 6 0x259c04c497b88d6128a4b3c7e31287141c23886b092671404175491d8132141c23286b092370b1c14048658b7e188c14388650975244e1a1884a9213099407f82c7187e05e2481c34310a122de29d872e90db0d0c42243b3876623ba432c33f01fa10622d1c5a311511fde23283f7009e1b560258418813302643fb88130d4919ce22a86a28baf0fbc1a286ad08ab19cc316443b887610fa1d6c5f50c76074c22a83ac861f14fc45340998bae026418786d50a761a7c3ab485d8206102236ac69f0eb10c3e04c875c814714a436a40998132028c18788130fc5216e42888558a7a210a187c72b06f6215434a830f0ebd215629d853f114e0c3c3c7472b88ae1caa051c09907a6028c1ce47d7809e0d4a37ac3470fad028e05186f50d251d7667d853b1225175e04c85d710aa05b4366810510b614ec29e8799116a22b4409839d073e1d74435485b8bae026442a86cd020a05b445b879b117e14fc4578813073a0e7c436875d815a009400a8333068e020404d811114dd175e3fb88551026216c2eb885d0a7a1a543af81d70eba1c2a42ec0990fee2154409885b0bae041445186950ebe075c25484b707e23104316485b8bae026442a87e3102614fc29d88a70f1e075c3858345108921560b6809901461f8a2ebc5d70fee204c395483187e20404204481388da128a3fbc0990fc5175e04c853b0a7e1f1c3f1846d0bad1f8e1e9839c8f2707fc2c2478b858e0a123c4c34703a618b431786090b8a040c4b3474187de151a385c10512ee23ba380c9330c591bae3da853b0f650c3e25486ea81330c3c04c846709461a92369c26505010ece33a8288861f026423383b3061e128c2fcc33912050ece04c8467076617e423388bf0a7a128c45645f98a7614fc25188ae8be7045c1a743b3876602642f984670bf21b4c385870103ae128c08287410a7a1fe413282870b8218ac477875d868a210a3a0c80904ca0a1c2e0862b11de0d14428470b820a0dec38081d70d621b1418984eb03fe045c2c2834f0c720b14385470189461a52369c4670da51bce4a188168da7128c3af45f988ce0dec29d853f0bf212a436986eb83ae132431c8623096d1b4e23384a30f1d17e625188a68be7119c2eb846709461caa2ebc53b0a7e128c3e34455844e1612210c3ad0bee12ea04cc4210132220429d887e8133108404c83b306f611543dc887909521df40eb82f50d8a1fa413285d7099117be023809c8baf18e42df85538b2a0a0222ac53b0d8a1eec3bf887b0fd60a8625481d704ca0b2415044218132115421085530eb214ec3ab45538766026422a842109320dec2a987230e7e1d4425481d703a6189431a84c88aa7115429d86c50e4a1d043a9873303ae099416485438536074a24ec26505920a0224cc72f0a761cb222ac46905f6154a210c3b301321084366810506f6127443587990102115429e86c5116a075c1a385ef075a118c2f987f70b7e126222ac10508a91276082853b10da115645b86c5068e1272210c421020a02641d9837b0a8617e4369853d0de614cc2318455184609c437580810bae2292375c53d0dd61d740eb85c10c5623bc1a288308de70ecc04c84210bf20dec2a181050de602042eb85ef0682211a379c09910c612a40eb86c50fca099433b82868da717e41bd83b3013210842a1886f0102175c45c46958f3a14f43c645f987660264210837b0a861de40828791068e1b1417a876704ca16542f5c5eb050517be08283ad0be617e42c08589081616941f6814308b9150e082853f0a7617bc34a80810bae229c23185428baf075c1a3891c8a87041436282f50ffe150c36981430bae170a34ac8650d8a12a40eb86770e0117be29d81050f261dec36283470ed21b4c2f5c9330b85168e25584c8884310841d9837b0f921ecc3b084a9068e02041d685f30c4612d22a0c0810759115e29f866488430ecc1bd835b095214ec3b187b501020d1c1d685f30c461a643d7435b8a761f2a0bdc4ef0a69026604c817b06b60d5c3a2435b8a760d5c3a3417b81320ecc0ff837b02f60d6c43f81ff06f621e42c2863f0b5e1df442983cf83ae0204115435b86f60ecc0ff80990f7205ee0bd835b0a7622021adc53b10aa1dfc1ad887a82f714ec3dd4099876607fc1bd809906ae05ec3ab83570e5a1cfc3a885eb0e4505ee1ab8099076605ec29d875886af11a4187c15b0d6213bc22e417b83fe0dec0bd830f08c611a419cc53f0d290c3e35884ef08ba056c29d87250e8217ac3a9417b83fe05ec23486f282f71ac4277845d02b61bca04cc3b30b4617bc04c8457022e07fc19c837b02da04441878357020a15041e7846308aa05ec20e8789068e127429e878b03ae0204210449d8f36127404088130b811e2642e853d10d90f3e3588799079e21aa24ec79b093a201a2a0c10503fe0dec2a0846308aa10740bd85850c7216fc311875d0eef0d1c351475d8e0214f43f1849d0eed1c063bd87e7093b075c24cc265050d0eae42f853d10dd05ee03e837b0dd605ec29e87010f12020453b853714da0c5418b83d3018105ee3ae8793010229dc24e8499075605ea3afc8b90a7a2292375c85b0a7a21922a0c1ff0d621bac27789151212246c47b858508ba01641e6806f0c7e050c174858902ee244424e80c7033614dc12585408dd71ac43c88863079f020447b43578fa2))) (q (ReplayFast.packedGroup 6 0x41c0ad891d186e0064060838d090a09621a7c34510650a561f883f310e10a4e3678c04820f041c14988a50a76229a149c53f0ebe041e3ae848b052a0a4c083827104c60d3c29d878f0ff6250c0eb82c910c221b4246c9dd0501122e14a847309520a4c083826f04c6140c3c687c503ae219431c894310be122c44b837f0991122e149810704de1f14281829508e61e3413184a903ae219431c815b08c20dec2644295869e0a54149810704e213c4131853b0d4a1e3c3fd80a303ae0b242a18860869f041c137872a853b075c4bc88ee852714fc083827104de127c14a41078eba0a4c2458473020e0a74254834f0a7613a41fa89b70f1e0b344a181d7091a218431c837f099a07fc36287fb04ca0a042e0862b0d322112274c34f0a7612a414e8293091617cc274878e8be71b1420e81ff0286222c4db894307e621841bf8663180913a608381d7069e12a414e829309161fb429d888b136e1fec1f9865e869f12a4149848b08e6041c14e878d112e075c1a783f51286217c1bf84e910ca09942f987f889d318e4264434f820e0a743c681d70526122c44b84a911120fcc27487f90a3a0d3a274c29d0526122c44b888907e61b1420e81ff028622c44be8943089e217c30d837f11850d3e13284e90b8a246a14dc29b096d0a4e3ae84a9052a041c14e815905f60a4c29d86a5136e21dc3c780a307e2075c275834f0be61fec2f8c5110ca50d3e14a888b0a1e197c3fd86c5083a045c1a7429389520a54083829d02b6073420e85f10fda0fb429d86530ff5041e083853b0525122e0e6848a852718d414e82930f8d18d614e82fb0f8e142405189ad10ed168e0e882908aa70d2420c4107853a0bec14a81070f890a7629f829c869f05544c8429d869e0a5414e85f3093f14f428388090faa22fc3ce8265058e12a40eb82810b8218ac05184bb120621ba246c6230b7e0a2414080fd09ca270c20c429d85f60a7423cc3131a010a7629e849f069e056417d829d0faa050c44a8d150c3222fc1f984a9139e202214ec44505160bb4611848d112a1f5445f879d10120c5c08b847907e612a40eb82650a3a04ac5d284e91662171414e8280893f127c4bf81cd85f626540ad828b123a308c08b81cc893f14f414a88a309170fdc2f8434f85260d3a1d6c11705850a4e17d8107820e0b4c149434f8a7e0a563af82fb0d4a0a541d688b1115a1e343e284a903ae0d3c28184f104e21fe4051848b10be21d40e9815b08d21184312837b0c6a168a1a7c3ad0f1a0a543e281d7115a12a445886a505f605641a7887509161fe420e814302aa26ec36281170da1122e132851709d20ff62e28552869f1e340eb88ad09521c2445882fb02b60d3c20e8c230516247442f87f9022e07340e982650a2e22243a08624875b0eb434a421384ca145c30241cd85f6056c61181cd004e0bb418b8469016e0ff424584610426315c1cd43ad8d4a0a541d684f10e561d740eb80a30f120eaa1d6c6a5052a0564395875d0a7a075c1d6897f093e202420e814313360eac4c78928933710740aa86c5022e028c368c4eb0be6264224fc3ad12fe0a5439589470d490eb617d86a502b60a2c48e8013004e0d3c1d58355068e2ed424f8b78869f0bec0ad8c23123a073408b82ed062e0a2c4ca8c570146084c27786d10be10a5635282fb0a121d7434a84a9069e028c42f8347135a26dc1bf829502860eb44cd49ad8a1226b21a7c26f0eba142435282fb0a7a0d3c45180a313c31c1443749bb8146217c4cd898f9376074a105c26f02b20bec105434f84de0bec0ad828b0521082e3628313059e045c1a7851f04150eb630c861b0c460eb214ac26f10ea22b4611828b03fe0a5426680fd0c7216044c748d391a6265a329c2650592151c32985228cbf0994164865e8a9f14742a749a3934616ea457c1d7068e074c457862c93bb19d447748af8c12069243bc877115d1d3e3a788ee88ab11540e9498b8506262c21249678ce2102a142c10305090d3e1388967069d21de44c88610e0a21da0acc2fb004605624ecc5470c4a24ba4ebc265058e040c14149cf84ca147430249c58286062a4e1c33f0975265e25484ca920314a4480891c8be311a40ad82fb0be2118405789968457075c4b9822b138316bc31749bd83ae0a8a4a3c265058e251a3c9c1d70da51b0e1a28103058e1b0a382c37f068e06943828607028618ec3c98c228d87075c36149bb8c2218924dbc8990a7625fa4d0c013004626824dac26507e231124d8c18b031a011408745eb820617aa4d6c4690d6126ae1bd833f076d268e308844e9343043c0c546f382061bca4cfc3d10735267632a85229337217c43a8897180a22b2494c9290ae621bc1bf88be92530fc44944875912e0fc443a498f881621d2057c0af131d265e1e88492842700640e782130181265603c801f1239264e28585110a1a200a105c41d06260554092820a84ef0bb4177807b04ed05660ac891c84ef09dc13c802890d301e403b818e8fdb143c28887ec89cf0fb42738869083126461898271024a0b0a4c7c0bb0362311a2f9c3130d8a147c16885f2931716f4307439f86660e7a270c50b0a22201a14dc4e1053526260228094930f2ff45ff837314b5260e0d9817693031394143497f912e14f4451497d890211ec4444967822e0baa48ecc2305da093c10c4099923a) (q (ReplayFast.packedGroup 6 0x105c12d84a301e205c428386b10a6a05b44e9813f10e105b60b6807f0356059c0b18459002200941dd8350813f24c41ba809e90e305d40b880c700fe01bc56b8adb13a62b4c43683c5005a0c7c568891f048a0664070486f82c61f6600887d890db2b5c56d837513a5215e13582da902f085c4ed47ed835e04a22a1c13b081f24fc4b1433d85660aac193428b88d6141c021800b0152128c21e840f0516180c093812505a209d4011802506520c9c29682b705660c5c2a1846106a20e4c19e420780e601c454641bb8376088c10347e995fa0e9c57d47d9804a0d42145c1fb0086002c06c846b094610f420784170fb20ca417a8327015a02a405580a500b61fa4199831d091603ec2d181e70516336426781f9039d1fa62518461062d1f6619482f50ce602a40b3816308b200941b283508fa704b409a8a6a82a301cc12081508c0703cc3014185807e309a087c03f021d049e0948127015206123e8c333133d1e6e17f83208f130e4c2b14787820a0dba14dc4dd05351da63b487788de7099416486f2809f013c0ee47698a761dea3a7c2c50e830bd4194470986360c9a376c4a90c5618ec37684b683c3013c2d140e180a6353a02fc0e1032a053a00cc0f303c1003602f805b001a00641f1414b88ca052a382c0cf00cd1c0e0a18d10816b11cc619401b803602d400b86b10a6a0c040b144f58a0213d415f429184ce151a136c26d05211bb64cb81d103fe08da372c0970479166e17c859a8517134c1ec89a683a70bf40e940c988d20a2a028c2f900a100de06480368cbf118c32f46e18c6a041a368c1051a250c0e18185348d9f315461e8d128d8b023411e46c380f201f4230469182420afa27cc4f709f203ea33fc20304110af628084f505791096180842484e3142c138467386020faa331c3f1081510b60c8818d01da23aa0e0c1c10859197e241881a8ca724fc50e895713bd18d629482fb0849186e06d84870181183e5e28ba704522a922d1c07d0b450bb60d882ec8c07069c09245f3834e03cc09145f1835231622d1c3330051159619983d307311546127821e8a9f13343b0454b857e0aec0d68124862f02a418b4271838209c20abc15708b9150e15f84e181ee1412266c7a304061f42264c4d509b2085a245c27304ea00a2244c3f30902313a0acc5030575001e0ac80070a761b9223fc5250a69115613382650fb1021e0de8086889f02340c6442d8a1a2242212c46f0a6901ae18a806a880f149406543fd860e023411d438b983a11fc1c58c2087d3152c140439d85961e82150cb4b13fa0dd45a340af8a52041c23780af0a0e0bec29a41cd8a3a0fcc1bf84810aa20732145c15b08c109c6289888e84c71e540eb87cc841712a42644159800e1b82057c3fd080e056405784e10a761f4c3cd880703ae0994164834e839b12040e64159820e02bc29d820b04c613c413c826f04e2028c0ac82a105161da43fa87a1115e1f9a145c42507e20a2c1ce420b815e14ec1fe840707d20a8421687690fea1e840eb820b068a1f82216c42507e20a2c33983450f5d10963c387c303ae0b24132848d068a2102150c7bb0fd60a843bf440785f6074a1cec3f109521e841ce87b487fb0bec23c43e982b6150a1cec5110cfd0d3e32e8280851712a42f8425984ca26f20e6c3f3186902be08382fb015e098c278827904de09c405181cd02b20964145879910d622840eb8347034a0ff4305428b89520a2c1f8829d0416192c0eb879d0a2e1d9a14ec347069d0a2e3c2885903ae0d1c2ca848c84b31ecc3e8879f0f821f541a384a907e2145c32541cd820e11bc17d877d10fe214c3dc81d709520564439837f106e0d0c14e842101fa33d20acc46f05f6056c4d840af815e05640e68259051614243e841cd815e056417d84a9039a074e169832882b302bc0e9810702b2214c43f80b710e60dfc34f842b0912349c1ce834d106e0d0c5fb8b9516922fec1ba8135149e07ec5f340b7890602da1d6c56507d1074e05781d3075a21fc3e8828b8f32075c08381590d3e10b4693884f0516040c3c58804875b074c25481cd0759084e0ff88d2839b041c0e6815908de0bec34f8477085a349c4d8828b0286084c3c287c10fe61b0c41f421387e2113c30c8581034a0d1442887df04261eb21d6c6ed020e073417d89950d3e1334192808f00790a2e3628313075909660e688a107e2041c17d869f08ee109c2168901109e050c245420b8e9e06920e9c509014502be083846f05f602bc22a828b03a6224c43588bf11420fbc1a38481080e1804308844f02861074212880483a70bec2a781d30a86050c1058705068e1e1444382590f81082e42c88570f660a54240844f0c32160440b41d3820e11bc17d820b0be61c141a3888707de101c303862b0b46074a2f9c85910ae1f9424084248a9f27844514543820e11bc17d89a112390a2e08382fb08de056c1454455815e21c4441887f10a611540a1815b10e60a54240837f180a186c31d858503fe1b142a787e888ab041c23782fb05170a2c48e8291134109661f781d708a902be083846f04b2128c057815587b21252057c2fb02aa02ba212c3ef0a3a04742a784250286183c0c586030d2113a64e0822c899b307404c83d108fd127e25481d704ca2762245c3450e06113a18bc0ad0929096617d815b05da0c5418b82fb132a) (ReplayFast.packedGroup 6 0x23e447b84c50712111421c850509a2021a21cc43709290f3610f80f314be01c40a7819f034e299402b802501ea03dc1538571043608fc644830901ba008c47c88f714ee0f3453984490bce0b5c53381af09a213142828389065e29c421c836a879b297c1e383a10736119c22e43c780ae13142698087810e299a153c8f911ee0a9c53b83cd079629c4539803986d600e42c842a784961a24538424b886a0daa11fc14f043e16dc43b421f81aa29d20f7c4c514ce06be10f87210431069e19e802303d105fe1c482d510d1053e11f80230fd207a43f48a69048a29b41538a60824f0dd424d89be80830e9c201849480730f4c26788fc806701040198a75007229c405e8377091e29ba019ca7500660f0c53983c714ee00e40a78a70806729d401980d581aa2982019c033008326fc01c8a71017a02a41b4801519ed00ce01c8a71032602f4020836910320cc45398a6f00ea00ca020c1ef110e2992019c03301c100e653a888914ba298406a81a714be01c40c981ef14ca015c0d68a6d049606bc53b8039137e0dd4436403983de299402b8a751112297453080d5078a069c52f8071032606b4536824b195a334c65580a9008233dc14b8043024e29bc20d8371007101060f78a65015201040bf488994c204cc4df87d383f61f4a0bfc17f14c51fa63f48a64910f092c53681ad00c907be5308887137e07bc3e98a5d035a0c9a443c13f03e229aa441c46b083101960328a5c90ef097c5344875858a0c9a438c2d702a513861208d42883f03d4270412b8836107c095486d878e305a1d3c1b109a60e9c24a4869898a087a153c2a705661f4c52e4817833209142ef47e9848629a2155ca6b055629721f2c059078601d406a849b14ee29a438683e50326065c0ca8a5d14be10bc07981248e8b06bc09243e58bbe0f9224dc07514d21c3453080d5078a01640cd85df09351c36121870c8937298453480d507cb16c40f98d3914c90e9612183c500b2035c05683d907a629dc539807514c2066c24d85df0bf60e941b8800b14dd0e961e283e500160e92095c12b14b91c360f98a6481a3034403346df81a6298236bc1f9137d1a261e28a748cfb297c33dc19514c1029e0cd8a608033064c0cb819514ba297c07984590032316417d80a68be729840ca85f314bd194e3288d1085c30b8418385e287530c1c04681908107020c1d446478d2a190e29d861b8a7e1e3a178c2f905e1088e30d8227044629fa30dca7b044a2caa2c8c4390a09055e234815682230114088425b8092141c12d458d809a044212dc33304b50bc617881a905d5162e08181010e5d140628084d10235150e32b8301021904c649f86530a86275409889ee8abf009c1a944e598860a1a179c47310d10bbe03e807b00f20bbc17985330a061182249c53f0a761c32226c46708bd103e113822515d90f6e23586b0876301dc03d835586aa0ec44e3822313950ec6112822714590eb600780a519ed0e9e249846308c10e1603e807b09a90df617a82ee86cf172c6884355939228ac1148a3884ef00a40b08276863f0e34242845a862314c419442c185821ee20efc1df03f90bb61ba895a85830d1c3d942ad81a2033c4c642a9875e17dc25e428b89ca0a0212dc3b106a90806082873a836b1d14081872c82e3099c0b7c20305bd05b6169832082b3141c18382c0829f10ac1b341418ac6050422d414d86120b6209dc0450139047e0d582ec8233091415641158a0e149c232853481e30c2c13582d8818f0fcc2264083818e020c0b98b54818f05d4041408989ee0562042c251043d020e54b816f151d017e38986a903ae1aea016c417005900d60118108805b00b409d80c7051605b403f8673006a125c0968089087a01bc283897b01e2045430187ed1a4e10740118119032a06d42c685910b1632042af838500be0214041844507460884438811f148e0e9c522411f852e01bc15482ab029a295c526837d023d053603783a714a6292c1e2811f8c8e047c2ef83110a761a2208fc23f0496085c5194119941e28245098059078a0aa41558a0b140e06641258c64822b04ec0638497140609744ff8653078a04540cc819513f627b418f811914020e9c1d6811e8233301c1e884590dbd045601a80c7036a1634640855f010a0e8c1d38a0107a21b7c22284590dae27b204fc2d1064d022609c802d818e0a2c21e816d08d6125c25180f104b602240168119036a16342af8085094603c40168119018e125c0da858d0abe020c04f87ed027e04541ed82d1161504660ca819710da180c0b88ac8822b08841d18053094603c4063806f092e06d42c6858b1902177c11f809f0c061fb4693886d083a008c06e814d042e053c10087e9088a21c2044c46b018e0a2c0b6843d04b6128c078807f0ce601bc24b89e913ca01641e2808913a2065c08a81b50cf619f42c5840f0bbe08fc32183a3074e279c1e8861b0dbd02264f480f113ca0f1402c80c700de180c3f68d2710da10740118011004a03740ca81b50b1a162c640855f0bbe053408c808907460d4208cc23f0442080440b411588d60a2c0b6825b0946125c0638197036a1634640811513d203c408c840f0c860e8c1d389e707a21b7c2228459029e21b2321c58d0abe190c042425b80fe19cc12d873a90e30f4436f425b8a761cf20b8c375158905b6145817508d6))))) (q (q (q (ReplayFast.packedGroup 6 0x314429143c98a0e19821e3c2f505d50b0e3a282c2840f026410343c1881e000a1d2c2cd0ec50e86231848508bd061e0c3819108d217c2169c2d30d0503861a3870101c100ee1dd803b076d0e2608283ef068e259a1b1c359094e31d21acc4a70d310cf61b085190c4a18c41124331895e073a197c65d1a2500de01b8c9519610cb62458029095e15fa18fc58b0e8e03fc3dd4303803a042207dc12101f50b9e4938648836b06d408080ff0f710b5e3ec8418855710bc1ea881a82d305a423042a78a22142c3f8429f86021b1208dc46d02350a6623885528517118c18f420788ca176a0e0c06f040d068e28581c080ab01540d1856e84ab25c45f6425383860212125c14308c1092613586f6847f03f44e242358a0e207a112c4a7097d087e1a683530092307210dc4b70cea07ba0bfc17f044629f20f7c267050d07b602081fc83d3129c07041e386161daa0dec26b1a7506ee0eb86270b7a260425b41af83ae189c2de828b096d069e00b84ff0f11068619a84d48037069c19d8301032203b400d81a1035e1424283810f01b506be0d3833b0602064463b85348037069c19d830103221acc00d41a788d211bc0ea41a1836200f403c833b054a11a464d419f814e12c461c80130211066e13383e882830fdc1c981410831063e28c860d0c621a820b4c16302d206ac22d417f80fe088c5948229166905c603f82250c1d055e3d587a7068e1ea20a9c049046905461df846707420ee20a7c18d008a062a0a4c04b008e063a0a3c4cb126a0b6209fc2ff022904de0228096825714fc4304127890e055a08dc4eb09e615d207bc02704a2085a07ac4af002d03ce27484b68057136401540e1868e12d206ac34b07b903461678320814f009400a8108810f080c307406586020bd40b1405d84ce075c0b88203082605cc143405b820a249c20640398a4e119c28483028067080c07840318422135200cc029095e085400bc39309a9001618083248007006406d8087014e29d41ac8a69006229941218019137e1b7c019803906ea0f140028a6700f60944060805d14ba01943368053195a03844dc8cd3000604740f14005806229a41ac8039000a29b412b801700ca29740e380790cf9005e0188a65037a01cc1e28019137e0dd453482430dbe014c00b8033195a26e4669841b03c6047402d4005806229940de8073078a00644df837514d2090c36f8053002e00cc0028cad1372334c20d81e3053e016e0928a5c800b0f1400c89bf06ea29a40188a650486005c01981a314ba016c0f1859f1906155c3828005024a106c124405b8346297414b85f2806329d402d8a7114d207b45318019137e00c4033855b0a9a1b7c2708a670b5600644df80f314c1016e00c89bf002e00cc0f88a6b026e016a033c37501a1016e2188a5c803300640338a5c803329d406a8a61002e00cc47c88f700b6066c0cc819514ee29b452f8435086e29c41f28a7307a2006422c839918b20b9c1ff40d5802e00cc092405b94d2016c053ca71002e00cc218405b94c20f945398017014e29bc02d80430b460f1402c80d5006623e447b81f9024a298c219842902a2072c53340a7878a1c3400b803306e20cb40fc81250246298c20d829706c617942ce84a1067a299201cca7114ca00e407a8a628073090c02c80d50782005c01983d307b229cc53b8075065e049c053856f0bbe32b42ce855719560d8c095829700721b5a07ac24307a629cc1ec8a77024e01d406a83c1074a26fc01880a701c103ce099813f05550376198871c810f222452e404184a607a200bc01714ba01044df80678fa62982032c19714c1010600b80648073019c00181e2802f053c06e802511f223dc07980f501ee297c03880170082095c128825514d229b45338a650dbe0b5c02b808714e2092c53b803914e6179c1e58c7a810f005c12a8a65010e09445338a6904ae29b4310829914d603cc52f82d70dbe07dc0dd8a62810f005c12a8a6500ae03cc52f825714da094453382d7037a29a436f8041017e01c40a780dd004a165c6698cb7190232b410681530792131422283a114e50106079867c802f007400b8033028e0304061808714da069c532805701e6297c03880f701ea053c01288f911ee067c26281a114e60104153850509a214045338297024206f4310859719a632dc6748cad041a05240bf4041828e23dc47c803301e603d407b808714da067c0d08a73003a005c06080c314be053c06e82b702360c7416a8a6904be16cc64085e714ee10dc02041a1899e134c08d8504833f051c0438cd914d905fe262838906d60cbc538411b856e046a0a3c1a714ca087c0bf8a670782021c536805701e6297c038814f01ba00cc1ec83d314ee29cc0d081470ade32242ce85e70c420b5414b831c82ff03cc52f867b0782069c532805701e6297c038814f028e15c4644821b0782037401183d707b20f4c5388a7714e611242f3832f02fd021e0d38a6500ae03cc52f807101ea053c06e80230612067c10f823f1912021c1e083d707b20f4c2b88a7114ee29cc10d84490bce0cbc16b81ef0711021e11f8c89043e03cc52f819f0612069c53280f701ea03740128023054e0f340438a73078e06bc6108a67088a21c2043c025079a092c538821f01e6297c038814f033e069c532805701ea03dc153857104360cbc26d80570066) (q (ReplayFast.packedGroup 6 0x10621cfc39f0fa212443404637943a18dc5c344bf894e12fc46284b68a0b21fc2828810895b12b41c8c0f70721195e25684c88c9b193443c8341068a218a326c343068a214a1fdc4ff070a0fea23cc52708f118de1b98b888c2f14941e4450b8a161322309c02508ca0e5c0b44391872213521f3c3ab0a7604aa1cac53d11510c761ca83e685430d0c1a2877484bb06c418e4195832a065c0ec8c6904b904b61508613037e04b431b4613825e184c30b463792a227a230bcae306e62b92309c13902662b0c1b98ac48c0b00941a94187830e0c922bfc8090a7a1fe2271c57f108d10561e4835085430a8427184148be733c43ce4415882a27fa1dec471077917b6235857481bf294406f8a54809b01341a941f583ea0ca2267c4cf10b5179e5d68375175d089e5d08aa1044e2eda2f2cbd717aa0dcc51e44e386ee0dcc5a64481911a226c24088b884ab095427188dd148d177e1a287010d59176e45881b30eb51416101877c89c725a41b88a40817f02fc664441188221412205c6270c6e1a8c4d5820a83bf138c205406380c6077a2a1c5270c2d113e17f844e891f14b42a1444b861e1d7a1fcc2c708950e9e17c848e85330fe414c42ef87b20e9a0a0c4670281034e069881684ef0bbc13b439b8a22099462985228297024411e411387ba0e6c05e8113029516de67c823c892302f424845a3861609220b7c26b02dd041e29481068b3f057c2cf845f0a06047a2cfc15f08c1076e00981db0dc9167605580a9063a00122abc557046d0f6e28383da8b0711c41dd458188c605a22b7c53b0a7e1fea2b3c0910775155e374823a89cb1bf401e44a18a52139223cc4630a690f4617a84788297052c1e883dc892310cc437814a87bb0fdc232838982d203b42304367815202b4248432d807e10620a9c3b702a60eea169c1d303b905b61fb816c8403149419641b78ade344a0b6c5070a4e1fdc2b3414f88e20eda093c31b0181016e02d88510fbe049c42a873b101a09ac428830b0a2e211c0a7816d107e04fc21e87711076047410087ad058e06dc3c94201901a053c39d816d107e149c235865682db09ac1858145087a20ec24083f31895053e39d826b061620dc0a7883f02da1eb410082d30ee20f7414385bb0b9633cc104814303fe080c32f884f034e0e22169c2d305fb0b144b542d3829e20fc23182ff0a4e14d4277816d0f5a0c2c28b87870b76300c2e58cf3028611740bbc4770a7105b60a7883f08c6149c32b414f84d6145c0a283f119e6173c30284a71095049e02d885110aa0c0402d87df101a214418588470dc611bc34182c505a61eb4093883f02da141c23f884f000a053c3b88793040621320a7c50708fe05646828c6118fe053c67b803d01261f8c314412790a2203434182d30f5a0b143ef830b024e1dc42ab8793028616ec32f85c7049220ea093c5270d6e032c277812704ae0c720b6c05b106e203434182d30f5a0b1441f82e700b60b4c080c1030f59016e2ce853b0b060d9c407805b1a3a0404184873d0a2226742de844b02da1eba080c73d0202203a016c177005a05e2080c26b087a20f437b85c90b7a112c0e987ae80b73474424873d10721284184810102da1ebc3c384af00b6170c42083470c1220d417e88c910790bf6241881282db0bf40b644a18e7a20e421f859f10ae173c25081010b0221042068483068e204c41a459f8286051432f884086cf0d9c2cec53b05961f821b3c367099f14ec68e436786ce160c29d880f000a0c24180846f05a61ebc267843d1079133e135811d0dee248c2e480fd099d0d9e2c1853b06cd165e0ff818886cf203c41c83670b230c24002436784d60b4c3d786f3095e040c41e88410506197c2dd814306cd162e183809308ea06322c1c53b0fc115fe29d8848843b072c10e424b86f6092a2b8c0ff065d02d628380b4820f05642838473020d0a4e149894c820f0bec083456f828a268a2adca81165a089c59b443587e6147416384348aaf20341ee8cce8aa70fd4220454189160afa1eec7ad03ae1dc20d4c1a90315001e00383dc865b001c19641a1800e0682015c0070055078600381e084ef001c13b450b800e168a035c00700d5122e003848a8a03001c32d44e9800e239a01ec0070079030600380c08053001c01443fb800e0fea272c46f05f6032c23f80ae871320cc41d884b0e761464253838889b7075c10d4337866e117a268c6f51339133e2e687030315132e1f8810309c9131e082864905ce180416285cb0f360c2468844b1906204042c144af82060b1c17344a1828a20c4326885685b70c2416d434988ee1a7a00cc3490696006224dc0070f120584309839305d2068401e808b06c9123e10889330061027604e8687008a1062234c21f1859112641b829d108d006600383510f12058400c443986f6150219ac007066910de66885ec8403080441b416388ce0e4c309845f181e100c0b140eb81d6049220fc41f0249041e23f810681c30404070400d86e62e6a003c007058a25ac0e9800c886b0474132898a88671194335443189061a72211c9370505106e18380930479103e25380e080bb189431785cb0b5e171402e430f8a760c3a0abc1570f6e0d043d842eb85f20baa153c50f054d0ed61da84c687ff0f4c01843e983661cd21f2c41702190aee2f08c6f05750f7603d8422879b) (ReplayFast.packedGroup 6 0x542125c1d3059a1caa11fc04b03b908ce1808594811f023c1c54019803206f2116cca9007503ee20080fa817702ec67141b9804609cc0f3854a834716f42e681b880c3074c0d182c50d0601820d1c061034608b403081a303b20c3a116c09308ea0cec35b856d0d25079627986f883b3204c1528005007a023c00d406b87fa01aa0dccd13047e3442071cd2501c6062a0d7c1af19f9068e03081a30a0e0c04239847f000a1b7c2ec81af817e33620d1c44300c2068c18086df12760014272869e8347018418086df1276264c0b2853b034615bc29186550b7a275c35241658a4a0c042378005019613bc27584d702ca0a7c046842c82cb11bc07080c1038e06a40d888cf06d210ea030c1d30d8601820aec2ff04b904ee11c846d0726097461683bb0092024411981a703420574015401987ee0064616406183a614ec0b281b903ca04ec17f894302ca11c4283853f067214d408a882300c2076444c413b837205944a1813b045a07940d78642845b14ec0f281a28457092c2c241e582ca06e42388507027614ec0f282ff0bda176423c822b045a099428882a303a211c4254826f0312170432281ff09ce0cfc469422d8a0e17b403082ff08f211c42ec87dd0e6607643fa422b80c21cbc3d287c303b305140ec81fb127107960dc81e5087a08ac287851105361d92115c1b902760594238822a837306e411686a509be0ce2116c457037308b40f2813b0a761fac13289bd03721dfa116c1e5027614ec26f873303721c9412c873283cb059409d81e508da08ae291840b0ca906e618f836f04de17020d7c9bd0a7e115209dc165035e04ec23885071a1e15d209dc1af045a04ec29d888109be1d62072c52508da03942ba84f109da06e209dc53b02ca08ac09d42a783a2165a12ec4670726150c277845b0ac606ac2b3802a845b06bc36681650e5608ae49e82ff08da11fc27884ed09b206e435b825d102506f623883f7072605040b4833f0046130425a41af837a0bc41548165037a250c29d843d054e08ac2918655035e1db411687828537075c14d41bd85521b3422b81650a7607943d0899d12861e94313834f0f8610f43df83f3037a129c3e7434f9286050419f832f92de1f3a187c2f108ad0aa6187853b05521c9426f877e855314ec0d78655065e0aa426f87ea865f06bc32a82a90e650c3e29d81e50f76148c32a86970f5d0bc629d861b03ae0c3a115c7250e5e1cdc153822a85930e4c23442a1901610fa137c2ff0dd900c61c98031074e13fc24d41b98422166c1ff85dd00d505960e981b8804b09bc108864f07320bc4012816483730b2416681b880bb017449741b9859206e403181d1054214ec3f342c983721a1a154c5110a4506e629d839d0a760aa40dc82c8861f14fc2b7826512ba22aa0dcc06303a20c3c40186d30b8218ac0dc84bc861f232c31785c501fe0a22164c53b0f5e018c0e88343097a18ac32c81e50a450aa645b82cd116e14ec03181d10e660a861328511069d08b607f850f065d08ae0eb83cc81c302ec015406380c60384187412b83a61f3a070c12b01c2018c2fc896b058a0b4407f839b0add04ae031853b025614ec03180e10a7e17e43c781d7010221141a1897304560aa4312862f07c218c42d785c5045a127413085b519a622ac310850d06a9068e29f87c6827714fc2fc86a50592137a070c1d30e56018e35080e104da04ec0ab82c5059a068c29d87af0f6a1efc35987cf06860d84312862d094e18c42f484c300c60de209dc0e10d4209b421e813b02af0b341ad413b859a14ec18f87bb0f6a103c3e740e18d420f4413680e1087a068c09d835b0a761d4c2b8882682771a8413680e1087a13440d186c481c31a84168826d021a0384360834d160a055c29d813a81c31a8426882d104da0a8407044d185a225aa150c34d021a14ec18f8aef160a13440eb82a10edd0386350826d0a761eec3da80e10e5d175e2eb86cc8d43074c35086c38a760e72350c6d70312264c17f852311c219542e685bd0c4e19640ff81d30a761a8436186ed041220b411a831f0dc6084440387590f0e2202371c36f0fb9184e1fb8612891f14cc24746d783a61b5c36fc9930d8b148c32a86270a761acc0d787970d8a1dca36bc9930a4619542de853b0d411b161ac877a8d87074c359c6b30f9d12463ec84908d67074c3da83590f5d1a863a987cb07f21ffa343c53b0f6919be29d831e8be3064407685f0873300c41ff8398873f11ac1fb8113073e19ba336c5070a4a17b209dc66d10f5026e343813b013610cc33d469d8cea25ca344c72f01021ed2340c07900fa117a097c12f164510c628f8463055610c233ec2d10f3519ee23584a3087a0c5a337c113086519b608184d0884f109c251466b86261542218c4630861137e08284d189be1d0c2914113814e044a164c7c705921fea1cec2cd0739038607084dd09a11176231845c818f223444d88b5018e218a330c86311360dfc45a430d838a0c322c0c361097d0e7e1cf87d90b01112632684488cb7196c45a42d787ea0b5a32ec4bb11de129c45d44c987822baa04ac6fd01290e4619a8391005106fe0df8384872f00a41cb81a0898312942644355894e13020dfc4ff0d8500360df866f06ee00320bfc17f025e0d5232bc895023a2022013c8190e3a009c32b465b904a080c3c8449187f6))) (q (ReplayFast.packedGroup 6 0x51a087c83d0a7620ea076c53b0f460c2c3cf40e98a76078c3b3404b83220634076810e808f070c02582e111ae011c0c7814908e6110a025c25111e60bec0744047831e012c0238672831f070c16941858afe200440587ef08ce04ec3b384a308ee1f7c1b0818f0c4a1ff4465816383ae058a0c1c1d70305058e0e9879e827b00443024125955a27341b98aaa81d728245b8837516d9036655689cd06ea2ac2053c185007e029c2a0409b813e110404d8cf901b20b444b5831306360ca43418533025602b406186fd00d20db4251843f062e07e41fb80eb024a178c35782ee824b0b44341861309160afc27a8019052e073c26a8017072e116403184f9038203f409282270c1e156c02b8621048e0c8c669819d0b6a32b412f8bdb078a2f5a092c2d10f221d84130876a81d70fdc30182b7024a03ac3c481b90921026e06c82d112d60ca434181fd0a6608bc09586fd0946036c21f8317013603d434d40d983e610fc23582d112d61a0c09580db01b2026a052ccf700160cb200cc1d30032029435a82cd0e2502960e980a481bf261c06f837506ee2fe209ac51f0459029617e80a50032055a07dc27501f504ae01e84a2814b006416280a502561a0c21e83d10e121f2441282670ea221e40828791021a10c444d8167099605145688229096104ae1e88019104a0b1405286830ea222343c887c90e12211c4598519025621e41f781050812181c30085f50c1a0a444b684ab08ee22d445c84891136118c0b1833710c6112421c412b8032211c44682c511660d8405286830ea21e443e4870901fe036404d88630102000c05380eb06d62a0c09a8a9a81b311ac384868301b2092a052c019089502860ee804f0da9025643e81050ea9017e1e983b880bb000c1e0822915ed011603b800f00f6007c02f86a903ba132200cc1d30032011403c841d0db6025438d893d09521aec02f86a90436017407e81030d1e1bc418082f2812b24f40e986bb014a003c00f805f0d5207741c284a5043633dc09e83b0808b0b144b582c501421a0c0e98019012a06d421e80fd025621d4022827f01fe1d6c3aa873b0e9209c42c0417781fe1c8a095c683087a11ac38483d1005619ec309843301b2026c1a8804301b50256162896b058a02840e98019012a04ac3668327008a1ee42ef87ac808b1c24341846b0632074c3b083d10f5a08943d98343008904ae0e987610faa1c2434183d1064e1f343d683090a2600ac1948533094611dc29c86690c4e1a5c465896f0f7204ac0de867a812b0b140508019012a0f443b5882f064e20a4184851303760ca4334853302ee128a04ac2c501421c241e8801904b20c9c1848319012a09bc0f785c10b7618ac2e582090a0a1a0c32e829d08da089204ac3190612099c38483d104ba07bc2e085bb0c56172c688846b0d06074c1128269073e051404a878484bb1a0c21e846b07a21c240e98225073e0972137c1d70ee21df42ef879884d3232c3aa425d83ae098c3b887810be61e1425383f30af9096600c82c501420f4434181d3064e0c241948533094611dc130843f086209bc12e81ef04b2086c2dd84dd0aa909760eb82630f3a1dc43be84a70a260d1412e426187a20c9c1948533094611dc184843d04c207bc12c85bb04e21552130c43d065214cc251847703a6075c13187710f02129c06c8361031e1de4312869884b320bc12c88bc81430284221422d84ea1a420e5c41f18720492050c3d10142006416281ca8403029c14c41cb8d06074c4b581cb0e561d742fc86950a7a017441040f3847608f40e1866a81430b1413980a107a21c2407984710a0e11fc17f84ad004e00ac116836708821bfc100420d8f1a06cc39140f392860fdc3c4839307ba0f5409f858319ce04c2050c2c50e120f4410682730a0e0b1422083f510ea25ac00c81d3004e1cac2fc83ab0d2a00ac1b386670186149426280a1094a03ca106c2c50e1209cc23284c50a0e21d418c8441063a030423f80c30032074c17f872b0bf20eac34a80f3094e0542079c08103ae12dc079862f0b5e17141e7824104c216cc65b80ff050e07bc134820c84e7141c239830108fd08b6034808b01b5079e242838d066d072e3ce88bf0eb61f5402e882e81b3141c35886830cda0c9c40981cb007a0fdc1c987890712160c30180d90261072e38484a30cf608b20e2c52504e6079c0e281cb066109be3e0889f103a1e1425384da84bb0fc432581a504fa181c31584b880bb075c02e4259894e086a125c22506320c9a112c6fd01820f4c01d4151872a22f2095c1d709661ecc34c87ac812b20743e0867f1141011636684cd11a5006604a82fd0032003c00f81d303ba0a94022409589260062022c23900c500660e980190466011429d82cd0e5e1f0c3dd88310c0e18ac3d78345065d0116119801904960bf404a82cd0a76120c08683a5063e204c0224095849608cc00c82fd059a14ec08683a5063e1efc3dd80450542175c3d7404580c617bc344800280330b34125846b05fa0b14119843d07b614ec3df83a50e5e1e9428780190f8605141f980450d9a0a4c3da87af0f9e102c1b08633044901163df812b02a2135c3848495102500663d2804500320e7c366820311a6025419f8c1880331efc09587af02a20cf400c41518f5e0cf43594045802a0fdc3fb806305160d2c0a080d5008a) (q (ReplayFast.packedGroup 6 0x8c008827904ee047c61184e9012208f41df80110a4e0572018c4670d0200c4233852705f205ec22d4031806200e404c418585f208ec11e83bf041e07820b3c1d30f921d3c16283270032317c0e986bb02ce1cac095c46d0255059e00b801903a61e7c3ea87a3061609ac28b816702da0d641b186251806172c679814307da1f5429c872b08ee111c22e87c08303074c3954115860208ec19d820f022905e60c287f282df0064361416d831e1eb20b3c0190f660b1c3f2416582ca0b1c16581d30e59059600c8731059a074c393404b99f2012a0aec4150fad05462558147840609ac0a3405d8a1a01720a6c3d919b10456174855082270d7406985b081cf066407340f184ce075c49782030546189416285cb029a0c8204ac41b04a61a4a044c1950a89005e45e839501e220a4089801705d2054426b88bb01120f4c08a81d30f9a14a417f8235074221f404a889f0c920574303401782a2135c45d80ad011203c441481d30f9a045400b880104ca0bfc0c4855703a2250c04a82870b82057637688b282a30224078882902260bfc66c8211046e046e0fb896a822b022407888290a52056443e81d30f9a005c400884b11660b1c1a2828503a201440c482131175044e35b808881f705841cb40f1836603c444f8089022603ec292815910fa005c4a3880082271d54089887d01e2227c0a2808903a6131c3e64113811203ec336815081e3022417f80f1022a21f2078c1b3011203ec38b827b02ba22f4078840501121c5c0b2839481e322f4459840503020254078860b081903c600b880104d602242e285d5050e0a9c07840fb836622ec07d887d1166212c00b88010d5a05bc31740fb802e0b5404481510a0e06bc2f6408982a2046c3aa81d30f9a22cc13180fb1176022443e870b068a212a044c0fb1176074c4598795002e20043e6846b022610f44478167113e02244a1882882cf14741f9849e822722cc07d88bb0952074c131879502361d5443380810226227c1bf89130841044e3ca811b0eaa219c23588b301f622ec25481d304c6005c40087cd04ca10f41fb8113111e027443285a90a420f3c103816d0fda047411140fb83a622cc131801710021f34132811b037220a407d8867033a10f40b340fb837220a40e988b304c6005c40087cd04ca046c3aa81bd0382227c0a281c302f20fcc07d41c381fe1d520e0c1b91052074c3e6811b002e2004405816682f30a1c2dd85c30c22161c2298179005b00b41bd807f077906f60e987cd1166098c08d8755002e20041328095050e16ec2e581b9095a20a416488bd113e051467941b983a622cc13187cd02360bd40dc88670c2e21f404a801710021e2c42541b985ea074c4598263002e20043e6826502360674283846b08fd06761d1887d012a060414389770b8612ec30481de82d716fc1fc4167911e1d5416383f90b76171c124830b1179044e3ca875510ce020423187cd07ee027408980ff0005046e0d9815103b21e5400b88011166046c2df82c70f25046e08d888f02ce05ac43e88b310ce005c40087290c1605be2e289d682d7054423783010a0e11fa0b3c5cf11661e5445d819d015e20a208dc8b304f6098c0a8811b02ce21f40b5801713ae20020b5c5c10b8618ac30487390975059e21e8150823710f40c040fb887a223a044c79504061f3413283f70952098c43285cf0c7208ac0b7401781f60f444148755002e219c0e987cd04ce059c08d85bb0b96170c2c38089028a227c0a18717117a14f4454865f0135059e3aa81d301fe1f3208dc11b0f2a0f4441481d30f9a099c00c828103ae22ca08dc3d11052074c3e68267002e219c3aa801901fe344c2dd85c30b96161c0448143028a227c09f887d1256223c32f815081130b6c0dc401783a6022429283d1105200643e6801705fe046c44f83c910fa0254173411b802e022438b815c802f0f4441487cd04ce22cc04487550032098c68485bb0b96005c0ff85e10b260b640a181450612227c23383930f12249422f84f70a06100c161401781120f4441480190236227c0d3801702860f54667830905a20af208dc01907a220a43aa8d090b86161c04483d11052051407f8983004222a2044c01907a220a445d81d3011222cc3ca82030f9a098c4cb86cb1a11022635b831b01120f440b5882911761e5410188bd0eaa1c5c37e8cd9007a0f4c01d811b08ce11b444f8167115211ec5b3416b86361c5c18c83090eaa0f4441480190bba062406081d1007a0f4c08d8ccf0365046e0a18145089a227a044c8bb07a220a40ff81bb0f9a022418482090ba218ec4cb88b281130f4404488bd0a7a22a408d816a81130f440e482d1064202243cd852d0a6208720ddc2cf04da070c2a88326837305e404086b70f2906ce0e987cc833b099c101859105b103ee1688682813f074c3d6405d8a36144c404404584ca1ff201ac05d0991004e0098034803700f403b801a80430b444b581d305a21a0c010809b087a04341e8809f063610c40b380fb0a3e00ac19485310a66128c2138d27038a01140fc869b01b501160e9810d003201140348130808b043419a83910a16018c22481b5160900860e9801f001e007401082a5021224f40ee8239070a0d4403184ff110619e4022419186ca30741b3418f859a006416387de831b2134689414981fe06cc36741478616) (ReplayFast.packedGroup 6 0x46c0c440698052119c034805b00d6133c05d81e719b219f2035c307012603cc00240698276216a033c0670906133a033c13f087d01960b285ea80c705e4402405f904a075c3d14055860217c419d404f8fae0392023c55703b60212021c1d30001002e00580548083002c069403f801615da01ac00b18cd004e0e980128063006402d402f82ca0a12012c1d31146000416880611139008e081870e803f21e444d87c9136a1ff200ec449015e21e4330889b034a18043088349051d00460498672801f011c4ac400b8022002c0388073001e018407380190a761b742c981d30d7d0046005801103a209b4009c2d100010046030800f801614ec38a400b8e22003c38c800b0b1e18fc31e85d500221a9c17f801f00261b64377852902bd004600e8010801f004401186a700de01cc00782f50db213ec2e8847d08261c42007c0230d4e0094292800f0d1a002c038807500de14d423c846b0df615e4377402580de01cc28485070a621ae43778711002616b42094023801e1a34005806f00e60bfc33686ef0026174c00f86d901c2084401184790a1200e447d86b902c20444082890a80471b9c346807100ea01bc37d85730c3e16242d286b9004a014425281d10e220d1c210401f85fe01c403984fb05ba0b7c35c830904d603443644013801e1a34005807100ea01bc2c3861d0b4a15cc35c86fb0a1211e2007c0130016007c38c81d30d720014184846f060201b44b582c509ae008c36c800f021603f405881a90181008e108806a803f074c35c8013000a002c23784c50e22163c31f85d509f61b6408a808d00361a7a009c6a700261c640e986b90e220076037807306bd004e353800b060201bc039871103a6008435c86c9082616a42df85950f2500460e986b8801f194427d400b8e3e14f438340098e3a04b2000c7410012002c010800112420c9c2518c5f0079002e01f81650d0600240118921002203ac22180270016004c03c801f001e007403b807d075a0fec0ee802e8027008c00481650d06248400880eb004e026c384851f08860fd40e2800b0056004c06a80350721004e16b8165002203ac1fa809d0142106423f84c5015602a4061821700ca004c0218031005e1594155817f02e500be0b4814900ce04bc391872d03ae1d42009c5010341002e490801101d6110c0138013001608fc04d851f07ea105c017809d10b601040558217009e07cc053404f824a17940b8820d0c6d00be089802f029201063208254807f1a0c0048023124200440758443004e00fc009800b047e026c0318417022600bc4c483be805f00bc1b386ff021100fe22086830012008c490801101d6110c28f83f5038a028403180d5006a25541c84035824204d40f98130804724840048683088600d400880eb0aa600fc20c8327026206b405c812303fa008c027403f80260c9c11f81ec806b24840a085530149004628384428017003c181400982ca00242b58311065225ac19383010016004c247819f047e07f402082b5055e1042005c1650ad604c40d6800b05660ac415b81fd039616e4214830c801706b40918023002202e41f1400982ca07e467c8305007e0ca41938301061231bc004806300be002c03d8083006a153c0a1876b02ee194a004c0090017317c32040098012317c005400999f23064004403582ca183c01a80ff0999017e3ab8723010e1cd201fccf903f202b40088043007e01a405e805f07a60f64194892102ba128c0328063066e022a034c0ad00d20eb41938319024d02b667b80ad19b20c9a0b2c165058e0b2c0b3416582de0b3400b816f058a1a0c0b280ff059a00643fe84a70e9e00643fe87db0b2a0bfc01d821a82df05bc0b3408b8106022c39d873f0e9a0f7c5f7417b80c2112a0a4c83f0f5a203442181490e7505ce0bb876082c71a743c940e586a6012411e40e18cda0392058c0b101c1057e28385ec82bb0c040c3415387e219c4331414198be0c9a09cc6650f8904be2f38a2e82270fdc21985a1028205f43c4410f83ae34242e0863b1281042e1d4844f01fa03ee0a1865281eb208429d882281df205408e87da807700ec3b340eb85fe11fa073c3d100c103761ef83af0bee0d6206cc10b027204ba064c6f7021d02661e8880481171d5c3a5837f0e7d01ee5c08aa502ea2be2033c0d901d605cc35e403195f22bfc0778aee805f022c1df4029805200bc2338393037e069c07a84d501f6057c27f802b08b6022c0c8402f806200a4033802f08ce0bd44a186b10b3e1a1427883c7062a0892033c15b00721b8201dc1630ff900be014852708ce00bc04c84590d6200e629884f1184500a601483930d5500be28482f6805300a423385270a6a0b942b183f709ee0b8c0a9402986ca13bc06485070a12158c0b081110062339c174846700f611141d1803b076e02ac061808b01ba00e4262821500520cac017806700a604e448789171222246448a8375048a01d41e180e680cf23c446d88e311da23a403a83c300b2044a017c905119a252c4a78949005e019c21b83868073141c2af82188063119c17c80310072167c0ae823d046e0244003415d8072119c17c85270a6a00c40ae823106c9057627882f9127608ec1758091007900e601882f908ce149c22c838d007214d417c84f1023e1c8461184e90122061201cc031071e0e3422c846705f2)))) (q (q (ReplayFast.packedGroup 6 0x440038301006201ac09f87e31a0a17fc00581b10c510066180846f09a2074c0088023069a012c224857b00b1000e01b8003104a22e4225801d00321ff4185846f060201f413381a30b92007c43c8039087a223200fc44b003a00643fe806d001601f400184af1049007603e8003104a22e43a8801d10f2041400f800b028a0fc401480790a6e06da014c07d04f6059200fc44b003a21e4001882500fa099c13d801f111a120c0b2800f0bd6204c326401f80fa09ec0b2875100fa007443c810500060104412401d80fa09ec0b28003104a1d4407f8d130b76171c225826711721c4c21e888d0072026c3fe40038052112c0e987c9003a1d4407f800307a200dc21e801e803b112c00e800385ea14a4446804507a21ff422580030902019c11a846f10f215643a8404583a61f24014848105ea14a42258069018e18642df80450ea20f441fc87fc808b112c44680290a520bd445c806910c6002c45a8019039a1ff2014c44b00070114231806107ee01b4014809d0f221d44431808100da074c04187c900f6000a022c879005200dc0e984490f9217ac1e8804480f701ec036c75f0a4e01b2041c10d1172059407e87c901061ff4132836f0b76171c21e888d00721bdc41283091875020e0868713087a026a00cc4d1060211bc029806d03ca149432d82d109fa149400c82bb12e9007617d846f00ce14a40348061016e10f400e407f8602019a03ec1d30f9101ee07f875080f30414329407788da0162039c1d70511001e003840680e3001c23c406f800e0a32036c007084901ae00380ca80d3001c6034067800e11fa032c0070c69018600385d880b3001c2ba4053800e1ac2026c0070a6900fe00380a2806f074c0b2402f87d203d2012c7bd01fe1d22011c1d300c200940ab802f0a761ffc43d851100462672017c53b000e01843ff851102f611ac0e98157004a1ac4413802f0ae21d4a017c007084a33940024011800e0bfc0088c130b1631dc192402583a601841ad400b8016074c0b2802f001e001c01f8037060e074444d823703fe08f403f802510b20d0c00b80dd112e101c46988a0805f001c01b81d30f82009442c889b007e003c1a1802f103a099c24688a1080e25fa017c5291136003c01b81d30f8200fc0ac802f10e500de4bf8785009a2074003803f08de074c3e0889b00a6043c180803680a708cc01f404f800e1282026c007007e128444d40338686003a012c89b000e0094026881d009e1fcc135803f08ea0c0423f8c0f114212a402987850066173c311800f03a61f040eb88650d8e21ca029c00708ea0c0423f8094809f001c01f8475060214d40278785012631fc33e404f800e00fc23a830108fe228429a8019009a207410180f10f8206ec1678974809b001c051803e8083254c368403f802600fc020800b11361fcc132887303a6003c1a280648083002c003803f03a61d2c3f9889b008225fc0b2846b0bb2009440e80ff00020c2c0c681ff009307dc0c4404192fe1e140eb874b000e11ac3588017103a129c07f821a807f074c00587c0806f11fc450400b8a760092003c31103f6010402688e9001e001c472837111e1001e02080730a0e04f40038d27118d001e283834d00820134474805911b600dc024825b11e20d4c036804f000e090c12088d511b207c403785aa800f234447683c311b601cc2768007007e236426a84e1029a153400588e2807f01cc1d184f10a6203dc014811f1936233424b8197007d001e03985310442052c11b80350326001a027c50903ee059446f403780822304283834d0746236c297853107760ccc3eb804f11a200dc121824111aa01a446c404180820136039842b11e90106007804100a6003c283834d00e101060078041009a014e1bb837313650136038800e808301dc28384430a0e14bc342800f00e6252402089af0666096c02687d701b623fc48a806b007a05d4033404180e6252424b89b3130a033c283813d0a5e1a141d1805308ee14241bd83c31836087c2fe85fb065633a402083810706266422284c5007a06c40aa808f085e163434540778a0e04f4007807306ea253c0998d27125901d61b8800e80e714bc28384a3088501c64d289a906ea2392037c01911bd01b615680d711b501ae176895e80d3134c08b4067930a266408c88fe80b719bc0da40398a2a0c2c30a403199f219041f5400f89c6003c0098060801f00c41e8809f00b61f7c4288517001e20fc1328039106e0fc42a3860110b9016e27184a7002d00e6018803905f214a411a84ce80731dc427181d30f5a075c3ef826510a2145c018800f107e005c2538039128620dc1f888848073133c018852905ea1f7c0e987ad04ca214428b800f107e08d441b84490202054a018c05b006213443b84031901a074c3d6803100b601ac271400f813e019c3b8806909c6075c03684cf02b600a40378449069a1284007803880df141c250406d80ce1dc42718031101a016c035c06d099d01a639d80690032019c3b884e3099e01ac406806d821e0084427406b87a201a6033877109c6075c3ef805b005220cc040818f0da617042dd847d0b8e0f3c26781ff04ca24240a1837d0cbe0c24064406780ce074c0b64067813e019c268805a80cf01ac42784e300d220cc033813f06ae20dc224873b0eee0414316862f0c121714211406b8422) (q (ReplayFast.packedGroup 5 0xc00881d300f200cc01c843d004a001c047803708d6005c4b780290c4a01ac02985c700f7168c0364011887a074c01280fd053210f423584a3019a010c16887ed03f6005c00880d880f31bac07f807880e310f42358673060233e40c586030261019e254814705a201aa01cc04501fe00e2014c0ff02c600a202bc0e900ad01860398675030501463758033000500ae40986eb0006128c015846b049a022c0d286070c5607a400b400f86ea003a005c461001501261c9800a808f121c005403d8906002a015c46300150076293800a802b099c132804a80230d84007400d8dd6075c3b4400987be003a003c93d0012001c03b86b718fe024409540078d6e00040448007015225ac0248257000607fc469802304223332003c001069a0224004800703a6000c17f893d0aae07fc4698023005625ac0d681fb00b6043406289e28013110c000c4d100220bfc49e800108d608d4033806119fa318401e8813008d000635b801103a6003c17f893d000201241278071060a33e400680670c2e014426b8c5f038e0ed404b8137002a0022006c1ff0006008c469833f134e04fc35b81d5001600440e9800f07ae02fc00680df003a11ec049407183a607dc000401d92860044011800300f604e4038813f00160dfc268805502d618e41054003803a000a049c01d0bb500be00e802e804b00740124063803a018a02fc01d00bd023e00e81728077007401d408d803a03ba00bc01d002d022e00e82c0811300742244087803a195a042c01d0529020e00e8814810300743de407d803a1f9203dc01d10bd01e600e873e80e300743a6406d803a1e8a035c01d0f3d01a600e877c80b300743c64057803a1e7202ac01d0ff1012e00e87da808b00743ea4041803a1d9a01cc01d0eb500d600e8760806300743a44029803a1cc2011c75d003a008c0e986cd006220ac014800b05fe001c3ab859501fe051447086528063007401a887f0052002c1f881d30d9a00c41328037128900d6294802305fe08d43ae4031803a0262014c02305fe01c43ae4023803a074c36687990006075c011882b006e34242e0862b1196005a011c1d3003a00a445683d1100a1b3417a85290f32005c034800302ca21ac3c985c10c56008a014c01d0a7a22fa011c359001d007e1fb800a803b004c011401b88da014a008c01102b100661a0800e8023004418085b700220c0411b8d1f044215a42ae80570486022466380b30069004618081f50d0633f429585270a4a14a4110830100aa07ac0718089011a024c1188569040a33b4663801b0b4e1f8c01a83cb0b31001e268846f000a001c6308058800f006400284d10d06) (ReplayFast.packedGroup 4 0x1da4020803312ca0dba00ec1d70cee01ca00dc00503a6010c168806b03a6011402886eb00060594008801712de189431685c70c120064126846b087a014c03d8080801703b40224005808611b40058301000a06c42ff804c801711b402182d108ee074c0b2800b000e014c00b805d00361264022806b00da05141858cf3120e14e200dc003094e01740088015005217042dd862b0a8e0fc400e801b096e075c21e8068803b000c01d821b0095006e008801d003610d4041401d886a00c200dc01106de170c2c385bb0c2206dc0a28085121200b4228400b80860b44023803d0252006c01c803505a21314031801d00ee11b40e9816500220ae4013843f03f60f94012801f010e023408e800b061603ec0404035803a006c03b804305a2074c0118049006a0114036806b02a2005a024c03900860b4400d81d3007a059400880290b8218ac21f8023029e0cfc35180028073010c168801b00220dec02480390092008c00d801d00ee074c01a804500da019c00140398046074c0b280290b8218ec105800280530054141401980321032012cac513a2003c564401183a6004402d80fd08de0c040c5869f0652001402681ab0bfd004623584a301fa0044001804f00e211ac180818b054a19cc00380f908320b44002859d02562432008c04305a2))) (q (ReplayFast.packedGroup 3 0x7c001800d8e56075c008400183a60004001803700260064239800d087a191c03f872b004600544de4019806e000c21e85f9003203fc39540198c8e1cac01383e6801b00fc032810703a605940328019000600340c0801700360d1c1f3401b8206018200cc0650023001c323400d80ca1a92002c013000a007400f802303a6001c0b28011000600841b785c30c12006c012800d03ae00640344025800602241d94021800601f401d8024803b007c01081d3000e059400e8005800a074c015402780661582012c0330765007e0028812803711ac2518005800e010c16881d302ca001400d801d8006004400b84a7003a) (q (ReplayFast.packedGroup 2 0x66c395400b928611c400380130a8a01bc05a82010e3a002c00c8a15001e2dea005ca1f001e2e3a004c00900aa00cc004813902c60162000c1d302ca00040e980030026004400f800d0006250c4b0847100de2ecc00580150502170431588cb002d006601d800300ae075c02f830b0089004600081d3175e) (ReplayFast.packedGroup 1 0x18001000a1102001c0050885000602181f7000a074c00381650002000c009804300120f9c4a181fb002e0174005800d0a9202d401784bf00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22237 : (runProg 6 (evenMask 217) (s22237,get4 s22237 0) p22237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h96 h100 h104 h108 h118 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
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
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s22237 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5501 u115 115) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z6758,Z1025,Z1025⟩,(R u121 Z2125 121),Z3707⟩,⟨⟨Z267,(R Z5785 u127 127),Z267,Z267⟩,⟨(R (R Z1310 u30 30) u58 58),Z6907,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2413,Z4094⟩,⟨⟨(R u12 Z453 12),Z6092,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z7122 u88 88),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u121 Z2962 121),(R Z4650 u114 114)⟩,⟨⟨Z686,Z6484,Z686,Z686⟩,⟨Z1893,(R Z7424 u80 80),Z1893,Z1893⟩,Z3451,(R Z5283 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5570 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z6785 u80 80),Z1076,Z1076⟩,Z2209,Z3756⟩,⟨⟨(R u7 Z314 7),(R Z5833 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1363,Z6961,Z1363,Z1363⟩,(R u108 Z2481 108),Z4226⟩,⟨⟨Z535,Z6188,Z535,Z535⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z7192 u80 80),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6584 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1923,Z7491,Z1923,Z1923⟩,Z3519,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5686 u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z6840,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z3823⟩,⟨⟨(R u71 Z333 71),Z5954,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,Z7043,Z1392,Z1392⟩,(R (R Z2635 u52 52) u55 55),Z4316⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R Z6276 u104 104),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1723,Z7251,Z1723,Z1723⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z5011 u127 127)⟩,⟨⟨(R u1 Z827 1),Z6714,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1977,Z7612,Z1977,Z1977⟩,Z3568,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5737 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z6886 u80 80),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,Z2346,Z3868⟩,⟨⟨(R u1 Z392 1),Z5992,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,(R Z7073 u80 80),Z1475,Z1475⟩,(R u57 Z2941 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z644,(R Z6384 u104 104),Z644,Z644⟩,⟨Z1773,Z7314,Z1773,Z1773⟩,Z3375,(R Z5206 u124 124)⟩,⟨⟨Z932,Z6739,Z932,Z932⟩,⟨Z2043,(R Z7720 u88 88),Z2043,Z2043⟩,Z3642,(R (R Z5453 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5508 u124 124) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,Z6769,Z1046,Z1046⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3713⟩,⟨⟨Z271,(R Z5800 u124 124),Z271,Z271⟩,⟨(R (R Z1314 u30 30) u58 58),Z6918,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2432,(R Z4113 u124 124)⟩,⟨⟨(R Z487 u76 76),Z6118,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1553,Z7131,Z1553,Z1553⟩,(R u126 (R u121 Z2998 121) 126),(R Z4668 u124 124)⟩,⟨⟨(R Z700 u80 80),(R Z6510 u88 88),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1897,(R Z7446 u80 80),Z1897,Z1897⟩,Z3458,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5579 u115 115) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z6793,Z1088,Z1088⟩,(R u108 Z2219 108),Z3778⟩,⟨⟨(R u71 Z320 71),(R (R Z5845 u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R Z6986 u88 88),Z1373,Z1373⟩,(R u57 Z2512 57),(R Z4248 u124 124)⟩,⟨⟨(R Z544 u76 76),Z6210,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z7203,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,(R u126 (R u121 Z3157 121) 126),Z4941⟩,⟨⟨(R u71 Z745 71),(R Z6610 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,Z7506,Z1931,Z1931⟩,Z3530,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z6848,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3837⟩,⟨⟨(R u7 Z337 7),Z5964,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1398,(R Z7048 u104 104),Z1398,Z1398⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4363 u124 124)⟩,⟨⟨Z615,(R Z6322 u80 80),Z615,Z615⟩,⟨Z1743,Z7266,Z1743,Z1743⟩,Z3321,(R Z5027 u124 124)⟩,⟨⟨(R u65 Z849 65),Z6719,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z7646,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3574,(R (R Z5406 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5746 u115 115) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1244 57),(R Z6890 u88 88),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2384 126),Z3882⟩,⟨⟨(R u1 Z405 1),Z6002,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,(R (R Z7077 u80 80) u104 104),Z1487,Z1487⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4548 u124 124)⟩,⟨⟨Z650,Z6416,Z650,Z650⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7347 u88 88),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3384,(R Z5221 u127 127)⟩,⟨⟨(R Z969 u115 115),(R Z6743 u104 104),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z2054 u56 56),(R Z7743 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3658,(R Z5471 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5549 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,Z6773,Z1058,Z1058⟩,(R u108 Z2166 108),Z3719⟩,⟨⟨Z289,(R (R Z5810 u115 115) u127 127),Z289,Z289⟩,⟨Z1336,Z6923,Z1336,Z1336⟩,(R Z2451 u127 127),(R Z4120 u127 127)⟩,⟨⟨Z491,Z6134,Z491,Z491⟩,⟨(R Z1578 u32 32),(R Z7147 u104 104),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u57 Z3022 57),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R Z704 u80 80),(R Z6524 u88 88),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1903,(R Z7455 u80 80),Z1903,Z1903⟩,Z3473,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5656 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z6800,Z1108,Z1108⟩,(R u108 Z2224 108),Z3784⟩,⟨⟨(R u71 Z325 71),(R (R Z5852 u124 124) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R Z6996 u104 104),Z1379,Z1379⟩,(R (R Z2556 u114 114) u115 115),Z4276⟩,⟨⟨(R u12 Z549 12),Z6224,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u65 Z1689 65),Z7212,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3206 126),(R Z4964 u124 124)⟩,⟨⟨(R u71 Z751 71),Z6632,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,Z7533,Z1957,Z1957⟩,Z3545,(R Z5367 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5707 u100 100) u124 124) u127 127),Z88,Z88⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6860,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R (R Z2319 u46 46) u61 61),Z3854⟩,⟨⟨(R u7 Z341 7),Z5974,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z7057 u88 88),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u119 Z2758 119),Z4384⟩,⟨⟨Z623,(R Z6340 u80 80),Z623,Z623⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7295 u80 80),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3333,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z864,Z6731,Z864,Z864⟩,⟨(R u71 Z2018 71),(R Z7673 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3594,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5759 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z6894,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2391 126),Z4056⟩,⟨⟨(R u65 Z422 65),(R Z6010 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,(R Z7090 u104 104),Z1498,Z1498⟩,(R u121 Z2953 121),(R Z4584 u124 124)⟩,⟨⟨Z654,Z6440,Z654,Z654⟩,⟨Z1819,(R Z7357 u104 104),Z1819,Z1819⟩,Z3390,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6750,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2089 57),Z7756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3671,(R Z5480 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5561 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,(R Z6781 u80 80),Z1072,Z1072⟩,Z2187,Z3737⟩,⟨⟨Z296,(R Z5822 u127 127),Z296,Z296⟩,⟨Z1346,(R Z6937 u80 80),Z1346,Z1346⟩,(R u64 Z2462 64),Z4216⟩,⟨⟨(R u12 Z497 12),(R Z6150 u104 104),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u96 Z1584 96),Z7160,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z3032 57),(R Z4715 u124 124)⟩,⟨⟨(R u7 Z713 7),Z6574,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,(R Z7468 u80 80),Z1919,Z1919⟩,Z3501,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5671 u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6818 u88 88),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,Z2235,Z3805⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,Z7024,Z1388,Z1388⟩,(R (R Z2584 u52 52) u58 58),(R Z4307 u124 124)⟩,⟨⟨(R u12 Z557 12),Z6256,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z7232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3237 u55 55) u61 61),(R Z4998 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z6656 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7572,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3550,(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5730 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6871,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2336,Z3862⟩,⟨⟨(R u71 Z361 71),Z5982,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7062,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u120 (R u119 Z2855 119) 120),(R Z4415 u124 124)⟩,⟨⟨Z631,Z6370,Z631,Z631⟩,⟨Z1765,(R Z7301 u80 80),Z1765,Z1765⟩,Z3353,(R Z5053 u127 127)⟩,⟨⟨(R Z885 u20 20),Z6735,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7691 u88 88),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3610,Z5424⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5777 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z6901,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2402,Z4084⟩,⟨⟨(R u65 Z431 65),Z6032,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),Z7108,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2957 121),(R Z4618 u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6468,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7403 u80 80),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3437,(R Z5266 u124 124)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6754,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2117 121),Z7800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3679,(R Z5492 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5502 u115 115) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z6759 u104 104),Z1032,Z1032⟩,(R u121 Z2128 121),Z3708⟩,⟨⟨Z268,(R (R Z5788 u124 124) u127 127),Z268,Z268⟩,⟨(R (R Z1311 u30 30) u58 58),Z6910,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2428,Z4096⟩,⟨⟨(R u12 Z456 12),Z6104,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 Z1544 126),(R (R Z7123 u88 88) u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2963 121),(R Z4654 u115 115)⟩,⟨⟨Z695,(R Z6500 u88 88),Z695,Z695⟩,⟨Z1894,(R Z7428 u80 80),Z1894,Z1894⟩,Z3454,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5571 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z6786 u80 80),Z1077,Z1077⟩,(R Z2210 u44 44),Z3763⟩,⟨⟨(R u7 Z317 7),(R (R Z5837 u124 124) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1364,Z6965,Z1364,Z1364⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z4228⟩,⟨⟨(R Z540 u76 76),(R Z6192 u88 88),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z7195 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z722 7),Z6592,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z7495,Z1924,Z1924⟩,Z3521,(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5691 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z6841,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z3830⟩,⟨⟨Z334,Z5958,Z334,Z334⟩,⟨Z1393,Z7045,Z1393,Z1393⟩,(R Z2637 u52 52),Z4342⟩,⟨⟨Z599,(R Z6304 u80 80),Z599,Z599⟩,⟨Z1724,(R Z7252 u104 104),Z1724,Z1724⟩,Z3317,(R Z5015 u114 114)⟩,⟨⟨(R u65 Z843 65),Z6715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z7620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3569,(R Z5396 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5741 u114 114) u124 124),Z141,Z141⟩,⟨Z1235,Z6887,Z1235,Z1235⟩,(R u126 Z2377 126),Z3875⟩,⟨⟨(R u1 Z396 1),Z5994,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1478,(R Z7074 u80 80),Z1478,Z1478⟩,(R u57 Z2945 57),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z646,Z6392,Z646,Z646⟩,⟨Z1787,Z7326,Z1787,Z1787⟩,Z3378,(R Z5207 u127 127)⟩,⟨⟨(R Z938 u20 20),Z6740,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2048,Z7735,Z2048,Z2048⟩,Z3645,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5524 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1047,Z6770,Z1047,Z1047⟩,(R (R Z2161 u46 46) u58 58),Z3715⟩,⟨⟨Z286,(R Z5801 u127 127),Z286,Z286⟩,⟨Z1322,Z6919,Z1322,Z1322⟩,Z2438,(R Z4114 u124 124)⟩,⟨⟨(R Z488 u76 76),Z6122,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,(R Z7132 u104 104),Z1566,Z1566⟩,(R u57 Z3019 57),(R Z4670 u127 127)⟩,⟨⟨(R Z701 u80 80),(R Z6512 u88 88),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1898,(R Z7447 u80 80),Z1898,Z1898⟩,Z3469,Z5294⟩⟩,⟨⟨⟨Z35,(R Z5582 u124 124),Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),Z6794,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u108 Z2220 108),Z3780⟩,⟨⟨(R u71 Z321 71),(R (R Z5846 u115 115) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z6993,Z1375,Z1375⟩,(R u57 Z2518 57),(R Z4251 u127 127)⟩,⟨⟨Z545,Z6212,Z545,Z545⟩,⟨Z1659,(R Z7204 u88 88),Z1659,Z1659⟩,(R u126 Z3198 126),(R Z4946 u114 114)⟩,⟨⟨(R u71 Z746 71),(R Z6612 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7516 u88 88),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3531,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z6850,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2313,Z3839⟩,⟨⟨(R u7 Z338 7),Z5968,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1404 12),Z7050,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4364 u124 124)⟩,⟨⟨Z618,(R Z6326 u80 80),Z618,Z618⟩,⟨Z1756,(R Z7267 u104 104),Z1756,Z1756⟩,Z3322,(R Z5034 u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6720 u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z7654,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3589,(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5748 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1248 57),Z6891,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2386 126),Z3887⟩,⟨⟨(R u65 Z415 65),Z6004,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,Z7083,Z1495,Z1495⟩,(R u121 Z2949 121),(R Z4552 u127 127)⟩,⟨⟨Z651,Z6424,Z651,Z651⟩,⟨(R (R Z1815 u100 100) u115 115),Z7354,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3385,(R Z5233 u124 124)⟩,⟨⟨(R u84 Z998 84),Z6745,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2055 u56 56),Z7748,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3663,(R Z5472 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,(R Z6774 u104 104),Z1060,Z1060⟩,(R u108 Z2173 108),Z3722⟩,⟨⟨Z293,(R Z5812 u124 124),Z293,Z293⟩,⟨Z1337,Z6926,Z1337,Z1337⟩,(R Z2452 u127 127),Z4192⟩,⟨⟨(R Z492 u76 76),Z6138,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u96 Z1580 96),Z7152,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z3029 57),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z705,Z6544,Z705,Z705⟩,⟨Z1905,(R Z7461 u80 80),Z1905,Z1905⟩,Z3491,(R (R Z5302 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5661 u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z6806,Z1110,Z1110⟩,(R u108 Z2225 108),Z3786⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z7001,Z1384,Z1384⟩,Z2570,Z4286⟩,⟨⟨(R u12 Z551 12),Z6244,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1692 65),Z7221,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3209 126),(R Z4965 u127 127)⟩,⟨⟨(R u12 Z771 12),(R Z6634 u104 104),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1959,(R Z7534 u104 104),Z1959,Z1959⟩,Z3546,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6863,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2320 u46 46) u61 61),Z3858⟩,⟨⟨(R u7 Z342 7),Z5976,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z7058,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u119 Z2761 119),Z4388⟩,⟨⟨Z625,Z6352,Z625,Z625⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z7296 u80 80) u88 88),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3337,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨Z869,Z6732,Z869,Z869⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7675,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3595,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5766 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z6895,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z4060⟩,⟨⟨(R u65 Z424 65),(R Z6012 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,Z7101,Z1499,Z1499⟩,(R u121 Z2954 121),Z4590⟩,⟨⟨Z657,(R Z6452 u88 88),Z657,Z657⟩,⟨Z1822,Z7364,Z1822,Z1822⟩,Z3425,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6751,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2095 57),Z7776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3674,(R Z5486 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5562,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1073,(R (R Z6782 u80 80) u88 88),Z1073,Z1073⟩,Z2189,Z3738⟩,⟨⟨Z297,(R (R Z5826 u114 114) u124 124),Z297,Z297⟩,⟨Z1347,(R Z6939 u80 80),Z1347,Z1347⟩,Z2463,Z4218⟩,⟨⟨(R u12 Z499 12),Z6158,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1585 96),Z7174,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z3033 57),(R Z4716 u124 124)⟩,⟨⟨(R u7 Z714 7),Z6576,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1920,(R (R Z7469 u80 80) u104 104),Z1920,Z1920⟩,Z3503,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5678 u100 100) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6823,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,Z2241,Z3806⟩,⟨⟨(R u71 Z330 71),(R (R Z5864 u115 115) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,Z7037,Z1389,Z1389⟩,(R (R Z2585 u54 54) u58 58),(R Z4308 u124 124)⟩,⟨⟨(R u12 Z558 12),Z6264,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1701 65),(R Z7242 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6664,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7582 u88 88),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3563,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5732 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6875 u104 104),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2342,Z3863⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R Z5986 u88 88),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7063 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R u119 (R Z2877 u115 115) 119) u127 127),(R Z4416 u124 124)⟩,⟨⟨Z635,Z6374,Z635,Z635⟩,⟨Z1767,Z7308,Z1767,Z1767⟩,Z3357,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u84 Z891 84),Z6736,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2031,(R (R Z7692 u88 88) u104 104),Z2031,Z2031⟩,Z3611,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5778 u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,Z6903,Z1288,Z1288⟩,Z2404,Z4086⟩,⟨⟨Z436,Z6054,Z436,Z436⟩,⟨(R u126 Z1536 126),Z7112,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2959 121),(R Z4643 u124 124)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6470,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1871,(R Z7404 u80 80),Z1871,Z1871⟩,Z3443,(R Z5267 u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6755,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2119 121),(R Z7803 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3689,(R Z5493 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5504 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z6764 u80 80),Z1038,Z1038⟩,Z2136,Z3710⟩,⟨⟨Z269,Z5792,Z269,Z269⟩,⟨(R Z1312 u58 58),Z6911,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2429,(R Z4100 u114 114)⟩,⟨⟨Z459,(R Z6110 u80 80),Z459,Z459⟩,⟨(R u126 Z1545 126),Z7129,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2964 121),(R Z4666 u124 124)⟩,⟨⟨Z696,(R Z6506 u88 88),Z696,Z696⟩,⟨Z1895,(R (R Z7438 u80 80) u88 88),Z1895,Z1895⟩,Z3455,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5575 u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z6787 u80 80),Z1079,Z1079⟩,(R Z2212 u44 44),Z3775⟩,⟨⟨(R u71 Z318 71),(R (R Z5841 u114 114) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,Z6972,Z1370,Z1370⟩,Z2507,(R Z4246 u124 124)⟩,⟨⟨(R Z541 u76 76),Z6200,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R Z7196 u80 80),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4936 u127 127)⟩,⟨⟨(R u7 Z723 7),Z6602,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,Z7498,Z1925,Z1925⟩,Z3522,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5692 u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z6842,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3833⟩,⟨⟨(R u7 Z335 7),Z5960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1394,Z7046,Z1394,Z1394⟩,Z2719,Z4356⟩,⟨⟨Z609,(R (R Z6308 u80 80) u88 88),Z609,Z609⟩,⟨Z1726,Z7259,Z1726,Z1726⟩,Z3318,(R Z5019 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6716 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z7633 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3570,(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5742 u114 114) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u57 Z1239 57),Z6888,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2380 126),Z3880⟩,⟨⟨(R u1 Z398 1),Z5998,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1481,(R Z7075 u80 80),Z1481,Z1481⟩,(R u57 Z2946 57),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z647,Z6404,Z647,Z647⟩,⟨Z1791,Z7337,Z1791,Z1791⟩,Z3380,Z5213⟩,⟨⟨(R Z940 u20 20),Z6741,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2052,Z7741,Z2052,Z2052⟩,Z3649,(R Z5462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5530 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,Z6771,Z1049,Z1049⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3716⟩,⟨⟨Z287,(R (R Z5805 u114 114) u124 124),Z287,Z287⟩,⟨Z1326,Z6920,Z1326,Z1326⟩,(R Z2448 u127 127),(R Z4115 u124 124)⟩,⟨⟨(R Z489 u76 76),Z6124,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1574 u32 32),Z7139,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u57 Z3020 57),(R Z4672 u127 127)⟩,⟨⟨(R Z702 u80 80),(R (R Z6514 u88 88) u104 104),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1899,(R (R Z7448 u80 80) u104 104),Z1899,Z1899⟩,Z3470,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5583 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6795 u88 88),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u108 Z2221 108),Z3782⟩,⟨⟨(R u71 Z322 71),(R Z5848 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1377,Z6994,Z1377,Z1377⟩,(R u121 Z2550 121),(R Z4252 u127 127)⟩,⟨⟨(R u12 Z547 12),(R Z6214 u104 104),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1663 1),Z7205,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z3199 126),(R Z4950 u124 124)⟩,⟨⟨(R u71 Z748 71),Z6620,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7524,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3533,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z6851 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2316 u46 46) u61 61),Z3840⟩,⟨⟨(R u7 Z339 7),(R Z5970 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u12 Z1410 12),Z7054,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R (R Z2744 u54 54) u61 61),(R Z4366 u127 127)⟩,⟨⟨Z620,(R Z6328 u80 80),Z620,Z620⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7273 u104 104),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3326,(R Z5040 u124 124)⟩,⟨⟨(R u65 Z856 65),Z6721,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z7661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3591,(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5749 u127 127),Z194,Z194⟩,⟨(R u121 Z1265 121),Z6892,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2388 126),(R Z3927 u100 100)⟩,⟨⟨(R u65 Z418 65),Z6006,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R Z7084 u88 88),Z1496,Z1496⟩,(R u121 Z2951 121),(R Z4582 u124 124)⟩,⟨⟨Z652,Z6428,Z652,Z652⟩,⟨(R (R Z1816 u100 100) u115 115),Z7355,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3386,(R Z5234 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6748,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2083,(R Z7749 u104 104),Z2083,Z2083⟩,Z3665,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5557 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R Z6779 u80 80),Z1067,Z1067⟩,(R u108 Z2175 108),Z3733⟩,⟨⟨Z294,(R (R Z5816 u124 124) u127 127),Z294,Z294⟩,⟨Z1339,(R Z6934 u80 80),Z1339,Z1339⟩,(R Z2453 u127 127),Z4196⟩,⟨⟨Z493,Z6142,Z493,Z493⟩,⟨(R u96 Z1581 96),(R Z7153 u104 104),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z3030 57),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6560,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1911,(R Z7462 u80 80),Z1911,Z1911⟩,Z3498,(R (R Z5305 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5662 u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z6810,Z1119,Z1119⟩,Z2233,Z3801⟩,⟨⟨(R u71 Z327 71),(R (R Z5858 u114 114) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,Z7003,Z1385,Z1385⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4292 u114 114)⟩,⟨⟨(R u12 Z552 12),Z6248,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1694 65),(R Z7227 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4977 u124 124)⟩,⟨⟨(R Z782 u32 32),(R Z6636 u104 104),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1968,(R Z7541 u104 104),Z1968,Z1968⟩,Z3547,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5716 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6866,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2330,Z3859⟩,⟨⟨(R u7 Z343 7),Z5978,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,Z7059,Z1447,Z1447⟩,(R Z2770 u118 118),Z4392⟩,⟨⟨Z628,(R Z6360 u88 88),Z628,Z628⟩,⟨(R Z1763 u114 114),(R Z7297 u80 80),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3341,(R (R Z5049 u115 115) u124 124)⟩,⟨⟨Z881,(R Z6733 u80 80),Z881,Z881⟩,⟨(R u71 Z2021 71),(R Z7689 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3596,(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5772 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6896 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2394 126),Z4064⟩,⟨⟨(R u65 Z427 65),Z6020,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z7102 u104 104),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u121 Z2955 121),(R Z4614 u124 124)⟩,⟨⟨Z663,Z6456,Z663,Z663⟩,⟨Z1825,Z7377,Z1825,Z1825⟩,Z3427,Z5258⟩,⟨⟨(R u84 Z1010 84),Z6752,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2112 121),Z7784,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3675,(R Z5487 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5564 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,(R Z6783 u80 80),Z1074,Z1074⟩,Z2204,Z3739⟩,⟨⟨Z298,(R (R Z5827 u114 114) u127 127),Z298,Z298⟩,⟨Z1349,(R Z6940 u80 80),Z1349,Z1349⟩,(R u64 Z2464 64),Z4220⟩,⟨⟨(R u12 Z503 12),(R Z6176 u80 80),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1605 u127 127),Z7182,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z3034 57),(R Z4720 u127 127)⟩,⟨⟨(R u7 Z716 7),Z6578,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1921,(R (R Z7474 u80 80) u104 104),Z1921,Z1921⟩,Z3505,(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5679 u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6829 u88 88),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u108 Z2269 108),Z3808⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z7038 u80 80),Z1390,Z1390⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4310 u127 127)⟩,⟨⟨(R u12 Z560 12),Z6268,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1704 65),Z7249,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6680 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),Z7591,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3564,(R Z5388 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5734,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6884,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2344,Z3864⟩,⟨⟨Z387,(R Z5988 u88 88),Z387,Z387⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7070 u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2939 57),(R Z4419 u127 127)⟩,⟨⟨Z638,Z6380,Z638,Z638⟩,⟨Z1768,(R Z7309 u88 88),Z1768,Z1768⟩,Z3372,Z5197⟩,⟨⟨(R Z915 u114 114),(R Z6737 u88 88),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2035,(R Z7699 u88 88),Z2035,Z2035⟩,Z3613,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5781 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1290,Z6905,Z1290,Z1290⟩,Z2407,Z4088⟩,⟨⟨Z440,Z6068,Z440,Z440⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z7113 u104 104),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u121 Z2960 121),(R Z4644 u124 124)⟩,⟨⟨Z683,Z6472,Z683,Z683⟩,⟨Z1873,(R Z7405 u80 80),Z1873,Z1873⟩,Z3446,(R Z5275 u124 124)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z6756,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u121 Z2121 121),(R Z7809 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3690,(R (R Z5497 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5505 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,Z6766,Z1044,Z1044⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3712⟩,⟨⟨Z270,(R Z5794 u124 124),Z270,Z270⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6917 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2431,Z4108⟩,⟨⟨Z485,(R Z6112 u80 80),Z485,Z485⟩,⟨(R u126 Z1546 126),Z7130,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4667 u124 124)⟩,⟨⟨(R Z699 u80 80),(R Z6508 u88 88),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1896,(R Z7445 u80 80),Z1896,Z1896⟩,Z3456,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5576 u114 114) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z6788 u80 80) u104 104),Z1082,Z1082⟩,(R u108 Z2216 108),Z3776⟩,⟨⟨(R u71 Z319 71),(R (R Z5842 u114 114) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,Z6976,Z1372,Z1372⟩,(R u57 Z2509 57),(R Z4247 u124 124)⟩,⟨⟨(R Z543 u76 76),Z6208,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R Z7197 u80 80) u104 104),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,(R u126 (R u121 Z3156 121) 126),Z4937⟩,⟨⟨(R u71 Z742 71),Z6604,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,Z7502,Z1928,Z1928⟩,Z3524,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z6843 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2308,Z3835⟩,⟨⟨(R u7 Z336 7),Z5962,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1397 12),Z7047,(R u12 Z1397 12),(R u12 Z1397 12)⟩,Z2738,(R Z4362 u124 124)⟩,⟨⟨Z612,(R Z6316 u80 80),Z612,Z612⟩,⟨Z1729,Z7265,Z1729,Z1729⟩,Z3319,(R Z5020 u127 127)⟩,⟨⟨(R u65 Z847 65),Z6717,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z7637 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3572,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5745 u115 115) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),Z6889,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2382 126),Z3881⟩,⟨⟨(R u1 Z404 1),Z6000,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1485,(R Z7076 u80 80),Z1485,Z1485⟩,(R u57 Z2947 57),(R Z4547 u124 124)⟩,⟨⟨Z649,(R Z6408 u88 88),Z649,Z649⟩,⟨(R Z1813 u100 100),Z7340,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3382,(R Z5220 u124 124)⟩,⟨⟨(R u84 Z945 84),Z6742,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2053 u56 56),Z7742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3651,(R Z5463 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5531 u100 100) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,Z6772,Z1054,Z1054⟩,(R u108 Z2164 108),Z3718⟩,⟨⟨Z288,(R (R Z5809 u115 115) u124 124),Z288,Z288⟩,⟨Z1328,Z6922,Z1328,Z1328⟩,(R Z2450 u127 127),(R Z4116 u124 124)⟩,⟨⟨(R Z490 u76 76),(R Z6126 u88 88),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1576 u32 32),Z7145,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u57 Z3021 57),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z703,(R (R Z6516 u88 88) u104 104),Z703,Z703⟩,⟨Z1902,(R Z7454 u80 80),Z1902,Z1902⟩,Z3472,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5586 u124 124) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z6796,Z1107,Z1107⟩,(R u108 Z2222 108),Z3783⟩,⟨⟨(R u71 Z324 71),(R Z5849 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,Z6995,Z1378,Z1378⟩,(R u121 Z2551 121),Z4260⟩,⟨⟨(R u12 Z548 12),(R Z6216 u104 104),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),Z7209,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3205 126),(R Z4951 u127 127)⟩,⟨⟨(R u71 Z749 71),Z6630,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7526 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3534,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5703 u100 100) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6857,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2318 u46 46) u61 61),Z3841⟩,⟨⟨(R u7 Z340 7),(R Z5972 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1421 96),Z7056,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u119 Z2757 119),(R Z4368 u127 127)⟩,⟨⟨Z621,(R (R Z6330 u80 80) u104 104),Z621,Z621⟩,⟨(R Z1760 u100 100),(R Z7293 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3331,(R Z5041 u127 127)⟩,⟨⟨Z859,Z6725,Z859,Z859⟩,⟨(R u71 Z2016 71),Z7667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3593,(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5752 u124 124) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1268 121),Z6893,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2390 126),Z3947⟩,⟨⟨(R u65 Z421 65),Z6008,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,Z7085,Z1497,Z1497⟩,(R u121 Z2952 121),(R Z4583 u124 124)⟩,⟨⟨Z653,(R Z6432 u104 104),Z653,Z653⟩,⟨(R Z1817 u115 115),Z7356,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3388,(R Z5248 u100 100)⟩,⟨⟨(R u84 Z1004 84),(R Z6749 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2086 57),(R Z7754 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3670,(R Z5479 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5559,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z6780 u80 80),Z1070,Z1070⟩,(R u108 Z2177 108),Z3735⟩,⟨⟨Z295,(R Z5821 u124 124),Z295,Z295⟩,⟨Z1341,(R Z6936 u80 80),Z1341,Z1341⟩,Z2454,Z4200⟩,⟨⟨(R u12 Z496 12),Z6146,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u96 Z1582 96),(R Z7158 u104 104),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z3031 57),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u7 Z710 7),Z6572,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,(R (R Z7463 u80 80) u104 104),Z1914,Z1914⟩,Z3500,(R (R Z5306 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5670 u100 100) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6812,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2234,Z3803⟩,⟨⟨(R u71 Z328 71),(R (R Z5859 u114 114) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,Z7016,Z1386,Z1386⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4306 u124 124)⟩,⟨⟨(R u12 Z554 12),(R Z6252 u88 88),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1695 65),Z7228,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u64 Z3221 64),(R Z4978 u127 127)⟩,⟨⟨Z811,Z6644,Z811,Z811⟩,⟨(R (R Z1971 u104 104) u118 118),Z7568,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3548,(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5723 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z6869 u104 104),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2334,Z3861⟩,⟨⟨(R u7 Z344 7),Z5980,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z7061,Z1461,Z1461⟩,(R u120 (R u119 Z2854 119) 120),Z4396⟩,⟨⟨Z629,Z6368,Z629,Z629⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7298 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3351,(R Z5052 u124 124)⟩,⟨⟨Z882,Z6734,Z882,Z882⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7690 u88 88),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3608,Z5423⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5773 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z6898,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,Z4068⟩,⟨⟨(R u65 Z428 65),Z6030,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1533 126),(R Z7107 u88 88),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2956 121),(R Z4616 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6460,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1831,Z7385,Z1831,Z1831⟩,Z3430,Z5261⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z6753 u88 88),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2115 121),Z7797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3677,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5565 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z6784 u80 80),Z1075,Z1075⟩,Z2207,Z3741⟩,⟨⟨(R u7 Z304 7),(R (R Z5830 u115 115) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,Z6953,Z1358,Z1358⟩,(R u64 Z2474 64),Z4224⟩,⟨⟨Z519,Z6184,Z519,Z519⟩,⟨(R u96 Z1633 96),(R Z7190 u80 80),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 Z3060 121),(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6580,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1922,(R Z7476 u80 80),Z1922,Z1922⟩,Z3506,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5685 u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z6833 u88 88),Z1129,Z1129⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z3809⟩,⟨⟨(R u71 Z332 71),(R (R Z5871 u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,Z7041,Z1391,Z1391⟩,(R (R Z2634 u52 52) u55 55),(R Z4311 u127 127)⟩,⟨⟨(R u12 Z563 12),Z6272,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1712,Z7250,Z1712,Z1712⟩,(R u64 (R u62 Z3276 62) 64),(R Z5010 u124 124)⟩,⟨⟨(R u1 Z825 1),Z6713,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7599,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3566,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5736 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6885,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,Z2345,Z3866⟩,⟨⟨(R u1 Z389 1),Z5990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7072 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2940 57),(R Z4420 u127 127)⟩,⟨⟨Z641,(R Z6382 u104 104),Z641,Z641⟩,⟨Z1771,Z7310,Z1771,Z1771⟩,Z3373,(R Z5202 u114 114)⟩,⟨⟨Z917,Z6738,Z917,Z917⟩,⟨Z2041,(R Z7712 u88 88),Z2041,Z2041⟩,Z3620,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5784 u124 124),Z247,Z247⟩,⟨Z1302,(R Z6906 u88 88),Z1302,Z1302⟩,Z2409,Z4092⟩,⟨⟨(R u12 Z452 12),Z6074,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z7118 u88 88),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u121 Z2961 121),(R Z4648 u127 127)⟩,⟨⟨Z684,(R Z6476 u104 104),Z684,Z684⟩,⟨Z1879,(R Z7417 u80 80),Z1879,Z1879⟩,Z3447,(R Z5276 u127 127)⟩,⟨⟨Z1023,Z6757,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z7824 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3696,(R (R Z5498 u114 114) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22237 ok22237)
