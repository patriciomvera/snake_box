import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s36000 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 8043744286519220420662) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 1130512369530224682) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317645164718) (lf 7674674288259443916838) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 24740152582149) (lf 819754091852234776) (lf 24740152582149) (lf 24740152582149)) (node (lf 105015777091751) (lf 9150548940839411433544) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 8120901689) (lf 909835983359918150) (lf 8120901689) (lf 8120901689))) (node (node (lf 50029725442067) (lf 1116992771199516700) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515697) (lf 9150611998930776129622) (lf 1515697) (lf 1515697)) (node (lf 14564368585) (lf 909801898499457032) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 7046750245) (lf 119858310889516) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 1130504670935449612) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008066820014244) (lf 6494001593950499291158) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391845))) (node (node (node (lf 1597579) (lf 918844284475113544) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 1116992771199942710) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 138000521297968) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 1071947978162110502) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 1116994970222805016) (lf 1695919) (lf 1695919)) (node (lf 3825655833) (lf 131954818023496) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 6493992579054663139336) (lf 14295916741) (lf 14295916741)) (lf 1941693)) (node (node (lf 4228112411) (lf 14630469660) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1080983764853407834) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029609626) (lf 6051225687487578062860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408183)) (node (node (lf 7046897673) (lf 9150422829054728552500) (lf 7046897673) (lf 7046897673)) (node (lf 57730333810761) (lf 1130512368188047382) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 7674755344256643710998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 119856096428122) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 138001460822078) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 972874283515314224) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 116555346771992) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1080976068272013388) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 8043600165833586163756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 9150666050922397696102) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177982670) (lf 7453232280287582666764) (lf 122610177982670) (lf 122610177982670)) (lf 3293511)) (node (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972891882211819716) (lf 1130525562596212762) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129454227529) (lf 6789149506826970382372) (lf 62129454227529) (lf 62129454227529)) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 1138794) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416622771) (lf 1116994970223198266) (lf 12416622771) (lf 12416622771)) (node (lf 132505178595529) (lf 1130525565817438282) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147447) (lf 7969930289725995352120) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 15301640216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179319744348190) (lf 9150621005030519259220) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 48934106603545) (lf 7674674271766769500168) (lf 48934106603545) (lf 48934106603545)) (lf 3490073)) (node (node (lf 1026919682161262724) (lf 8043699245025388494892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 1130507969201946632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 7969822179145682452492) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 130304007577771) (lf 8043618185729653817398) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 1130500274633703462) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 882795693897973796) (lf 15906676941) (lf 15906676941)) (lf 810742499986800684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 8855401025763917086774) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1130525563669954602) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 8781478932684030279718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017446539126980612) (lf 12080021528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 7674476113383164837896) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 936857581124190278) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897410068490) (lf 963880277192015900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 126458199326806) (lf 5033730115) (lf 5033730115)) (node (lf 1117012018962530504) (lf 972852293282758664) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3457325)) (node (node (lf 3825524745) (lf 126455380754476) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852103) (lf 1130517865075179532) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 6494019608349008805910) (lf 57731273252903) (lf 57731273252903)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 1117002668079775816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 1130514569493037112) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7231952432688632627242) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 963880277192015896) (lf 5435957261) (lf 5435957261)) (node (lf 8120639541) (lf 9150539935839179931724) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 738665112659066888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3187075)) (node (node (lf 6375858207) (lf 1117019159478976540) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 136354072559706) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853197) (lf 6789095450437302304780) (lf 14832853197) (lf 14832853197)) (lf 3506491)) (node (node (lf 10920940896786848186376) (lf 109963242962996) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99135754527527676485877828) (lf 137998776467478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870067985174806694) (lf 6493992588950267789338) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506547))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 1103500669115629636) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 7453367412465659838520) (lf 2056371) (lf 2056371))) (node (node (lf 14295670917) (lf 1026938369496236056) (lf 14295670917) (lf 14295670917)) (node (lf 9224227824150619963546) (lf 131955086458956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 7969759126551875895304) (lf 135804653068487) (lf 135804653068487)) (lf 3162383)) (node (node (lf 6778429477) (lf 7527109346167288709164) (lf 6778429477) (lf 6778429477)) (node (lf 125908377182341) (lf 16107044970) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827033) (lf 6789167508031340363788) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 837765199679471754) (lf 125356405981236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 972891882211819656) (lf 1130496975964553252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7047258185) (lf 8781397866791225835556) (lf 7047258185) (lf 7047258185)) (lf 109960491499544))) (node (node (node (lf 109960357789828) (lf 16644104312) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685058213) (lf 136351925076026) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 1130525566220091472) (lf 16174948557) (lf 16174948557)) (node (lf 16712130791) (lf 972878681561825336) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 131948912394264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 14227947604) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 3391773)) (node (node (lf 6912663591) (lf 7896161321232462676012) (lf 6912663591) (lf 6912663591)) (node (lf 118211393167559) (lf 1130517864806744072) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 1130511269750145062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 6789167522324991524902) (lf 1957999) (lf 1957999)) (lf 1080958477897957420)))) (node (node (node (node (lf 1335429) (lf 981886982677020730) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 9150566945342316298294) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1130507971886301232) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 7969876236634862157862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112159649513604) (lf 963870381587218456) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925142) (lf 125357748158536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 6493929528659879837704) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056411) (lf 1071965570348154950) (lf 2056411) (lf 2056411))) (node (node (lf 119859250946186) (lf 13690830876) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161584323) (lf 9150666042126304673878) (lf 14161584323) (lf 14161584323)) (node (lf 1558297154224209946) (lf 6051207673089068548108) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309873)) (node (node (lf 3288637449) (lf 9150666019036560490540) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 1130534357749841932) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 7453313350578433622038) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 112159515033676) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 900822187169611834) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 138001058168888) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 972870984980430890) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 13422362648) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 117661435084876) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106488855) (lf 6789149491433807593480) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 11476967587) (lf 1117024657037197340) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 126459138850916) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 6125057699778824273932) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 90067113590792198824411146) (lf 9150539922645040398388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 1130496975293464602) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274597) (lf 6494019610548032061466) (lf 7047274597) (lf 7047274597)) (lf 3424633))) (node (node (node (lf 581639) (lf 15301959780) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 1130514570432561222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 8781532985775163473976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116560313335940) (lf 1117010363385823256) (lf 116560313335940) (lf 116560313335940)) (node (lf 12685107381) (lf 8855401042256591503444) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 7453277314084833198088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293455)) (node (node (lf 125906229436579) (lf 9150422824656682041388) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777873) (lf 6789194529629104635916) (lf 1777873) (lf 1777873)) (lf 3490125)) (node (node (lf 24741897609229) (lf 1116991671688314932) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 1130512369127571492) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032777) (lf 6789194542823244169252) (lf 8121032777) (lf 8121032777)) (lf 136348502523928))) (node (node (node (lf 221195) (lf 131948911755288) (lf 221195) (lf 221195)) (node (lf 34638441930775) (lf 112163608428616) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 138003205652568) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7969885260326791331908) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 16107044888) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819341489) (lf 8486484176279750525014) (lf 12819341489) (lf 12819341489)) (node (lf 12691760790363645214744) (lf 8191237149027105013768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260711)) (node (node (lf 819750800901554310) (lf 8412679162496524402732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044291) (lf 137997836943368) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727093284) (lf 6789095455934860443670) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359067)) (node (node (lf 130303739076749) (lf 918834386655871030) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130522264866586662) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 7453277330577507614758) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 819754097556504628)))) (node (node (node (node (lf 1335431) (lf 1080966174479351866) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 8855473083357955145782) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 1130514568956166192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 909818391173873702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433739) (lf 12214255640) (lf 1433739) (lf 1433739)) (node (lf 1515577) (lf 1080973869248757832) (lf 1515577) (lf 1515577)) (node (lf 186922681647172) (lf 6272586614173472079880) (lf 186922681647172) (lf 186922681647172)) (lf 2056381)) (node (node (lf 156132597514252) (lf 1117010363385823260) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235342531) (lf 125358956118106) (lf 15235342531) (lf 15235342531)) (node (lf 122610245001371) (lf 7231799293808627335180) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 7046733833) (lf 7896026217641687826484) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 1130496975025029142) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 828744801788035094) (lf 135805726941351) (lf 135805726941351)) (lf 3457387))) (node (node (node (lf 1122437) (lf 14228217940) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 9150503897146556252218) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 1130514569895690302) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 8781478938181588418608) (lf 2007251) (lf 2007251))) (node (node (lf 1466515) (lf 13690830872) (lf 1466515) (lf 1466515)) (node (lf 34638576050203) (lf 125358016593996) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 7674593206973476683784) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 12013854883) (lf 8855247897879028072492) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 131956697071716) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 7969732107153134878732) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162439)) (node (node (lf 96218878664867) (lf 8855401024664405458996) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311039013061) (lf 1130511268944838682) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755017) (lf 828747000811290650) (lf 66527500755017) (lf 66527500755017)) (lf 3539321))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 1387139475112869924) (lf 1035930175990972474) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396716465226405969936) (lf 138001997692998) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007221) (lf 8781541992974418231352) (lf 2007221) (lf 2007221))) (node (node (lf 47832447000599) (lf 14630469656) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 9150566961834990714964) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 7010591485112017682440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 125906229436549) (lf 8486403088396713525292) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 1130496974085505032) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 8781442889593360089100) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 1351104630041640972) (lf 136351522422836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 1130522264732368932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 792723701350400036) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 112159514787868))) (node (node (node (lf 1269899) (lf 954857684640038936) (lf 1269899) (lf 1269899)) (node (lf 65425170161703) (lf 9150539933640156676168) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619411) (lf 138004682096744) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295513) (lf 8191291225207982391364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10330573028832560988168) (lf 1080962874132037660) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564849) (lf 119861129461846) (lf 1564849) (lf 1564849)) (node (lf 136903762043093) (lf 7969885227341442498568) (lf 136903762043093) (lf 136903762043093)) (lf 3457321)) (node (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1130493675819008012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260036) (lf 6493992586751244533782) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277151)) (node (node (lf 8707709976289488486540) (lf 954863183674900534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1130500274902138922) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 7010591501604692099110) (lf 131957436235982) (lf 131957436235982)) (lf 837769590141796359))))) (node (node (node (node (node (lf 286739) (lf 1080963975456096310) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 8412679167994082541622) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 1130514568553513002) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407076245678) (lf 7969822193439333613606) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 900818886352863256) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091735) (lf 117661166649416) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 6789032397843495747592) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 8781560015069509140550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738724379) (lf 12214255644) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222612656) (lf 125358687682646) (lf 104466222612656) (lf 104466222612656)) (node (lf 16711885013) (lf 7969930263337716285448) (lf 16711885013) (lf 16711885013)) (lf 3375405)) (node (node (lf 3825606695) (lf 9150611975841031946284) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964805) (lf 1130507969470382092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 6789149499130388987926) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1335443) (lf 1035937874786959432) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 12214681654) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 1130534360165761072) (lf 5436465227) (lf 5436465227)) (node (lf 132506990543024) (lf 6789194546121779052586) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 113261375733894) (lf 12482723864) (lf 113261375733894) (lf 113261375733894)) (node (lf 8120639543) (lf 136352864600136) (lf 8120639543) (lf 8120639543)) (node (lf 14832836821) (lf 6789140484234552836104) (lf 14832836821) (lf 14832836821)) (lf 1810621)) (node (node (lf 6375596059) (lf 15301640220) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 14630600794) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224362949183415074970) (lf 6125012663782550487052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359035)) (node (node (lf 10920940896786848202788) (lf 102266661453876) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933703852041) (lf 1130514567211335702) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 972859989864153110) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 1080983766665396314) (lf 13221601413) (lf 13221601413)) (node (lf 12550840499) (lf 8043744288718243676218) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 1130534361105285182) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1071953475720249392) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1080980466318344216) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1117004865827848268) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441649815) (lf 6494019600652427411464) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 1351717) (lf 8855256905078282829868) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 131956831289446) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967087313) (lf 7969741114352389636108) (lf 14967087313) (lf 14967087313)) (lf 3342663)) (node (node (lf 783720904639398026) (lf 8486529193584326639668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7969930299079227113608) (lf 137999044902938) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161893) (lf 7305658340891777351716) (lf 7584161893) (lf 7584161893)) (lf 98965106622488))) (node (node (node (lf 9195012228) (lf 1117024658312331376) (lf 9195012228) (lf 9195012228)) (node (lf 12148170917) (lf 12483117114) (lf 12148170917) (lf 12148170917)) (node (lf 16174948559) (lf 138002266128458) (lf 16174948559) (lf 16174948559)) (node (lf 7986798679) (lf 936849884542795832) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1080990361923141656) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732412989545260630046) (lf 126458065109076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426882121) (lf 7969822176946659196936) (lf 66526426882121) (lf 66526426882121)) (lf 3522841)) (node (node (lf 8412526040113556504708) (lf 8855355984270085161004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1130511267736879112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 828739304229896204) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 95119232770189) (lf 8486340043499488362550) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 1103483074916057126) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 972867686445547556) (lf 15906676909) (lf 15906676909)) (lf 837764092583575559)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 4228243499) (lf 9150548930943806783542) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 138000118644778) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211025) (lf 7969849215037097885734) (lf 7584211025) (lf 7584211025))) (node (node (lf 81000834017453136398098442) (lf 900819985864507416) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135801968320663) (lf 1026930673317609544) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569875) (lf 8781280757807751200776) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 8191327255104513048646) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 109958276907036) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1080981565830152278) (lf 5033746499) (lf 5033746499)) (node (lf 1794139) (lf 999873891047030792) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 7046897703) (lf 1080958476085968940) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874311) (lf 1130522263121756172) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 792716004769005590) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 7527172404258653405242) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1130517868027969592) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7674674290458467172394) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 109958276907032) (lf 3288473609) (lf 3288473609)) (node (lf 66524279119897) (lf 116561923440716) (lf 66524279119897) (lf 66524279119897)) (node (lf 1761367) (lf 8781388844198808289288) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 1335331) (lf 15435874332) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1035953265735155812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810645) (lf 7010456379322219577356) (lf 1810645) (lf 1810645)) (lf 3211583)) (node (node (lf 1400875) (lf 8855355988668131672116) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 1130534358420930582) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243941) (lf 6272640667264605274138) (lf 62129454243941) (lf 62129454243941)) (lf 3252619))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297862) (lf 1130522266879852612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 7674728341350577111096) (lf 1859795) (lf 1859795))) (node (node (lf 12080791684) (lf 1035945568885194776) (lf 12080791684) (lf 12080791684)) (node (lf 9224218816401005428890) (lf 136353133035596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 765686710423339016) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 16643981418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827025) (lf 7453250294686092181516) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 1417261) (lf 8855473082258443518004) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 1130500274499485732) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528037642313) (lf 6494019616045590200356) (lf 66528037642313) (lf 66528037642313)) (lf 125353654517784))) (node (node (node (lf 13422895236) (lf 16644137080) (lf 13422895236) (lf 13422895236)) (node (lf 9002857885867424759972) (lf 7896125307828606435400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 138002668781648) (lf 16174948553) (lf 16174948553)) (node (lf 16712130775) (lf 999900279326097464) (lf 16712130775) (lf 16712130775))) (node (node (lf 117659959222406) (lf 136347495776280) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015911309487) (lf 9150666041026793046100) (lf 105015911309487) (lf 105015911309487)) (node (lf 48933972287513) (lf 7453367386077380771848) (lf 48933972287513) (lf 48933972287513)) (lf 3440925)) (node (node (lf 88859811120685952352403462) (lf 8855392013067104190508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 1103500665089097736) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603338648727339076) (lf 8781559983183671934988) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227993)) (node (node (lf 130304007577765) (lf 8855337975369133785142) (lf 130304007577765) (lf 130304007577765)) (node (lf 981897982156300426) (lf 1130512369261789222) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929895) (lf 765703203097755686) (lf 62129856929895) (lf 62129856929895)) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 1035930177937129530) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1130511270421233712) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107217) (lf 7453376409769309945894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918828891447050372) (lf 100062672109592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 8855473093253559795784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531272257522516036) (lf 6789077433839769534472) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056379) (lf 1071967769371410506) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 1117009263874179100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 131955757547606) (lf 15235326147) (lf 15235326147)) (node (lf 1558295504352788506) (lf 6272568601973985820684) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 7046832165) (lf 131952938975276) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 1130488178931875862) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 7674674279463350894614) (lf 131407143526567) (lf 131407143526567)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 1117004867103031372) (lf 2483134469) (lf 2483134469)) (node (lf 16174686383) (lf 8855337977568157040698) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 1130534360702631992) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 7453313364872084783152) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 963882476215304216) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 119860458373196) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 12013838499) (lf 16107044892) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 1117018059967381604) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913148743045081579550) (lf 6789140486433576091660) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178821)) (node (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013063) (lf 1130500273828397082) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642343) (lf 6789167515727921758234) (lf 66528037642343) (lf 66528037642343)) (lf 3449251))) (node (node (node (lf 1122439) (lf 126453166194790) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 1130517868967493702) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040053) (lf 7674737348549831868472) (lf 2040053) (lf 2040053))) (node (node (lf 116560313335940) (lf 14362001432) (lf 116560313335940) (lf 116560313335940)) (node (lf 12685107373) (lf 9150548947436481200212) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 7969786148149640167432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326223)) (node (node (lf 99517413499013) (lf 102266124582956) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1130488177992351752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122060556402896) (lf 7010555458514021908492) (lf 122060556402896) (lf 122060556402896)) (lf 3178833)) (node (node (lf 26941055082509) (lf 12080463924) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 1130514568150859812) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 7010555471708161441828) (lf 61030076604459) (lf 61030076604459)) (lf 136348770959384))) (node (node (node (lf 352267) (lf 136347495137304) (lf 352267) (lf 352267)) (node (lf 31339772698647) (lf 7896161336625625464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 1130534362850115672) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 8191246189211708604484) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846103) (lf 16643981336) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 981902373625217110) (lf 1564861) (lf 1564861)) (node (lf 12691900403601495359512) (lf 882780300735184904) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309863)) (node (node (lf 1035923583015338118) (lf 8486466138791496826924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1130534357481406472) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497681061) (lf 693636812966674454) (lf 130307497681061) (lf 130307497681061)) (lf 3391835)) (node (node (lf 6936768500368374268044) (lf 9150503894947532996662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1130525563401519142) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 7969786164642314584102) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 918833289358835764)))) (node (node (node (node (lf 1597575) (lf 1116994971498381370) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 9150620988537844842550) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 1130517867491098672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124990160) (lf 8781559997477323096102) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1695883) (lf 981886979388424216) (lf 1695883) (lf 1695883)) (node (lf 3825655861) (lf 1117002666804592712) (lf 3825655861) (lf 3825655861)) (node (lf 186922882998340) (lf 6789095448238279049224) (lf 186922882998340) (lf 186922882998340)) (lf 2007277)) (node (node (lf 156132597514252) (lf 14362001436) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161633475) (lf 1035947768177016922) (lf 14161633475) (lf 14161633475)) (node (lf 120410684874907) (lf 7453160222693544607756) (lf 120410684874907) (lf 120410684874907)) (lf 3506485)) (node (node (lf 3825606665) (lf 8412535051706494795828) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745221) (lf 1130500273559961622) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 7969849206241004863510) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1035945571368353878) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 112162668904506) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 1130517868430622782) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 7305793455477668479024) (lf 2007219) (lf 2007219))) (node (node (lf 1728659) (lf 963886874261880856) (lf 1728659) (lf 1728659)) (node (lf 1414164371814629402) (lf 8855473095452583051340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 136354743648356) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 738667311682322444) (lf 14967070935) (lf 14967070935)) (lf 3211591)) (node (node (lf 102816082665643) (lf 9150548929844295155764) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 1130512368456482842) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 909811794104107034) (lf 8121032807) (lf 8121032807)) (lf 3187075))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 169328347856932) (lf 9150620990736868098106) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448525) (lf 1130534361642156102) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7674755362948341383224) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 7231952413996934955016) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 810742502000967812) (lf 8855337969871575646252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687883331) (lf 1130500272620437512) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 7231952416195958210572) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 1351106279510409228) (lf 7379535399074901999670) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385855918090) (lf 1130525563267301412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177957) (lf 8781442902787499622436) (lf 16175177957) (lf 16175177957)) (lf 9329000476))) (node (node (node (lf 1400971) (lf 963864884028997656) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 116561655005256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 5534653800828964536328) (lf 14430150867) (lf 14430150867)) (node (lf 66528440295481) (lf 936856481612562500) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1261056277933662216) (lf 1116991671687872540) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 12685090993) (lf 8486529212276024311894) (lf 12685090993) (lf 12685090993)) (node (lf 14564384969) (lf 8191246156226359771144) (lf 14564384969) (lf 14564384969)) (lf 3522857)) (node (node (lf 3288653861) (lf 117659287601196) (lf 3288653861) (lf 3288653861)) (node (lf 8486466157489772093574) (lf 1130494775330652172) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099008066820260004) (lf 6789140491931134230550) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163)) (node (node (lf 8707709974640019669132) (lf 8855392018564662329398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 1130504672948715562) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235950) (lf 7231952430489609371686) (lf 131957436235950) (lf 131957436235950)) (lf 837769595577647158))))) (node (node (node (node (node (lf 548883) (lf 1116992772206690358) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 8486466144289054965814) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 1130517867088445482) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 8191183122324250886182) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 981894677043822664) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543862660726840) (lf 7969930297422576746566) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50031738740763) (lf 1116994970222805020) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 1035945569153761366) (lf 1597507) (lf 1597507)) (node (lf 136903762026697) (lf 936823496263729160) (lf 136903762026697) (lf 136903762026697)) (lf 3391789)) (node (node (lf 3288653833) (lf 125355869110316) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 1130512367516958732) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 7969741119849947774998) (lf 61029942616135) (lf 61029942616135)) (lf 3457381))) (node (node (node (lf 1597587) (lf 109960491778120) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 1130507972423172152) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 918844280247222296) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136281) (lf 954875278302806092) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368581) (lf 7305649318299359805448) (lf 14564368581) (lf 14564368581)) (lf 1126034063100707004)) (node (node (lf 4228112407) (lf 126450951569436) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 9150666044325327929434) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810651) (lf 6272586616372495335436) (lf 1810651) (lf 1810651)) (lf 3391803)) (node (node (lf 10920940896786177097736) (lf 8855337974269622157364) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729796874249) (lf 1130517865746268182) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108012517094375590) (lf 1071939182069088278) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627))) (node (node (node (lf 1351813) (lf 1117012563684425818) (lf 1351813) (lf 1351813)) (node (lf 12148170915) (lf 8855401027962940342330) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 1130512371275055172) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 7969849224932702535736) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1117009263874179096) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 13691076684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631495) (lf 6789167505832317108232) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 3557138469) (lf 9150404810258172526636) (lf 3557138469) (lf 3557138469)) (node (lf 125908377247941) (lf 136354877866086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 747674510937079820) (lf 1827037) (lf 1827037)) (lf 3408201)) (node (node (lf 837765199746654346) (lf 8855464075059188760628) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 936859236700815496) (lf 1130534358689366042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738633) (lf 7969741127546529169444) (lf 66527500738633) (lf 66527500738633)) (lf 98965375057944))) (node (node (node (lf 109960357789828) (lf 16107233392) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685090997) (lf 9150666026733141884986) (lf 12685090997) (lf 12685090997)) (node (lf 14027432137) (lf 1130534361910591562) (lf 14027432137) (lf 14027432137)) (node (lf 7986798647) (lf 8781587028970692018232) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065692762246) (lf 1117019159478976536) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325111) (lf 1080980466318524500) (lf 12819325111) (lf 12819325111)) (node (lf 48934106505241) (lf 828737105206640648) (lf 48934106505241) (lf 48934106505241)) (lf 3195163)) (node (node (lf 1026919682631049348) (lf 9150503889449974857772) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497987) (lf 1130512367248523272) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007331) (lf 7453376395475658784780) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 130303739125925) (lf 837769593363054646) (lf 130303739125925) (lf 130303739125925)) (node (lf 981897982156300482) (lf 1130504672680280102) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 1071946878650482724) (lf 15906480301) (lf 15906480301)) (lf 837764098019508268)))) (node (node (node (node (lf 1138821) (lf 918836587893719098) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1130534359763107882) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210993) (lf 855775195645329446) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552835717) (lf 918834384642424856) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 8855464086054305038408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8043744303020015894674) (lf 6051207670890045292552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521802424) (lf 972886378143219782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 13422362652) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 1117010363385987158) (lf 13356277955) (lf 13356277955)) (node (lf 52232909840411) (lf 1071931485487693832) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 7046750217) (lf 1116987273641803820) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453641) (lf 1130525561656688652) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798886) (lf 7231952421693516349462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231))) (node (node (node (lf 872488965) (lf 981896878281670732) (lf 872488965) (lf 872488965)) (node (lf 7583703085) (lf 8043681238323460374586) (lf 7583703085) (lf 7583703085)) (node (lf 6375989323) (lf 1130522266074546232) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 828755796904312874) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1080973869248479256) (lf 5435957257) (lf 5435957257)) (node (lf 8120639513) (lf 8486466156383682871372) (lf 8120639513) (lf 8120639513)) (node (lf 52232775721031) (lf 6272640657369000624136) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 2886000675) (lf 136347495776284) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 8855473108646722584676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810637) (lf 7453178237092054122508) (lf 1810637) (lf 1810637)) (lf 3277119)) (node (node (lf 58827831877675) (lf 9150503893848021368884) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 1130493676758532122) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 6789149501329412243482) (lf 66527500755045) (lf 66527500755045)) (lf 3375481))) (node (node (node (lf 188423) (lf 1080989264223535204) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 981886980462428218) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1130525565414785092) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7969876246530466807864) (lf 1859763) (lf 1859763))) (node (node (lf 14228275332) (lf 117654858416152) (lf 14228275332) (lf 14228275332)) (node (lf 9224227823600260169882) (lf 8486466160781729382484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116066455) (lf 6789194527430081380360) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 99517413499043) (lf 837764095804915756) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 136355548954736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810649) (lf 7969759128750899150860) (lf 1810649) (lf 1810649)) (lf 3440973)) (node (node (lf 26941055131685) (lf 9150620987438333214772) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1130504672546062372) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 7969759141945038684196) (lf 8121098345) (lf 8121098345)) (lf 126453166161944))) (node (node (node (lf 1138699) (lf 109955994845208) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 918844282260521032) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 1130534362313244752) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712130743) (lf 1071957873766760504) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 868376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015844192430) (lf 131955623329876) (lf 105015844192430) (lf 105015844192430)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (lf 3490077)) (node (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 1130522262853320712) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603338648727339044) (lf 972854492306014220) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277145)) (node (node (lf 130304007577741) (lf 9150485880549023481910) (lf 130304007577741) (lf 130304007577741)) (node (lf 981896882577490058) (lf 1130514568285077542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856897071) (lf 6789194543922755797030) (lf 62129856897071) (lf 62129856897071)) (lf 11543863340)))) (node (node (node (node (lf 1138823) (lf 102263641948218) (lf 1138823) (lf 1138823)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 1103490772168654896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107185) (lf 7969885243834116915238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112161729912970) (lf 1080963973643681816) (lf 112161729912970) (lf 112161729912970)) (node (lf 9076653869361651826838) (lf 9150620998433449492552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922882998354) (lf 7969669054559328321544) (lf 186922882998354) (lf 186922882998354)) (node (lf 2056429) (lf 972891875701358672) (lf 2056429) (lf 2056429))) (node (node (lf 981886983751221386) (lf 14227767324) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 136353804124246) (lf 13624729795) (lf 13624729795)) (node (lf 122610379350219) (lf 6493929530858903093260) (lf 122610379350219) (lf 122610379350219)) (lf 3391797)) (node (node (lf 3825508361) (lf 136350985551916) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 1130493676490096662) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 7969822184643240591382) (lf 127008828350631) (lf 127008828350631)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 13691347020) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 109963645616186) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 1130511271360757822) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 7969822198936891752496) (lf 2056437) (lf 2056437))) (node (node (lf 1237139) (lf 1035940071326973976) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 1026932872340865100) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 15235063971) (lf 16643981340) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 15301689444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1576312102422429726) (lf 7010501415318493364236) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3195205)) (node (node (lf 90068884532267570048622602) (lf 8412679166894570913844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455614601) (lf 1130504671874973722) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243913) (lf 7010528444612839030810) (lf 62129454243913) (lf 62129454243913)) (lf 3473785))) (node (node (node (lf 1237127) (lf 1080990363735162982) (lf 1237127) (lf 1237127)) (node (lf 1387139475112869924) (lf 9150611983537613340730) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396716465226540220432) (lf 1130522267014070342) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007269) (lf 7969885253729721565240) (lf 2007269) (lf 2007269))) (node (node (lf 14228553860) (lf 1080983764853276696) (lf 14228553860) (lf 14228553860)) (node (lf 1548469) (lf 117661971955796) (lf 1548469) (lf 1548469)) (node (lf 9076770979996205891734) (lf 792708308187611144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)) (node (node (lf 125906229502117) (lf 7822320301741961707564) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 1130493675550572552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 7969786150348663422988) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 1351106279510458404) (lf 9150666023434607001652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979607107) (lf 1130517866685792292) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098570) (lf 7305703376888051138596) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1105944))) (node (node (node (lf 614411) (lf 229400) (lf 614411) (lf 614411)) (node (lf 34638307680295) (lf 954873079279550536) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933443) (lf 138003608305758) (lf 5704933443) (lf 5704933443)) (node (lf 1117028512710705334) (lf 891820485338775620) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48932092846089) (lf 1116987273641295900) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819308721) (lf 8855419057754612645974) (lf 12819308721) (lf 12819308721)) (node (lf 14564384981) (lf 8781532959386884407304) (lf 14564384981) (lf 14564384981)) (lf 3375401)) (node (node (lf 1035927981061849222) (lf 963864885371519020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7896134315035445444742) (lf 1130485979237498892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 6125057705276382412822) (lf 125909316706469) (lf 125909316706469)) (lf 3473755)) (node (node (lf 8707709976289488486564) (lf 112162400469046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 137999850209318) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 792724800862027814) (lf 132507192058063) (lf 132507192058063)) (lf 1080962875944468532)))) (node (node (node (node (lf 1204363) (lf 12483354682) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 1130522265537675312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 7969930279830390702118) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433735) (lf 102261695397912) (lf 1433735) (lf 1433735)) (node (lf 31339772813337) (lf 13422641224) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368595) (lf 6125057697579801018376) (lf 14564368595) (lf 14564368595)) (lf 2007229)) (node (node (lf 19059154956) (lf 119853881704476) (lf 19059154956) (lf 19059154956)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 9224371956933029675210) (lf 7674521151578461880332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522869)) (node (node (lf 7046897713) (lf 8855256909476329340980) (lf 7046897713) (lf 7046897713)) (node (lf 48933166948361) (lf 1130504671606538262) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 7453367393773962166294) (lf 135805189808295) (lf 135805189808295)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 1117010364661170262) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 8855392020763685584954) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 1130522266477199422) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 7969876242132420296752) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1026937269984591896) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 9150621000632472748108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610110881991) (lf 8191102041038283653128) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1117019159479009382) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 6789149493632830849036) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 1130514567479771162) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274569) (lf 6272640672762163413028) (lf 7047274569) (lf 7047274569)) (lf 3219847))) (node (node (node (lf 1677860873) (lf 131950724382826) (lf 1677860873) (lf 1677860873)) (node (lf 169328549208100) (lf 126456320278586) (lf 169328549208100) (lf 169328549208100)) (node (lf 132505178595533) (lf 1130517869235929162) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 7969903268128231079992) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 1080989262411497496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48934106603593) (lf 7305739390291907379208) (lf 48934106603593) (lf 48934106603593)) (lf 3408153)) (node (node (lf 1026919682631049378) (lf 9150485875051465343020) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1103483072902791176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 7453313345080875483148) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 97318390292645) (lf 7527109351664846848054) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 1130534359360454692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 7969822192339821985828) (lf 16175177933) (lf 16175177933)) (lf 136348770959388))) (node (node (node (lf 1663115) (lf 1116987273641295896) (lf 1663115) (lf 1663115)) (node (lf 93696104703966975552176150) (lf 963880278534307912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (node (lf 8121032793) (lf 8191327254005001420868) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 12080021532) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 1026938369899003990) (lf 1548473) (lf 1548473)) (node (lf 16711885015) (lf 891787499989942280) (lf 16711885015) (lf 16711885015)) (lf 3195179)) (node (node (lf 3825524773) (lf 8855419034664868462636) (lf 3825524773) (lf 3825524773)) (node (lf 8486466157489704943750) (lf 1130496974353940492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099004218327990436) (lf 7969732112650693017622) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 9150539923744552026166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920055308) (lf 1130507971483648042) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317645164718) (lf 7305739406784581795878) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918834388870463542))))) (node (node (node (node (node (lf 548899) (lf 1116992772475125814) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 963870382929657910) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1130522265135022122) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 828753597881057318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 1080962874132037656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642841255) (lf 119860189937736) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 7453115184498247565320) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 8191291226307494019142) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85231410240267290920763402) (lf 12482723868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 9150621006130030886998) (lf 4765294659) (lf 4765294659)) (node (lf 16711885001) (lf 8191327221019652587528) (lf 16711885001) (lf 16711885001)) (lf 3440941)) (node (node (lf 7046832167) (lf 9150620983040286703660) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 1130514566540247052) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 747680008495218710) (lf 61029942616103) (lf 61029942616103)) (lf 3506533))) (node (node (node (lf 1597603) (lf 1080973871060746312) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 1130512370469748792) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 792726999885283370) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 954873077803057176) (lf 3288473613) (lf 3288473613)) (node (lf 3825639449) (lf 8855392030659290234956) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 7969732104954111623176) (lf 14832804037) (lf 14832804037)) (lf 991345)) (node (node (lf 6375596055) (lf 1080990361923141660) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 131956025983066) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853205) (lf 6493947545257412608012) (lf 14832853205) (lf 14832853205)) (lf 3473723)) (node (node (lf 10920940896786848202760) (lf 9150485879449511854132) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745161) (lf 1130525562327777302) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 6272631660065350516762) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473779))) (node (node (node (lf 1613957) (lf 14630469639) (lf 1613957) (lf 1613957)) (node (lf 12148170899) (lf 9150548933142830039098) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 1130517868833275972) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 855785091249979448) (lf 2056403) (lf 2056403))) (node (node (lf 14295670931) (lf 14227767320) (lf 14295670931) (lf 14295670931)) (node (lf 9224227824150620029082) (lf 9150666036628746534988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 7231889363602151653384) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 6778363941) (lf 100067101294636) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311429) (lf 1117024657037197418) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967054545) (lf 8781397853597086302220) (lf 14967054545) (lf 14967054545)) (lf 3490121)) (node (node (lf 837764100167843978) (lf 9150611980239078457396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 1130494776941264932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032805) (lf 747687705076613156) (lf 8121032805) (lf 8121032805)) (lf 100064618266648))) (node (node (node (lf 109960357789828) (lf 16107266160) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416622757) (lf 131953878499386) (lf 12416622757) (lf 12416622757)) (node (lf 132505178579145) (lf 1130522267685158992) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986667575) (lf 8191327247407931654200) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 15435874328) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819325103) (lf 1117009263874359380) (lf 12819325103) (lf 12819325103)) (node (lf 66526426882073) (lf 8781478916191355863048) (lf 66526426882073) (lf 66526426882073)) (lf 3375389)) (node (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1130514566271811592) (lf 127007083520195) (lf 127007083520195)) (node (lf 1035953273856082082) (lf 7969903243938975268876) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359063)) (node (node (lf 130303739125901) (lf 9150422830154240180278) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 1130507971215212582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080994217999302828) (lf 6494019617145101828134) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94567328989228)))) (node (node (node (node (lf 1204357) (lf 981886982408585274) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 981884781439172662) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 1130504673351368752) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 7674728331454972461094) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 94567463469188) (lf 954863182198259736) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 6124994647185017716744) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 999907975907491910) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 119857170497674) (lf 1117004865827602460) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 14362165334) (lf 13624713411) (lf 13624713411)) (node (lf 1558297154224275482) (lf 5682272791614206427148) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 3825606693) (lf 11543593004) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745223) (lf 137998105378828) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 7305739397988488773654) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 1035940073810214988) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795126800) (lf 8486403096093294919738) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 1130525564609478712) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 8781478934883053535274) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1117002666804314136) (lf 5436219409) (lf 5436219409)) (node (lf 12416639157) (lf 9150548943038434689100) (lf 12416639157) (lf 12416639157)) (node (lf 52232775720983) (lf 6494001586253917896712) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 11208532131) (lf 868380) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 9150621013826612281444) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832804045) (lf 693631315408535564) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 58827831894059) (lf 112162266251316) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502125765) (lf 1130494776270176282) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 747682207518474266) (lf 57731273498697) (lf 57731273498697)) (lf 3408249))) (node (node (node (lf 319495) (lf 1117018061242564708) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 1130534361507938372) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 882806689014251576) (lf 1728691) (lf 1728691))) (node (node (lf 14228553874) (lf 1080981565829988376) (lf 14228553874) (lf 14228553874)) (node (lf 1548475) (lf 963886875604074580) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061571270) (lf 7305703361494888349704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260687)) (node (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1130480481410842632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 765688909446594572) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 26941055131661) (lf 126455917625396) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 1130507971080994852) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584161865) (lf 765702103586127908) (lf 7584161865) (lf 7584161865)) (lf 131950724382744))) (node (node (node (lf 106507) (lf 117653515763736) (lf 106507) (lf 106507)) (node (lf 34638441930791) (lf 9150503904843137646664) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 1130525566756962392) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 1117024657037197336) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819341497) (lf 136353669906516) (lf 12819341497) (lf 12819341497)) (node (lf 66526426767385) (lf 7969876220142187741192) (lf 66526426767385) (lf 66526426767385)) (lf 3227943)) (node (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 1130525561388253192) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 6051225692985136201750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342681)) (node (node (lf 103915460010125) (lf 109963377180726) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982089117834) (lf 1130517866820010022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 7305703377987562766374) (lf 61030076833871) (lf 61030076833871)) (lf 819754097288069172)))) (node (node (node (node (lf 1204359) (lf 102263910383674) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 1130512369932877872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 891803992664358950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 1116992771199516696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653868811560468630) (lf 126457259802696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522516036) (lf 675614717875765256) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056413)) (node (node (lf 19059154970) (lf 1035945568885194780) (lf 19059154970) (lf 19059154970)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066955) (lf 6789077436038792790028) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 7046897701) (lf 7379517383576880857140) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874309) (lf 1130494776001740822) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 8191183113528157863958) (lf 135805726941383) (lf 135805726941383)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 1117009265149542484) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027628) (lf 8043699252721969889338) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027448523) (lf 1130512370872401982) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 828759095439196208) (lf 2007267) (lf 2007267))) (node (node (lf 1269907) (lf 1117004865827602456) (lf 1269907) (lf 1269907)) (node (lf 136351858475188) (lf 9150611993433217990732) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178761)) (node (node (lf 11476983971) (lf 7896017206044386557996) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 9150666049822886068324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1576312102153994270) (lf 7231862344203410636812) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227973)) (node (node (lf 90068884532267569981440010) (lf 8486466143189543338036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 1130507970409906202) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161895) (lf 8191183115727181119514) (lf 7584161895) (lf 7584161895)) (lf 3506553))) (node (node (node (lf 1368199) (lf 1117019160754192486) (lf 1368199) (lf 1368199)) (node (lf 169328549208114) (lf 125356808634426) (lf 169328549208114) (lf 169328549208114)) (node (lf 12396716465226540187664) (lf 1130525565549002822) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007253) (lf 891813888269008952) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1117012562409111576) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 8855419056655101018196) (lf 1548461) (lf 1548461)) (node (lf 9076798002144061472918) (lf 8781442887394336833544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 792710507210866700) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 1351106279510458380) (lf 131953475846196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 1103500666968145956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 7969786163542802956324) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1138712))) (node (node (node (lf 1155211) (lf 900814488306286616) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 8855392028460266979400) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 1130534363252768862) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929))) (node (node (lf 1261056277933662230) (lf 11543085084) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1564857) (lf 9150566962934502342742) (lf 1564857) (lf 1564857)) (node (lf 119311441764553) (lf 7674737322161552801800) (lf 119311441764553) (lf 119311441764553)) (lf 3408169)) (node (node (lf 1035927981531652230) (lf 8855401020266358947884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 1130488178260787212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 6272631657866327261206) (lf 130307497435301) (lf 130307497435301)) (lf 3490139)) (node (node (lf 8707655931444491223180) (lf 7896161326730020814902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1130534359494672422) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 8781442903887011250214) (lf 132507192058031) (lf 132507192058031)) (lf 1116991672963498036)))) (node (node (node (node (lf 1335435) (lf 12483387450) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 1080963973644107830) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 1130525564072607792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 972868785957175334) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695879) (lf 1080966172666970136) (lf 1695879) (lf 1695879)) (node (lf 66524279136309) (lf 9150666034429723279432) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330785989) (lf 6272631650169745866760) (lf 121510330785989) (lf 121510330785989)) (lf 1941725)) (node (node (lf 2080595991) (lf 1117012562409111580) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 126458467762266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224371956933029675162) (lf 675616916899020812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359031)) (node (node (lf 7046832137) (lf 100067638165556) (lf 7046832137) (lf 7046832137)) (node (lf 57729259970569) (lf 1130507970141470742) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 7674728322658879438870) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023))) (node (node (node (lf 1155205) (lf 14362435670) (lf 1155205) (lf 1155205)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 1130525565012131902) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7969885249331675054128) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1035944469373550616) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 126457528238156) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881943) (lf 747672311913824264) (lf 122610110881943) (lf 122610110881943)) (lf 3326217)) (node (node (lf 15235113123) (lf 7896026213243641315372) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 15435907174) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038159) (lf 7231871351402665394188) (lf 14967038159) (lf 14967038159)) (lf 3260743)) (node (node (lf 102816082649251) (lf 8855419039062914973748) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311039013001) (lf 1130517866014703642) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 6494001601647080685604) (lf 66528037642341) (lf 66528037642341)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 136348770959466) (lf 4899151881) (lf 4899151881)) (node (lf 101716973740197) (lf 1080966172667363386) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 1130522267282505802) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 909828286778523704) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 1117018059967332376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1432179320012783646) (lf 8855473099850629562452) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 66526426882133) (lf 7453313342881852227592) (lf 66526426882133) (lf 66526426882133)) (lf 3424537)) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1130504670667014152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 7674674273965792755724) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 97318390292621) (lf 7896044233139708969014) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 1130496976098770982) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 828752498369429540) (lf 16175177901) (lf 16175177901)) (lf 1138716))) (node (node (node (lf 1155085) (lf 11543085080) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8855401035659521736776) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 8121032761) (lf 972885278631592004) (lf 8121032761) (lf 8121032761))) (node (node (lf 32437673631771) (lf 1080963973643681820) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 8855464093750886432854) (lf 1548465) (lf 1548465)) (node (lf 136903762043081) (lf 7674755336560062316552) (lf 136903762043081) (lf 136903762043081)) (lf 3260715)) (node (node (lf 2617548809) (lf 9150566939844758159404) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 1130500272888872972) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 738672809240461334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1130511270018580522) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436039342) (lf 7453313359374526644262) (lf 131957436039342) (lf 131957436039342)) (lf 981884783653765174))))))
set_option maxRecDepth 524288 in
private def p36000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a7bec127009a038406d84b3095e03bc60b8c1d16b60edc7bbc0391d8530ce11180571eee04bc7be8c329f2b1b5c3d586cc9f1f3e545af819d16e130ce1118f77025e010403b8c3300ae01a434982ed01460a247af8f4503963e240b98f8f1f2e303c322863d0b3e30841b581a100ce2d6a7cbc42100ae191431e859f08720dac0338f8d009a3e4c7cac19b033e30c2766c04d08421a44323863d16ca2d647c9843708763b345b384d916de174c2598af29f27081c7c38b690e23025c30786b18da208bc35887109f232ed45d9819b00c62d4a7c7cf7900c63e3408f8bb503362d4a7c6cb9d03362d427c5c11f02462e9a7c4c07100e62ec27c3c0af01562da27bccbb3023e2e6a7a2c0771e891b563dd86d49eef088c34982ed05023de401b8f769f0b2ed40c78bb29f07015c0314f81896603827bfc22300ae3df614081709ef7018c5b34f798446015c34982ed0502018c7bbcf7717962f340cd8b549eef3ddc5ad8195181d3dde0c8818f16bd3db60fa808e98671a4c7bb40698d321a5434980691eda01dc6198f7304460be40fa8f77826e07227bac3ad069d3dce6198bdd1eda2fdc0bf8b731ee300dc7684f6f84460a4a619cf6d00d207a46118f6f16e60bdc0cd8c329edf3db40208ed09edb01a47b5c2f91ed31a6434a869303f207f403d821f1ec93d9e0fe8f6582620722034cf55181a0be46118069039e2e4403b81cd0fc22f72760c3f10d223c04203840118b6313c6368051084a0c1c1c08f6118ee11042a084ab1d813d8e3dd87389ec310940288123012e1b24354875308a13d7e34986911ebb01e40884f37816a03923f0c041011d01a63498f5f00d20abc79b8f5d05d901a67af82f5184601a44c2869302ba2f740a4817b0fc22fdc7ae828105d93d7e0348c331ebe05745ee819718f13d7e61980690d32192431a826b008a057c0978bf703123b445b94f5d844608645fb8c23030a05ec5b98bdd1eb700ec0314f5981d601941da84ce9eaf1f043d04f558d26258e03d89629ea710041f54f518a9631b2771c07d1dc53d3e01b80628f2b1efc3ca4f4d850603927a5c6930d223d2a4b1c21f038905962a58c7682bb0574008816480d301a479b89629e9702f408a4f45807e023a7a1c691086210b479ccc5b1e02319279bc693013a0bb24b1cf37044608645fb8c23030a258c5b94f3780d21a4c176496392c6018a4c5c05704460eee097817080d31a5432286351e6e0eec5b9805312c601a41de857887770eec31e863518f21a24140818d17ed25f602b8223025e05ca4b1c6950c8a18d401d803d0afd0eee79b86950c8a18d42bc83bb1e8625f44b1861b0772257a4bec5cd18f1258e348895b0fd2262c4be833d06663ce44b14f438ba231e21ddc6450c6a1a542bd8579009231e431e8f4312ba3d141dd85bd16e6261c0d085a1050230ca7a2c95d18f231b41d28ec316e53d0e3f5869112fe263419e83331e853cde34a86450c7a18d46398f371e8a15ec2bc868718f201244ae83a1074e31b41dd8b729e93004c013815a9e8f00f41dd4f458d2a1a44322863d0c6a15e4343833d066626344bf87eb1e87259479cc3ed07a2319279bcc731e720a0c79b4f418d2e191c31a833f09513cfe34986911e7b01e408a4f399e72192431e82f705253cee22285409e7331cc1408f3798661a0c63c4f35888a154a799c657067614bc2544f259e4a1c8a798c13902761942797c6530a0a1a1a35ac6b50f6d3cb608181169e571ebc38ac7bf0e293ca6336865305661a2a793cee900511c7e3e0871e9e4b1f043894f2388e612523d2c7a50c613c86375875f8f661d7a3b8c7710f821b9a66cc6530d11326e66c8cc50572326a370c6b50dc1325602f84e519293c7e234861a8eef1ddc3be87289e3b1f043b847678ca61a1a3adc75b0f821d9a78dc22701453c6678886509e2f095c78ac6eb0e2f1ecc38b4f138466028a287c4790a1d3c4601180250acd3c3e10e81c29e1b19542bc869f09513c2e26e8f0988e2124a783c00f004a0d32782c2c71df201ec098821f03853c0e13180b901953ae618a8eb89e0301f421f831507dd3bfe05a80ca95772aec2d585bf15792aee56385ad15753bf677e8d03071633e277ecef51a0a0e3c67b4efb8196008c0b042cb8d260b4c1654ef98d260b2a77bc2d70d493bd61d0838919f93bce02c83770cde0dd2778c73f1ddf1e6c36c4eed85a2090c1354eeb8136027c0144ee9826604d432844d18cde134402c843f06ed3b9e02c843f06e93b9603e8b6f1dc711041f74ee184ce032a76fc053077e019276ec61b0c463b6e10d8ed98892028a76bc0bb09193b56296841a9da718fc32584d28d1b19a4346445588461152768c05300c53b3e02983bd00c93b362a58eb29d9702d40664ec98a5a107a347c5070d1d3b1e329868e9d8b1a4c5314ec380a6019a760c35d1d7f114439c8ebd8f761d4a75dc21b0c013ae603e843f07cd135e26b864109a13ade2a786a49d6b150c3524eb396ce14345b74eb18a8a1a92757c4d309a219bc7564eab80fa0c3c7554ead887201641d6830d06ed0eee02983bb00c93aae1ff843707cd3aa621c83b506e93a9e0ac815100513a9611081c49d471ebc3c0c7bf0f013a8632386390bca3a7e29686a49d3b0f442894e9b88be028a74cc0c5021d3a5e23f8481005105e609b821d02f1) (ReplayFast.packedGroup 6 0x31b283ad07518c1416e61f8c3b1706143482d509798122df4602850d1ea6300a84ac4b31485424e5fc8617180942468248c38a11f0ae4084508d973e2e8c845d06307b9422615c90658d264192843cba70a1a2e8a842cbab085e2e8a83fd07f0416083461b9037188541fe80b8bfd180240dc81a5057a06a41fa79cc6911e7131662ff90370c0a185c62c905718a5420e3488c37187e3c042868c38a1033f2c2868c08a0ff2ff41068c42a0fb1a443498a5305722e6460484b30a7141ee1f883eaa0f30fc422842dd8b0605dc13682dca0ef00440b950758c8e14c431e835709b21a443498a5314921434839c4b3174541c68058fd717890f762e983dca06b082c81a506f8d9a1eac39e8305004e012c1c3903106bd41b61f78c02a0d7082c75e506986c21ce43dd875308ad419e35d8756a0cb174c531506384160ae4002800702120f540db50619e02318282fc4b31f753e6e7cd8c5b0856319282ec6c9012d416e7a98c38a0b340e41028bfca0af0e9422b5055871a115a829c691085a10c461c90519e0230da827d04f0422084c5f3504f97ee083c6214b8197023182826c50d0a69412e3488c030a1a2c7a819c58b206541262e98b22979b2fec80a8bcca08f174c5fe50458b0e31023d1c7bf0f4618c2821c12d0572072c0d85041830a06346104ee1808a3b8281fc2b905b940f62c18602a077303480a8bdca073082c1008c10a06f166c3014fbf8d223efa81ac213181940ce1c3835ea063160c0b94f43886a3d0a817c18d188140b6608827717351c0636881b10ef61c027b2c69317962fe403d8f64a057086c3015027a04e2f1280ac131202940a639e835ca04f0ae460647378f561cda812c21517bd408e397874283bf01dc34981df038940867d18096a03f01040f1901d8262056a75ec09708ae3af4364501b8436186a80ccbf90572304280bc07b1ff54056349807b03ba071a7bfc12f1efd404e022812f02b5404602a80e4a01f1aec36243bb80ae0eea806c5f50c8a18f434a859f0872186a805cf5f1fe5402634c86950d2607f40fd9007842a07227fdc6931ff51c963df87249fe73fcc7f68ff116a6401c17a9000a00f3fbc324863d200e0c0414850079ffa3fbc1429000a00b1d64801c72f0d8d40065da81a117853ffe03b81e90fc13ff65d7818d17853fee09b821d03913fe65d7818517653fde10b81709feb1c6437cc79f0df13fbe34886931eba3fac5c988ed1fde3fce5a98ff180a63e5a7f7c0ef176a0c047f6cbb3033e2f0a7f5c0551e6d3fa630b85fe82231a4408846b58d6a1d8a1ddc21707753f9e7af8bb68ee71efc3b947b18f661ec27f2c6d1012d1d763df875c9fc708f412b4fe18c1e297a7efc4690c3d3f763538b489fb708f412a4fd9987210bc6214113816e044a7ebcbb10ba62ef2354c22b0d5208bc7eb822b0d5208bc17b8fd88d530bdc3548fd71fb32f940bd8185179a3f4c5af4fd78306063c0cd8bc716ae3f4e01d8ed09d673acc5a946a98d26089c17682f704561a5414486a90bf6180c21e86228d5308ac31e86470b363f5426c86a91fa625ec2598c59033a309a7eac6950a9611247e64fd3985e067463a4fd1887a028a7c0c20104062f7a3f3c04d181230043f381271f013efe218842d1f7d3f3e349828305d93f3631185fe9e9b01547a646b18bf6180c30284210d613ed6133815a97932f247da8b7c9f971a446018f0118013f2634883eb1f6e0fc401680869f8f04b42c5816a9f8b02ac0538b4e9f8705ec0c28b549793074c0e78bc88d771eac35d4fc18d222d9c7808b649f7f2fb47808bea9f7b10a421a8bef0a962fca7ddc04d012e3e5407047238f821c8a7c3c0ab014e3e1c7a98b4e9f7312cc5824fb78d2201f478083eb170a10046294fb5839a2de27d9c6930c9218f417b829305d93ec65f6858b18a13ebe3de86c29f5b2fbc7a98b7a9f571a445d78bbd0b163c045dd4fa98986154a7d3cc531efa31a27d2cb851efa2e327abc56d0c623d5c3bf4f7d888a3df27d1c6c90f761b027d0c04301253e7e03b8037011d3e763498a5c9ea710dc7a94f9b885e10cc62846b38e86025c35986d28d5b1ab47ccc6cd012d3e4e04b835f0d9a3e463d5873c9f1b013c0288bea9ea701dc3488f529f0b0c2c25983629efb1a447664f7b804607227a5c27305ee303a766c4cb0a8130ce348842f086630ae60c8f01182d2e3e03c8f4a97033c0462b422f98663da47aa805705ee08bc5fc8bfb03363e5c5ac47e7816202cc79f8bb0845f3df40348c3305ee3da47aa82230d260bb41368289045e2e040ce8b8e8e2302bc21487108d631ac404b422f845e1aa65ce80571f1a063c7ad8b94845f015c7c2811f016608bc0cd86a88e1f3e4c2148b688d53073c03986a90146003403e87e70ba63dea354c11f009a10847cb8ecd08723e4a117c04d014e073c10680731f22028c21080970d921b3435486ad0e1e1b5c11780e10c1e30ac21d8439185e12cc6134f9180fa1f9c2e98c289f0b3e147af8bb49f0b015c7af819b1f0a2d4c5d6803b1f213df60348c3305ee088c02b869316fe0bb413682891efa2e6c0268c0f041a01cc2a58c1b015210a47af8bb31ef202cc04b86cd0d5a1b5c06d80f30a9230727becb9b181e08340398c1f086a3df47af8bb29efb049c02680b31efa1b5c35686cd012e02945ad8f978072)) (q (ReplayFast.packedGroup 6 0x207405140db802a143463281071806083406d8f43024601c40259075012e02ac0528c19170e0be461c82b921860c04614823703d206545e950c388723144349900d18c6161452e5075802a14340838c0301b641d461c90c521d62fb283ac6cf0f361cb421c8c51013e319410681230c7a191c15c82e320ea09b40758551099d3d862c28c62820f143408340db802a14347a1812300e2012c62e80ad01b607fc04b86cf0f361cb48618c031ec243b661c8223043242da7b0c09d0a1a317463286950d260ae47b0821720a53d862868c650572191431e86931ec216a47d88a5ca18702647fd8215216d036e2868c5d015a00546328f43024601c402580db020e300c10680970d9e1e6c3968fa900ae430c61c90eb85f208ba861c6930572207c05150538c3e30643078a669f532fb47d490c51871041e349905281b7143462e80ad002a31947a1812300e2012c349844b06ae041c601820d012e1b3436787ab0f361b5c39690c321060bb413690c517da0a241409087185202cc07780daa18b06240c28c2905ea3062861c50d18ca3ea6106812305720b7a7b0c2b902460834171826d0a1a1a5c5f68277210e3ea40754107813614343498f60802b041c00a90c32195005608390c3002a10f408385ff0c2e307c0cf8c74802b041c00a90c3843608948744015820e31a434980152176302486181211f16431461f50e9983e43860c28bf2a187180c2c1810718c2438461f90e921863e86211804b06163e82870c6030b06108c05680710096082c04b86cb0d9a1ef43d586e50dfa1cf483190c12187315c81b8bf3031a31d2860c04b1f430e341af4015820e318463486930136111c62b90e1187e0bb45ed8c09002a3e2c7e790c2802b0e340838c610616108c056801500e2012c874835f0b0617ec30290c10846025c36486cb0f761ef43a986fd1f4143a66308423015a01c4025873d0f561b3404b90c184024302870c107088e315c1c6830b0136108c056801500e2012c0908bdb1812082c04b86c90d961b343dd87bd0f561d4c37e873d06be160c2fd86051f43114c1f883d107e60fd40da8c4d171a072c7d04bdb8d263fec5ed50d9833e3102083d0d9020e089410d81ff01420264286812300e21a448708f0107d63d4c1ff83ef060a439c23485f90b06435c609c04b08621ab460950e7815602945bf4c1380961cf41af838717d2061460950e597f2438e0c28bdea1c3089410d90b6a1b3041c112821b03fe028404c850d0d2242dc78083eb07e2436286fc75308a5436686c90dd97de436e0c28c1aa1b3429c86bcbeb219f061460b50b7983241b60c28bec820f1434083843d0bfe185c83690a38d22433a083c6912146433c85185ff020e143461c82f90d2a188a851c1072146143409180710d261084223844318a230e485b8c5d05da421c056826d016612cc7dd82012161041e2868691020e10f486790c9887a17fc30b906ca17f067c60550bb8d2601ec852c1c900324342083c691020e1f9603e90c8820f428c10587e50a1a048c00a80710096421c62e80b3015a109c04b86c90d961b343dd87bd0f561d4c37286fd0e7a1bbc08390a50bfe180c302858321a6314481b8bed04ee04b40b550a598ba109c056809b013e111c628838d206242fc0d850a38a1a1a4485190a500fa110c00d83ee8fcb143400a86990d2a1a4c02a90bb087a17fc30b90d121aa300c60c80a300ee2e1c0fc81cf0fc9435603e80a2a1a301ec05150bb80aa0054852820b217614340918071009631740568427012e1b243dd875321a217fc30290d318a240dc85e50d3884e02b482a50d180e2143462e80ad0246012c21380970d9a1eac39e86cb0f7a1bf437286c90f761d4c02a809b088e31441c69031036242fc08380b1000a0d74866c4ab01cd40c6025812b000e04b41af903117d942fe34b8695039642fc04780950086105285fcc5d084e2e1c0418450a14b143485190b3214a3f2a851c6931806414e03d8f619ff6428a00ac015217e30fc17c82f7183e30be0cd8c2e802b040c0828071009600547b0844d219a07fc10d82270442416c5fe90531822029401681cf20420212867c07d218d41b660c819f18c53d8600a80710d2e1a4434a906d00fa110c1f583ef07e20c3c20f807f219a07fc113905b1ec2420a866d06d219701f434890c98886431e1f7801b014542be0e686a8a0db00542868c3905f20bdc60c819b1851005628686910d260ae48578019002a006c04e809f039241b2862cfcf05da430e617828903122fca860c2f9183d42fe34982b9181201ec7fd822117b707245f9813102fe2f6a85ecc63031a2fb285dc07d0886028a85cc055014542de3498c39044e3f3c1768c29051206245f650b185f23062857c50d0d260ae4857908100f63fec11081c9026242cc85850b58872028a859c69300f608840e480270d22110c1f750b1a1422fb2857c2b90a1a040c082807100961a441ab8431214a113421e90ab1806425c03e83eb014a00b405183f1010e07fc81050a58a1a1a44856807d08860fac1f890a5214e028c1108c04a15b1a4c601807b1ff6088485150ab887a191431e807b1ff60884854c5a50c05429e0388f61815a0e347b050a583fe028a851c1c917da04c4850c17f17a5427e2ff9037182e185c629509d89662be284dcb8d1ea631a284ccb911ea6) (q (ReplayFast.packedGroup 6 0xb8e00a808b18ee10bc03881210096084c04b86cb0f7a1bf45f982e31812174c15c812d036d0b8e0458bf3002a31dc21780710242012c109809705c60f3e0c28c1e85c701ec36587bd0d561b243dd86c1011601c40258693042a077c0e281c9171a072c095802d020f430c04283cf01b70404004408b802a022c08382e301b6029405690eb20b5036e045801501b6041c171860d041a01f47a1812300e2012c34880970d921b3436887bb0f561dec36087530e7a1e747e7822f1822420c2f88c3b1826416a40ec1cf103917c630790750be13f3e00a8f430116036c08382e31f9e183283ac38d0a6e17ac22b4537871a01f434885369f9f085c84b8071024608347e7903385f230ea7e7c6911e0224940258fa9812e1b243dd8753071a182c22b42e3824601c415c8fa905c514de29b90c0988741e41f642e39e86082c1714c13839e10dc40ed07b21850b8e0259074820f022c06d8015103a0b8c60980ab014a02b482d8219020d304e00a80db01162074171860d00fa1a4405083ef061e0c140ff8f011e86048c038804b012e1b343d5873d1886086486b8c130b163eb65f082f703362f92621c0150c1a012c8418be7206630d2171c691014207fc31e8f010c8a16a47a1812300e2012c34982b905c6025c05280ad1f6e426452e858b1f590b8e0ff863d0c8a16a409186930d9e1e6c3968c4305c629740b48beb1d8316145fa4c438d9e1e6c396863d0c8a16a46218bf6903b036c40e8ec101560294056905b05f2041a760c08b002a2074306820d0d22036c780807d1e86048c038804b012e1b343d586ef2146435c8588ec11f9d42c67a1807102461834106804b012e1b243dd87530c16434a851c0151e8601c4091808b103a1834106804b012e1b343d586ef0d22036c7809097216201c4091820d0096025c85190a6a1633f3c62950a3a1462492853c2f917cd428e368877b0f3a08342c590ec9f9f0834025869317de30ec096858b05da09b40b5492585f230da40ec0150c7a1a4406d8f010c8a16a4045812300e21a4c15c820b1f9e297484b881d015a249240ecf430096025c36486cf0f761e6c3a9872d103a0b8a84bc43721452076349881d00fa028c349863d0d223c0432285a914ba3d0c21b90a70b16425c5f750a782d22faa84bc69314c617ac82a4fcf9f9e029405690989f9f2fdc105863d0d223c0432285a91e86012c04b86cf0f361cb46214ec1886e431a621c69314ba05a4171492b86ba14de228830507e20fb2045c015011614dc80b90eb17f914de04585371256087c10a8bff97ce0614608492b8a6e0054045860d01b642c4495904f040e084417c8be092571a4403e86930392009c1f683f107de10dc09881c5039618f478086450b523d0c09180710096025c36487bb0d82430c76081df125524965f7858b18a51ab608189248c1b01a4621453781161a4406d8f01002a3d0c0918071009630345ef8bfd0422183485886ad0a6d18360458bfd0432439229bc6d70d260bb413687e703122e647e78bfa8117036c03e80151e86048c038804b0d321a4434a8537014207fc1f583ef07e2009c0098305061e022c80b821721022ffc5fc90a700620e1c0559097012e01fc36481f90f761b043998089065a2f242b4815e8117036c03e86910a6e02841f7802703fe1a4c3068215038e022c05580ad020f439c7a98c1a8117072c00a863d0d22036c78086450b5201f41f58f4302461a4c879892b089a3d4c0458a6314ba17ac2348a66811701c402580970d921eec360807d0d220fac1f8810301163f245bd8b7f0b16041a495c6950d26187c495810314c629742f58a66a1e72fdc837c1851845183606d807d0d2214dc05083eb07e207fc00a9081181a429c30680a5212d14de06d807d002a3d0c091807100961a44858853700ae405c8409035012e43c4755843717fe41bc1f742dfa02e40d416f50f1a02e30147a180710246012c81a80970da21dec3ce86cf0f361cb460690ed0b06015c877c17704da0b82876c60b0be542c603e86930156029405690970392006405184371836077c5c44537802a0b6c827863d0d22036c78086450b5201f47a1812300e2012c34a8693012e1b243dd86c10a6e18340e281c90396009c09883ef07da10dc1f890b10206298c52e85eb14ce187c0ef8ec1218700b404450b187e2072c02580970d921eec360863d0c8a16a434a808b1d82077c30f892b926624bc2f5892a9d832dec0bf8b788c1b00547a1807102460b6c827804b012e1b443bd879d0d921eec360863d0d22036c78086450b5201f4349908117be162c52e85f30206182c6029097086e00b483d80868a6f01f403886910d2630340e281c90396009c09883ed17ba0fc4760802f01122e4206dc50d01b643b4286860d1806036c0ff80151e86048c038804b057214dc10b8c19015641d604b86cf0f361cb416f4537802a14343068c030572036c0ff809d1e86048c038804b0a6e025c7d4c69300ba228a29bc50d17da0ae409186cf0f361cb43bc82e304da09dc8438537095603aa306c0151e8601c409180db03fe012c2868215183202ac04c8ffb17da3194083858718c5041e04b86d10ef61e7430685f281b700542868c651e86048c038804b020e300c10680db20ea30e485880970d9e1e6c39690eb1f5142c605590b0a0eb300c34982b9103e) (ReplayFast.packedGroup 6 0x25c36687ab0dae1b2c3de86fd05722fc409681b707a2022c83b8f61208142f62a590a39f4e2e927b0c21b1ec141de62d8f7d1755022e090807101153d86638804b012e1b243dd875305b6192431e86931ec2414c62d80591efa041c14b8bab04ee1fea829c5ff0c2e06346354f618d2231c42a0845508a218141d185ff18e612f462d4c71888a112462d41b5879e082c03881210096025c36687ab0e7a005434881b5211231c42a084ab20623d841b0503187220e3462f854718b931c61e7820b00e2048402580970d961ef437e81b5211231c402b85e90d9a1eac39e82b9002a1a5434980a1087631741c690310362072c829838d00e2048402580970d921eec3a980a1046e4156302845698e306d41e79089217906d600a869520aa31c40da8c65089208942ff90c90c4506d61e7820b00e2048402580970d9a1eac39e86cb0f7a1bf437280150d22418c0da80a1044a150425590a306b931c682a90b7079e082c03881210096025c36687ab0e7a1b2c3de86fd0dca1b243dd8753057200543489063218e41bc2a084ab06ba0e4c1c890770a8e31c283bc54918cd41561e7820b00e2048402580970d921eec3a9801521d6085c0da8c65089217fc864860520aa31720dac057079e082c03881210096025c36687ab0e7a1b2c3de86fd0dca1b243dd875305720054348869320c6426c1c68fa116f20d742c183f107a20fd42559077102e06d42a081cb0892024c5c850eb86ae0054322863d21d6319422490ed843642a2875c3cf041601c4090804b012e1b343d5873d0d961ef437e86e50d921eec3a982b9002a1a4483190c720de426c2a0821b095631b41ae854721cf0e4463950c780961a441c68b7906ba0f4425581b70a8204b42248bf6a137012c348906f0a8212ac1ae83630722160c301909aa0df10ec2248c6c96f30e3422843cf8242005403886910d262de403e8f0108820fbc01383cf17d23fec85981c9042a435c21990f297d30f347e584250a9630121e7c69108821504255807d07de0c3c18280271e020b6c0258693079e3fec85981c9209e085404b86cd0f561cf487990d700960d741b183870b162fa21e7c691088201f41f78305079a012c7e583cf0e7a1eac366809703fe432c81a4b79802a41bc5bc8429085e40b62a58c5c96f341bc1098121002a01c40258691012e1b2436686cf0f761eac3cd87530e7a1b5c3968b79202e300c60e8c011efa11145cc8541016612ac25e80dd01e2301a60ed01706160f3c21d8c1d180a2fe43079054879f012c348854109560d741c8838d079d307610b901700ae084c21d8c051f42160c8774b79a0de084c0908015216202145bc80150242084c038804b012e1b343d586d7183a2fc6025869117d63df42228b970a8202cc25584bd01ba03c45f84c1d8426012c04b86cd0f561b5c16d8691218e02842a084ab219e3df425e818501bf012c8168c1d173603c406f50db8a96314a863c07b0d26072400c8107219d2de6109812101b742dc038804b012e1b343d5873d0d220c2c06d8be116f202842a084ab06ba0e441c690bb97e2151c5f74b7980f61a4c0e48131025706445e340db8616012c04b86cd0f561cf4348858b1f420d8c25585410876436a042c07b00e2012c04b80150d26085480a81df038a07240e580190256021408380db18a1041e22280a281b71b2c3de86ab0d921eec360807100962f445c2802f020d0216038804b012e1b2c3de86ab0d921eec36080db005e05fc5f68b7b0616021206dc6cb0f7a1aac36487bb0d8201c40258bd316f20c2c016808581b60212858c21300e2048402580970d9a1eac39e869118062f7c85d8c011efa11148588b98a177012c348830b0b160d8c7d084ab180a10ec2a0506f802a17c4606807b1ff62fdc81d906ea1631504059827709563eea851c391071a426e639854718d940ee606807b1ff62fdc0bf903a8be30484038804b0892426c80b8225206e17fc60090790c0a17c460587390e7a0e4c3dd87ab0ea61b3422b8097040a424a84dc44905c620548725079a0b6314460084232156314a82dc3570856109460190ab18b93136102820f17c1304e34884490a8212ac09080711efa20545ef808b1731205611090ba8be31a4422485410956012c856830b06c60d742c18391071a180c11083cf980a151c60342e38d2211242a084ab024201c4322863d0456086c2ff86030b4a01647be80a300f6300c5ef90931732083c211808b816609dc7dd4015802a022c17183cf05be30fc2f88c1285bf2054038812105720b7a40ac0a5015a426a409c6950d261134307861f14cd0b7e3488f01189a31dc62b8433041a012c04b86cd0f561cf437788130d9e1e6c39682de85bb0b74860481398ee083462b84330096191431e869317e616a4096858b02d6204c1b0826d04ee12ac0758ba6879f022c1718c0900fa3fec5f98815079d31363488f0118ae0e1c1c68c4d1d5631a240ac07d042a2f6a171c015011631dc322863d0d26318417180ab014a02b460f8b8d18d20be403b8c3f03be30242e982b9102a416c10b80a30872315c2cf8c750b0a296282dcc7717e6416c2c38c74a0b7191431e86930b4229627e7c5a90da3162c52c41df842a077a171c015011631841718c3f0da2304e8758bf28da3022c2f8c2f9079d0b8e00a808b18ee0b8c80b90891811)))) (q (q (ReplayFast.packedGroup 6 0x1b5c0c28bf09e9701c407e8be11ef22e6c0598f4b1f7542a68279099841a005434880850a8212ac0808071009641a661b8f7d097a2e7c61e80b3023e03c47cac0971f2a03721f2c01502020214108844d07ca3f3634a8f9d844e3f321f2c10117fd084622686910a821a5c34a8fcf0436016478081070c0601dc1b682f91706106c6208c3907ea0e94410420d802a0404108820d07ca3e7411786d29f3b00541128fd487cb0834108808502020054038804b07ca18342198925036a1cf43d586cd012e04142a5863d06ae19142d48bef0b163e72409c305061642ec62e43e5841a0d5c0428101002a0f9411386d38a9630ea1f2c6450c7a42a2106c2110d220054042854109560404038804b084a0e341f290170d8618341178bfd1822083430784570eb21cbc3698097020a204a361c22520d10f961c6842504221a4400a80850a8212ac08080710096432430681b50d86041404b909907c91b0e31e83570c8a16a436150c9871a012c834822717fd084600a8101042240ca7dbc28905d908461088085188e04047db804b010a00543488541095608441c6842506160d7439c87bb0ea611441e88861113941a621285ff0c0618142c190688423040400a82112067152c819492588660d5c34885410956012c4928305061642ec7d8903106c142ee34890a780fa0fba492c4330d221504255804b06ba0d8c1c8858b217508460808357010a3f3c30682110b16429a108c04b010a00543488541095604041ab8fcf0c1a0e3449283e5086618f432285a900e208447ce43e588660d5c34886c90d9a1eec3d587530e7a11441ae836107e20c141f28fb0924b0e340808357010a3f3c30684330d2200542a084ab00e2012c185835d0e721cf43dd87ab0ea61b3422883d11d8a084608280970422429a042c101002a11142248085186e249460b822f14bf06145f54925820200542228925010b040400a84490876021461d8a5f183608bc7d4c18517dd297e0808015087640cc042c101002a1124306844108761084038804b0d2a1a4c1c68085041a3ea430f90c9045e30e460885d30c1e297c0828ebca19300542248fa902021834042820d08821084038804b0d2642dc2e99099012e041453150998d9a1eac39e86c90f761d4c1c68fa10b162f84832c60f08ad3ea6080801508823ea47dbc2f918713ea67d48101002a1124306906501093ea6210807102020054224860d010a083402581051f51021600a8449020202147db9017045e2ff27dbc01508920214080860d0882111421086450c7a16a487280db020a1b0e7ce858b10262f8206dc0db036b081c1088be0810b040404290171f6d021608080150892183422084450876191431e85a9010a1b0c0da909902020be45c141b58d2e1a5403f83f5083606d2361cfb11f3906d63498a3a810b04042108071020a040c36181b5010a42660ef8fb785f22ff2042c101002a1124306844108422df40428b7a8d87040400a84490c1a11042108c0317da02161088084836b00b41fa80870d861ef43aa8b788203005408080ab014a02b486790c90572437403b81b5036e22747db854b036e0b6c29886490c7a1a4c6298c5d1f4e428c5f78059052e09dc62c89e50ba631b20dbc43b088a314a0dac0150202029405690dd00ee02ac86790c90572016c34886450c7a1a4c1ab81b7113a3f3c0da90990b523d4c1f58bef080e15242c583cf078628ba44ec057113906de00a8441036d43762a58b88836b0d5c7e7854b18ba31b42e981b4a19f152c60d50c98a9640b65c481df18093f3e322863d21d906de08080ad014a02ac00a843b20de317460d8b8903be422460241b586ae191431e86931f9e2fba080c0150d2206d41e68f01088204040db902d188e436c863c695089a10a479c9077844a3f32816c07d0d22005422083ef1e02006c5f5902d18b2433a816c6911e020f3479c842921b506de0808015036a10cc21281b71f9208948654fc980fa1a4422083ef00363164625c54b21b90f3e1c88387189506de7a8801482031a4400a81b508821504255807d07de0c3c18283eb07e23c041e7820b024201c402580970d921b343dd87ab0d821d4c39e86d7036e3114018810117e2311c60b8f611f6e073c0444f6187321142623c07d0d220fbc00d889d842e028a080c1b500fa1a4400a844107de0c3c78083eb07e20c142a084ab079e082c03881210096025c36487bb0ea61b343d5873d036e311401886cb0f7a1aac360812d011600245d08101097e3f2462a83a308a106de0258b7906ba0e441c38c4b0a8e311a0dac3cf057200540da8421036e22746288f7d1ec240dc6328429205940de11290369ec32e8c16d86490c7a1a4c5f6829718cf09dc4f4489d802a0f3c0da81b70572108c1e9869108421504298869321b612f42a5889d214603c46334c5f88d2188a62cc6450c7a086c30181070b4906de2158425205906d61e7820b02420054038804b0d22025c36687ab0dae06d40db908918a23df42228ba30a8202cc25584bd01ba03c462f41b7836a0f3c10580710242012c04b86cd0f561b5c36487bb0ea600543488c710a8212ac6398c5917e206dc0458c511efa2e8a62cc22518b23f52639c69118e21504255804b18b641dc25e80b301ba03c46394c59842e31620dbc691002a31c42a084ab079e082c03881210096) (ReplayFast.packedGroup 6 0x5429a4a4b802a1a44322863d0b52292c82a4ba9a09230221adc21b0bfe185c8298bee8423000400a86910d2608445d4835b08722fbc52982b9180a40540bf8bd49753005434886450c7a0d5c2d48ba917ee3b0458f4ba9802a1a44525c743002a1a44349906320750846090800100e2012c221843d088e31745f78c530616083c04b86cd0f561cf4080835f072631aa080c58918d5000608080011496108421284290846084479c4a4b80022f9c080801500e2012c3488a4b0a820844255904f0c1a41a45bcc6910c8a18f41ab892a9497005403884450892110461b860d1872162c1858fa11e961cec25fc7bd0e910006080801500021084212842908460b8c79c40018242040400a807100961a44000854109560b8c82780970d961b343de87ab0dca1bf43a4873d0dae292c25f8c7317e201647808f7d0116423482490b0897f1a442a084ab002a0b8c03881210096025c36687ab0e7a292c36587bd0e921bf437286c90f761d4c5f58c5b01162e8425f8c55074611441f88b7918a22e1603e83ea96f300540388ba907ea0f745c281df1801292e025838d07c90b8e34886931f9e086c02c8f01020e0b8c15c881080030484080801500e2012c22284490882413c04b86c90d961eec3de87530e9200045f58bed17ee0c2c6218b78800301c4090804b012e1b2c3de87490dfa1b243dd86c108821114050809b002a1a4c525838d18e231445e883db07ae174c0008c44949701c4090804b012e1b2c3de87490dfa1b9431e84490c8a11142d48441013e00545258c5117a22ea41eb4a4b80e2048402580970d9a1eac39e86cb0f7a1b9400a86910d262f3415c8109149602c400280b30b160d748668baa979b01c4090804b012e1b343d5873d207642c42c590151f424282080c10117b62f348178be697b71a44213842317012f360908bdb02020054038804b1ef2413c04b86cf0f361de482a8c4f00e204840258bcd012d312e02f88d8979b1a4400a8693179a312c831c2b914a5312e3488f010d9e1e6c3bc86cb0f7a1d24090801500e2312a82ac6910d26294c42482b91802412610a90d09ef30484038804b1f9e086c2ff80590c0a43447bc8121002a01c43488693041e3af41d28c0b20870ae440880a29d7b012c75e4f7997ea0e948358bde97b7040400a807100961a4404d80a108422f6c61f8c3702463c042238c39209e183404b86c90d961eec3de86c10e923d2c0008f79200741245fe4f798d26077c0e28b8303960fd40444f4b87ba0f5c5fe83f503be2e0a625c53518c230241eb81df07ea2e325edc10100960054625842100e20484827809706b61b3c3cd877917b604842108c4f8a6a2fca5edc6911e021b3c3cd87790d961ef43a48121084200545e68c4f0a6a1084050809b002a01c45ed4c4f8d961ef43a48421013600540388f3907ae0fc41f983f5189e2e44021809097b72f6c63083dd18112f3636587bd0dca048400a8071000a04240c4817f05720c045e6435b802a1a443498beb14a60ae41ad4c4b82421084050809b00e21a4c221844718a22fac10780970d921b2c3dd87bd0d821b9437e874917a20f5c0009063188b30040ef81c5170a072c0444bd1841e026c03883f107e60fd46228b8503be010c600904301252ea6090807120c60d6e600817f202a2f42080c0150d22191431e835702023f3c2d4835b17ce1d0c306435b86ae04047e7904f071a109400a807100961a4409080970d9a1b3c3d5879b0e7a1de41f284ab06b601f41f7801b004a028c10a80e720f90d6e36687ab0e7a1b2c3de87490c7a0d5c32285a9084a0054038835b21822ea47d8858b07ae310e1ee83f517be077c5bd4ba98d9a1eac39e8425002a18f41ab86450b520d6c8608bf7172b162463c435b8d220d6c58f43e586ae0d741b08305061642ec7d88c6482030d5c00a86910c8a18f40808c3f17ce048c1f2860d125716a43a1c58b163d0f96212801500e2012c2218c3906160f947d0858918810f9639d873d0f7a1eac3a486cd07ae025c1fa82091706077c5fe4101871a10941ab844d00e2012c0908101209e112c04b86c90f761d4c1f284ab0e86027c04d869101ce0094621474380e2048402580970d9e1e6c3bc80a10136005483e8bdb202a12cc5ca817f172d0f9636687ab0e7a1b243dd875301360e34212804b0d2224aa080c1210142027c04d842500e2012c349810109560f9404b820b041e2fcc5ef84b303922e5c01180e687cb110c050838d084a1b2436586cd0f761ef43d587530dca1cf404290c1041b160c103d0550bf5040622181210142026c1c6842500e2012c3498101012e082c10790ad17be0c2c0ef81c506ba2dec0e5874307ea400c861410180961b2c36687bd0f561b9439e808506b902ae055858917e612cc5cb40ab98ea12cc5d440858242005403880050616042415c90ac802b00540808085015602b436982f9219d021600a8085041a081c1118fd5045d02160428015189608360428015020240ca103c01502021b4c042c20d010a04041f28f4b0c1a10a47bc822f1822081c84c4f7987ca085c17c8101010a08341f28f4b0c1a10a483f90989e97113434a8225206e17fc61b82f90c450f961068691002a02142a084ab02020f94306842921520be40da90d71efa3d2c7bc811f030a2e5a7bcc42900e2012c04b86cd0f56)) (q (ReplayFast.packedGroup 6 0x4245278003045a06c20dbc6910d2606be80c8a528257113434a861f0d222fe4606860f164d03fe06d80a10d26112407f82111f6e3e2a07fc4430892036c80b80a1071a0d5c000801500961a4431e86930c8e04ac176826d05020a2426c81b701fe080416f8af3035e290a07fc38d000201c402580970d9a1eac39e86d701fe0b7c617820d20e50b7e60f84b3173506de1ab8c0918062e6418587e709661b6c811835c8257110c050844d000201c40258695036e40e409541b78886036c80b80a1089a0004038804b0d2a2ff45fc82050257025c04285830c4617ea06dc357089a000400a86910c8a18f434a812b0c3e16a406d8121024618340da860f17c2307c29a858b08822c6c2e990b6836b1a4459340db800204ac0da80a100e2012c349809701b61b343d586ef036e0bb47b9826d1f8e3eb20dbc001025606d406d8001002a06dc0c28a4b17cd06de5258c10836b413c0da8f7281b70004050809b0d26113409590e50392009c1ab80710096025c36487bb0ea60b7c0db844b01b61ac60c28bf6836f0e3434883ed07e2114c30790f282570004224812b024643a2095c001025606ac0db8f8104122f820dbc0a1036e110c10690c517d90836038804b012e1b343d5873d0d921eec3a9838d041a3e82095c6930142026c000807121ca072409886b116f2080c0954b798142000416f46b18142026c34990e5038a072c221804b012e1b343d5873d0a6a1ac42c181851f422fb229ac0a105bf2f8416ec17f1ec906de22180a100022ffc076c38d000201c40258c4d036e025a000c0150d22000402b821701da108416e40ed81da0b7c09082f92066084216fc2f905be03b40008217202e015c00a8b790a692f46348869320852de64928a4b187610e461b4a4b8d221a4c831492b902631b421c8c5a924b301421c8c00902710f42238c5285bf0be40768001042e405c00a8071009624ac4099057012e1b2c36687bd0f561d2439e8bd116f2292c16f8c47124a40c4185820721352de6038804b0002405c10b80ed1256204c82b8ba8902708ac02585ff0c060b8c84985831876204c635820b07263e4a495c0ed0002405c038804b16f22f3482b8097125630ec21d8c3e92571b2c3de874901da2f340009017002a01c449582df08761104837820718b92f36224843d18d12de60768001202e00545bc905717992f465fe8c3b0c1a425c1038c38979b01c40258ba9812e1b3c3cd877917992de63488693087a30ec8318c0494971b343d5873d0d961ef43a486e50002405c00a807100961a4416f85410956311c1ae8925000a423a16fc01500e231dc60482df040e3182361c38d00961a442a084ab0d8524761fa882c81db000410b80ed00ae005429ac69105bb212c05140ed85f203b2103c30b07b903fe1ae8005061603845d140ed81da03fc0908211088a30da07fc0ed0002405c10380150d2203fc5fe8c370c1a3c0484840ff8002405c103905700e2012c04b86cf0f361de407680150d221a4c29a90631812111460040ed840e000480b80150d221a4c076812104222ff430684411872174c52680ff123903b60009017040e415c00a80710096025c07686cb0f7a1d2416e8c3f0c1a110461c830b1e950b760009017040e415c038804b012e1b3c3cd872d0d9a1eac39e86cb0f7a1b94076821700ae005449582b90212001416e492ba02e302422089258d9e1e6c39686cd0f561cf436487bb0ea6405c81d8c1d180503b61c682070136000410b8057002a01c402580970d9a1eac39e8925125603b46128a4b0b0605cc0978195179d292e02580970d9a1eac39e8057218206541828307179e30d40978049016a00a2495c53106ae1a4431e864709b242745cf4925802a1a443499063089a000410b90f081db085c02b82851fee05dc011858301da12ac1b042078002405c00a86910d2611242238211040e0d6e61b9063180108460908123187d081e038804b040e025c18082110416309410581a118810846000901706022fec0d08c0a840f0e342218001042e06de36480850f76160c3a98206810b1b343d5873d0d961ef43728fa12182021461c400185f200543488001036e30ec108842105c63f641ad9050842300040db82110da630fa108c001036e30ec00a869102460844171860d06b630dc02c8f0118720f94051821520050f96348807b208e21021adc60d16f22f9a171c21b1fd1084600081b718762f9c038804b086e10e421e8c39186e413c306830b0b16025c36687ab0e7a0d7c1c98c40836f000400a86910c9218f40db842104220b8c1ad90db1e023df414b90851ea23ef41e7c27714250d6e3488421002a03f4349835708663e6c636807d07d6425c755854708ca08541e7902714590846210869104223d0c63b8433085e418482a421188421a447e7821b0bfe3c0430b8c69085a31720dbc12100020054038804b042206dc171904f012e1b343d5873d0dae0d6c4928bf1042200040db812100e2012c00a82e3209e025c36687ab0e7a1b5c1ad89250d2215042558531011642f21adc6910a8212ac0258c6d18e6151c87383e4836f005434886450c7a10ec222844920de06dc4958bee84230054348869304220d6c52988491096028c15c902486b70484038804b000208441ad904f012e1b3c3cd8779002a1a443498a4b20c601645d48121179b) (q (ReplayFast.packedGroup 6 0x12c03a86b31f41001e5f3860d0d22191431e85a9186e162c58d4001802a0004348805d11b10006000800701b60214034822f01fe06147de408581b6001c000805b0d26089c1768085219603b4140854b1f1e037a076c54b01be06147df8bf281bf30642168c1e810b000404280070842306c0768fa881b70054348869301b6418c00380df1e8602143488fd90c1a30fc780843321b5037e06d80070842037c02b9037044a432c0b28c37085630e20b2c421002a2f4206fc1650a9606cc87080de8367001c06f81851f7d06be0e7894a82cb036c0038421010a000400a86910c9218f43498c3b01da0ae45f7816518a63c0462e842d21463e9c13b829713c105960008007084203b4042842b086231747e48c6881bf001c21080850002037c112909f219610ac60c40df8002021460d800702ca037c216854b183d05960038085000210ac2188c191f92307a06dc00701b63d0c0d78165086610bc2a58691170106be0038f43010a1a446368c69086610bc86d8f0118b903fe6198c2281b7001c06d8bfd01fe3f2c1e6842d0be2302207fc43120b62fa460440db88422052003c00101b6001c07f822f036903fe00380db00b61a4c11382ed01fe0a047c740ff81b606bc0cf8bf4800f036c0428001002a01c40258691040603fc80b9059012e1b2c3de86fd0e9206dc16e82071496183461b8f0118720f942e983dd07b6001c1f881b30396073c04a8b82840f0b740db8085040601c402580db000203fc80b9059012e1b2c3de87490d921eec36080150d220b7c61d860d040e30e403e8f53086e20745c142df85ba005452542dd836e036c00080ff202e00543488695181a18746058609164d06de042820300e2012c06d800101fe405c82c80970d961ef437e86e5036e43641128057010a005403886910d260ae44088109000606c40e581cf039a3f445c487e117a906de80b90be81ff03fc00080150d2a06bc0db8bf6841b023c5c841af830a036a07fc0850406036c00080ff207206ba07fc085040603fc40980db102a438a101c1210da6084207fc0ff000240e406d81af802a01c402586910d26025c36587bd0dca1bf40c28be70572204408480030362072c0e781cd16f61f845e340ff86ae036c07f90ab21c503fe06d80851f51036e00080ff01b603fc0428001183610f41138c21035e427c0c68be0835f089c21e86030d260bb461086450c7a0d5c2d282810342303a07fc001002a01c40258c11024206bc6118213012e1b2c3de86e50dfa1d2407f80df0406405c8458bf88407308c00a8695036f18743488b230c8a18f459385eb0b422c7a07fc001035e005407f9017036d06be0428001183610f400a86910d2620540d740858002005434886490c7a1a4c226808508421094214842317b63ce48638fcd01be08347808f7d18722fb410185f0841b109452f4203852e2e8c095c2b904ee278206fc69118550216000812b010a08bc06f81b58336061417b8be481bf0004095808501b708bc06d4085889a000434a812b0c3e005406f81b50256080c80b905700e2012c00a8085089a000434a861f01be0b7409080970d961ef437e86e501fa083216ec6910c1a30dc5fe860f1e020b7a106cc0d204e0832101c0df002a04ac22680010d2a187c10140df800204ac042801500e2012c6088c17184606dc090821300f63fec04b8be10d9a1eac36b82dd01be0d6c60f40df8d22150426584ab097a037a1adc12100e2012c1098ba885bb000403d8ffb17c206ac05082dc8257021422680010d2604ac11382ed06b614d40768281088e066c613453580020d6c3588fcc86b7305c2238fcc825702142268001002a1a44349812b202e03b4223835a8257021429a86910d6204ac090811f042230dc7668b9e8257021429a812b089a000434a862300e2012c0428535040a025c36587bd0dfa1b9437780850a6a1ac42ff822121c51ac62238a5e8a6b000460b8447206e036e8208be0810b113400080150d22191431e869506ae021430f80db045e3dcc2d481b50e862f8206dc44d00021a54042861f002a14d480b81b701b604840da860c81b7021429a901720ae0054000844d0d2a187c0db80db071a01c40258691012e1b2436587bb0f7a1d4c3a486b10c1a2ff430782071086114c83d8c388d63021429a901720ae01c402580970d961ef437e86e50d921eec3a980150002113434a861f036e0e3435886ef85720832358d065181914d60008085002a113434a861f01fe080e35881b58c1e06d207fc3570c7a19142d4869117c21d0c611408581b6113400086951f3a000422680db01da1a4404281210422150425590c881db1a5483b4085871a113400080710096021481c80970d961ef437286fd01da03fc15c812b830a2f9a07fc0010d2a188c10640ed80e2012c0009039012e1b343d5873d0d961ef437281ab002a1a443499019101e0424058800501660d748668b9a810b00040768085189a080c5f3408581da036c038804b012e438c8598221207a0212076c00118222fe4859822101d9036e2268001002a1a4434a80db202e03fc117861f036e04ac09082110c1a2ff4220860f05bf30e42e98b208257005400080db202e03fc117844d0d2a187c0db9057071a01c402580970d921b2c3dd87bd0ea61b9437e812b041a0ae4832860c841b005403886910d26) (ReplayFast.packedGroup 6 0x18f432380151802136460484b30a1a2802117c6ad14b1081e00086910c8a18f43498b5716c22d9c5b982b90ba629347598f7d0b521b445b2420380aa192431e8301051e3cda0dbc50d00021a44349906316c104266018c0d085e2f7c02786910d9a1b3c3d5879b0e7a1de40db8109181106de6018c0d085e41345d841158c8a18f460085a901da412a084cf7d0a823004255830b01da0d8a035c03d00d5036e06d820b04122f9a06dc2df17f901a65f6826f1851000e0d88003025a04245f6850d17e500562248fce800300540008069036e06cc1174069800201f4348869301b6045401283ef0142080a000cf5f002a01a4349822305da0a04000900080d3000480581b7002a036c101821f044e03fc03490e50ba641b2101cb8f1f66005206dc0db036f0be400a41b58c1e114a0d9c0570886089486a411183662eaa07fcc1917f2174c61140df88d6188a00acf5f002a00047f640db80023fe2055d03920b22fe200ac0010d221a4c00a8f5d176d005600a80ab01fe405c10b80df01b601f444e40ff81560004348869301fe044403e8f0107de2eec0128114822303fc00a80ab1ebe00045dd80db00b2412207fc015209e02ac000804b0d221a4c0888541095603fc1e6807d07d60fbc1f88027004a0c141878f3f17722f145d78fab00620e1c21983630e721cec3a087bb0f7a1dec39986ab0de60cb419590070002402c2ac804b1f122ec40968fc7001206340bf827904ea11dc7ab41138a921352088c63d002a19141ab85a9209e02ac000804b0d22021407f83cd00fa0fbc0128305061e3cfc5dc8bc51f560e1c219835f10b61cf43d586cd012e02941018f5316ed03fe00a80ab1ebe18f432283570b5200045e28baf01b6162c03d821510b2028a06fc6910d2603fa06dc00120e102ae000900b0d22028405580db202e037c49589250ba606d4628843918b9037e050809f002a405c06f86910d26026c08a802302e6191431e83570b3d037e000900b177e2f1484b8fd681b7000405580df01361a4434980db022604420dacf01212e314a088cbbf08722eea06fc0a10136000480586910d2610ec8378441177e317408a85d30046072460240db8c7a005432283570b5202ac05080010c8e036c84b8c6d177e2fbc634858b171e2e9426c84b31611036e00a8f5f0002402c5e28baf01b63f5a055c09b002a000434886930156037c04281b5202e40d408841b5800202ac06f8085002a413c0da40df8142027c04d8001201631c4083844101be174c62841b581361a443498111822602b421080a101360004805804b0d221a4c5dd8bc51e023f5c5de901503be071403a8bad16ee072c04b802f07ea3e8c04440ab802a02ac349809b022106ce2e98b9881db30342c58bde815702b421080012016012c5e282130156405c7c48fd70882021404b86c90d9a1eec3d587530e7a41d2055c001178a402c5d780ed1fae110405540ed8002036e80a817f175902ae0008bc5175e162c1ab863d0c8a16a410980ad089a108402580850896216c04b86c90d9a1eec3d587530e7a14da00ac1b70202086c00086910d260054103801501b60404000805d113a086c00a85ff1f9e0164789405d8d2e1a4434a807900ee01f45bb841b123a2ef200ac0db02020004348863d0c8e112422380ab002a2efc5e68b8f00ba2e92055c001088e026c0da401580021124223844301b61a4431e8647002a2ef46308b8f1746017626c909c802b026c3488693022602ac80b800108920214210809b0202080c10d8bb10416017400a83f107e60fd42c18bb916ee17ec0218235012502ae0008449010a110c210809b0202080c10d86910d2602ac5f680ed177a31841078073036502ae0008449010a108404d821b0d221a4c16e8b8f022a008c0e480ab04160b7e1078bde81570c2c03a838d0202080c0258015012e1b343d5873d01560d7216ec00108920214210810104062ebc10780150b122f0a06dc0db036f00047f340db8202080c10d80010d221a4c0db80db040f2efc07fc079022a005c05140db8202080c0db800101b603fc81b8bbb00f2227207fc00101fe01e47fe40ff8d22040410181b71f9e3c0402c80db043617fc30280ff041601cc000804b18b202145ed80970d921eec3a9820718c60e9475e42078c0a0404101800120160f4422a40db8436040410181b70bfe181407f820b00e60004025869106ae10941c68fcf0d86021404b80db0d921eec3a990d308a62f0463083f100f20faa101c001015a3d7c5df41b78002112404284470886108404d80ff0416040410d86910d2606dc1018113177d080e00086910d26036c0898bbc836f00040dac6910d26044c5dd41b3971e04545d180b104ee417a07fc10101fe405c0008f5f176105967b186b6820310f417140ff82ca086c00080ff1f9e17fc02c83570c0a43447e58c0517622f7c6058075084601e410783a5020e021475e40ff82ca086c000809b0886112422380ff01be03b4042820f0201059605280ad2059040603a84210436000402580970d9a1eac39e80db177e2f340808b8f1f0a2e9206fc0010d221a4c5dd80df180103fe00086910d262ebc06f8bde81db00043488693177a300c06fcf7b0229036e000900b07a20172042c12502522e9c5c78bc080bb01d41c6804b002a025c2c186c90bf61eec30290de802b))))) (q (q (q (ReplayFast.packedGroup 6 0x4560008fc316ad03b6000806316b502060038081025a04ac106811481031a6434a81f90c9218f414b80010d222d645fc8bdf18122e64286827701da2502032c007000201945b38c0305723dc46018c190d321a5434981f9170e073c4a94065800e01942a58203041a04b47b881b0800700dc15c854b189a048400187bd0e563b7c029854b189a048431e8647207e09b47ac8080800701c437286fd02d6000a0d8c54b000206dc5b7412d8572001c626812100e21a6434886950d2607e40d781b1039e029c4a587e3129a14341e98bf3012e04b438041af80021a443498eb3035e2d3a106c2b90d22152c00086990d2a1a4c5ad8c1f0a1a3f4c0fa8bcb129607447a28b7e8407152c626812100022d645fc8bdf1812013c216850d1ee200045ac80530a9630240388b7d014e025c367879b0ef215442998c07095612bc2568b991802039c0128ea881b71b3c04b4065800e036c0328bdf05723dc45f08bdf17de1a6434b86950d2607e420d8b7b07ea073c4a44065800e036c0ef8f7108921a442a084ab0a9214c40278c4d0d321a5c34a869303f2106c10682b900ca306c5c481cf129a252c045c3d112910196027812100e2108c0328b7f171602bc04b808b0d9a2dd43d582031f49019621182b9009e014c09080710d2602a41fa809712921b240e781d10f762f2c3a9803b08a20dfc032420d88921a442a084ab189a04840388bf916fa301460380a70846025c60986cd18021eac101c30b071240a20efcf71022905ae0e58f9e822b1a6434b86910d2a1a4c0fc841b022a0ae40d8816b183631a40e7850d129506c634c869503f21a443498b7f171a1434076894a82d71a4434983f5129228dc0e7850d183d045634c869503f21a445fc8b7d1812301428683f512c203b67e98bc881b73134090807100022d5c5b48b5916b6013c0578423057204b404b86cb0f7a1bf40d881cb039e07345a78b5500ee1f8202ec0010d222d5c5a88eb3079d005608a8c08800f001c00080ed16a5001e003800101da2d82003c071002a1a4c003807b042a072400c81c50396077c80a812101b642d4076800100ba2d9a076c0ed000d01760008b73085e2d5c027805c81b701c409080da82231a9c59340db802a3e6c7c68693000e01ec10a81c9003207140e581df202a04440b5808501b505ae21d80a282230054349800700f608540e48085020b18f432285a900021a445ab8b7316ca3acc3a140158d26001c03d82150392000400a808516a500560038105088e1a4c03d82150392000400a808516c10416349807b042a429200ac071002a0404003807b042a1a4c0e281cb03be40540d58f8d20f2036c076c69300f6085404281c881b7000402e8b66810b0064034c01100c501760008b5716d22d545a7820f00660fd40548009a0420222003c6450c7a1a4c004801520e2048408f821118722f9c5fe860d173e3df42e985a9186e001c2c5810514b1005602e8bb7024a021400a8b9280bb048408f8211173e00567be80148013036c7c486490c7a080c14b805d20e201a4076800918722f9c3068b9f0ba60b7c059812d009e0d5c3488a0f210611142a084ab01c21b643cd86f1208a05aa004c6490c7a0a5c34982b900122fb46338ba28013192431e829701b60d5c004827904ee42245d540818a1a421c13b8bf280130ae434886930ff21fec4f089e507a6143408885d307aa02cc5fb8c7718e204b42a084ab0116038436c879b0d5e1bfc00481b1005602040e5820c81db01a402e90710c7a191434985a901da30e45f38c370c1a162c2e9822f000d03b631e805d0c8a16a403490710c92080c14b8693057203b45f68ba318ca3ec413b89e281db01a402e90710c9218f41018297057203b431e86450b520b745cb827106022f9216ec69304ee2e845d581110da109e68448bf681db18f432285a90d2627944f185d317ee2e5462d406980ba41c4324863d04060a5c06d869117fa300c5ef8b99181a09dc217806906ae03b422285410956022c2a5800116b2014c34b8695180a02a45be803704ea10541d8806684eb00dc083c077012103b63489081142501a6322863d180216a40768a1c80bb192431e8203052e000434b8695043604040348ff3176e2ef45a98baf17262efc0298277020e111c051807704f20172083cbaf172609dc31e8647002a2eec26c8bc109662832034c1010436192431e8203052e1a5c348869504ea0b7402c8357088e180c17181070a8201dc25e836d083601a461c86d318822e0c61e83f507422082034c6910d260ae43fd8811102e20341e8830100d10b8e080821b0c9218f414b86970d221a54051807708360b8c61c9083187624745c142e38d221a4c15c87fb1022205c406908707a209dc5f642dd8c9218f414b86910c8e005426c812b05ba30e45f38c37187e2e7c259850d14020b7e139830118490b76323863d002a1364080869305720b7c84382dd17da314463082770966277a16fc6910d2627845218301113603645cb826f17390b76323863d09b21a5c34a8693210e14345f98c5704ee27944ef83d109622774637841b082a00dc767412b8c9218f414b80010d221a4c5ab8b5116c23acc09542758202086c324863d052e000434b86910d2a2d645fe8c0317be2e64029827704ea111c051807710021ffc13cc41b07a21ff213acb990d22) (ReplayFast.packedGroup 6 0x134a37fc0ad1ec11bf60228efa8df71a4c78246f380de430a378c0011d651bbe0228fb48ddb0e8c77a468f8d223b921ecc6530d1d01860258060811301bc044435f80a20d7a03ac07507b10d76028835c86c301441b040e1809a038206ec04d01b90f5e03a83d6810f01bc04341098ca60422374c0551f2d1b963d987a48dc71ecc3c746df8f661b7a36cc7b30f051b5e3df87048da71efc37446d18f561daa367c7bb20b91b36398871c8d971cc438646c98e621bea361c7310dc51b063be87628d671df43a846b18efa1d1a357c77d0dd91ab63cf87988d571e7c3c8468d8f3e1d3a345c79f0f0915ee3e0857a8d131f043c946878f821e2a31ac72f0edd18c639787588c1f1dec3ce460d8f361de22f8c79b0ed916063de87348aff1ea4318457d8f4e18c22bdc7a10c6115e602b8ff68a7301ec78745378ca61a3229ac0451e05148e02c8ea887cf01f41f3409380ee024a290c6550af505c602b817087d301f41f443ed80fa0fb20bac05702e905ce02b817282ef015c0bb41c980f607220e0c07b0381070e03d81c2838b01ec0e241c780f6071a163c693058d147e348851e8a3b1a4429044a98d22148a22ac6910a390dde02c837681d70154075409580ee0252074c05501d1039e02a80e6889719542bc443b8caa1602210c6550af90fbe32a857e87d7195c254426b8cb209aa1f2c6530d150b3634982cc85931a4c16442c58d260b121eec0791d31043e03c810e821b01e4086437980b20de21bdc05906f50dd602c837487b70f34040400780f6001a1eac0011f810f4e3348766879f1964776437d862a3b9a0bcc05702f10d8e0008b7286b700045b7432b80022db2171c00116d10b860008b6685bf00045b242dd80022d8a13cc00116bd08be0008b5a845300045ac421180022d5a106c00116a9081e0008b50840700045a741ef80022d4a0efc00116c106de0008b70836307bc35241af844e3f420b5c1d902571c64048c79f0e11023e03b8091011e04ac2f2812d85ae07d2095c0770122023c2f281ef1d3d042627f866b0d0d04162f284148203005c012837681ff01dc04740e580b20df2045c1830115025e351830281170624668408185f2000a032c00116a22d7c1398b5680c71a445918ec5020624ba015c02506a5001e349900680073d7c001901701022ef4838806517760144215800717662edc34c830300022d4c80b8bb104163e2402b8fd300c62eb4007802b006e00f40e6808b16ee2ee45c980a707ee049400440078102000c000800716a502060408003000204ac5b04007a02e015c34c8695000d0206040812b0005022e02b828501c9020604082b901fe000c80b809700061a6418181010022022a04bc00116b62d9c34a8b73012e152c30f81048117405c04580770d321a54080812f1ed90406000806516ca089402b86910c7a1a4c3238171050a3f545a88eb316de136484a408b80022d6c5b386990d2e1a4434a869303f22d3c0d781cf0a9625344a5841b011503fe001901700ae1a6434a80ff010204b4003c101000e085c02b8108825b00045b3908916e504ae01c8f8281ff000c02b800101fe04ac5b340ff8006015c04080ff02573d3c10b901700ae1a6434a810103f6042611b8f83002200340b9900d0145040602b8f5a81ff0ae407f82b900ee000431a86910c7a1a4c1808b5f0d1222742248eb314a20ab444d40ff800204045b486970d221a543498b4f08360fd44068a371d66112444e40818006405c0008b590072000480b8f8316b101a6097815e80cf0db426a4065888e40da003cf4f03f5000e0018007175e2ecc0008b531fa605ec5d6405d80f63a92001c00700062f9c608800116c23f4c0bd8bce802b014c01d80668007001c0018bed1832000402e8b668007001c03280030a960484038808101fe005408480531e9e3f4c029807b0d321a543498068821301ec000869316ae013c38781cb038e04c47e140ff989a1a6404086950a96187c34980ff020a3f4c0fa810917be2f1c5f782b9039a183c4a741098a9604147e98053024201c47a7804f17921c440bd8bd4820b00043498b5916d20ae42e98fe081ff03fc80c8ec4810300045b980811845025e0008b591d66292a001c0070002000c5b38bed183201767e9817b17a5000e00386990606019400086910006042402e8b5717e6014c28688471e9e025a02ec109002a013c04b8f71020a04ac02e80591e6d04ae157901f1f85025e217801500f6313409080710d321a5434980ed013a025c7e9806983fa01a40e3409780023acc5b78fc5012e1b3c3cd872d0ef20b8429c826d095603ac02e4109802a00045b980819fa604aa00ac07b00021a4c5ad8fd3002a004401b9009038d00560008ed116b5000e003800102d600545ab8bdf03be04b40018a4a802b001c032816b036210bc324863d0102005414b8f7100b90056217808100ee019400382290d221a4c02a80a3002a081c15c85d303be000c526401580022d6400a843903bd0206027800702d60194626812100e20004040812d16fa2d6400a80a703be10e408480968363000434c86910d2a1a4c5b98c0d204e31dc7e9850d03ea2f740e6894a82d700045ad8bf9041a077a095cbf702f62f72076c07b0d321a543498f6703890196003806500f6088434981c90032004407680630d26088403d81c90262)) (q (ReplayFast.packedGroup 6 0x2ec65ca884a8fb31f644354b7d85aa09aa421c1470ae120c627f8b7c905b20b468e83f31a3120b61fa83f71b3d1fd63348cd88fe7026400f81708fe30ca40a38d3689fb13f45be47d98fb2202a3edc52d17611f663ac8b870c1e1fb441687df172a195c3ed852b0fb21a923edc6a7172a1f6c42181030fe206b442e47f180f601e441847db8bba1f6a3ecc2d50fb21a9c03b807910ba2ec441a8083177a1fc469447d98d4e01ec03c81ad178a1fcc14f8db302061f645d888428fe71fd45d887f2905b1fb441687df1072183c3ac807d00f22f043c8851d095220fc3ebc53108de12d43eb4bc1978e212c41a810317812f1e353807b00f22ec4421885d020606b4418c2a31b651f6e4188bc10fb606b45e2483180f601e43ec82a3106206b46d94bc1813201dc00f8079010605c45e04bc580ee01ec04182a31a9120b63f6852d0a4a20b25e0cd291a1e09cc691482d8fbe20b45dec103109520b63ac809900ee007c03c817105da20d4041882c8aff15fc5ddc6c109252e8e2ed86a48c1f2e8c435860f176e1fb25d8c5dd17612ede35387a110cd2ece28083ea972f15b45c7c68b0e311e8616b807700f608d45c747498476095a307c749103d019e33780668be717cc3078fe48e931e8400f81cb0dde1d2404c801f02e201ec6de83011b96061c6e747498132007c0b8807b0e922e5c65681991bd52e5e03d830117811e8618087a0905b343c69182771a551e863d081ad105a14943ed482d803a2edc7708b968f432e8c43581cb170e003400f83011da22ecc5dd81ad176e2e5c3d0882c9777026400f817100f601e46d58db1030a32625d9c00d1da20c0404c801f02e201ec15b865917662eec5de8bc1195a06446f34bc182fe05ec6614bbd8132007c0b8807b1b7a372c0c28c9e977700747704bb385ee0c040e58077035a0ae45dd882d17652eee0e881cd1aa520b617e86a5001a007c0af85db0d4e21723ecc7d9020620b25dcc7151fb52ede03b807903a207346934bb39a6a073c6e94bb180fa01dc234841a975f171c5d6c147175715642b64b87813201f417680028fb72e1c3ed4ba989f22e9e3358766972b01f403c852717292e9600680ca9747007400682b501952e8623884e1092912d633380d909c212d43adc75b09292e7e2ac81ad07a217625cec4951737095c5ccc6cd0ec92e5e03b807b00f234846d381cf1b512e5623e84a89727099c15b4b918b8615b25c7c5df03f11c9e0d682bd0bae1ab43934b8d8d1615aa5c5c14713c52e2604c8236970f040c4204b83801a007c0af47f185460aa43f8481d8cb220725c0c02d00c2403c3794b7f8d6a12525bec66b07c92dee10e813702e52de65bb812f0af219c410b815f046e056c2ed855d08960be4120876f0ca20a4424f8eca96ef085c5b84b758086024a5b9c13d027e19425b8c12f02e52bce0598af296df067c5b18e0696db39341cc8e6096d3111c1bd4b67842a070a5b2c21503ba04c40e04b6396c633540c48df496c706740c1819b197d2d862e285bf15252d7e3538b4296b716cc2dc85ad15192d663538aa096af0d940144b5180aa2d425aac5590add2d4e33584fd0ecd2d4602c84d6810f00b41fa8086969f01140684b2187a234b258dc07b043e028a579c04d1f29297e024802894b3158c526c6710ca1292e05e80e8948711141bd4949887e252251bc66d05620f92507c4f509f60d32500c2e504920b124f2c9e50b9a170c4e349e593aa171c4e242719c0609c46c249e38aae15b24f0c6870efd277e29586a493bb14ac1f540d58906147a067c0d5001e033a4b0c64b0895253e23e8f32929b14f41f4494b88fa0faa4a4c31506ed1c2e3fc870a9283176c31143558ac2053c290434b8696004c1aa492b8ece18fc29049258d9a095248ec64d07dd226e21b846c90b7090c77c48598eba1e042b5862b0925211e33984d8904319cc148481d85aa1a9240ac34507dd204e19f8f0c901f15840144801865a16043aa47ff8ac2157c01447fd88fa11523fdc2d30d491fe6357811a8fcf08f415e47e38262070a3f0c5590bb11f0623985128f7f01dc05147bd801e056a3ddc52909511ece18683af06e91eae02181068f532e14853830f1d911e9e13387a5808a05823d0c6590caa05823cfc79f1c7e0e7471d479f870e0e4471e479d9ad6162c6b246178436185c2fec43d0bf91e6e05e90108f3302f408647938186090c08647918906149429d84548f1f02dc086478b815200d41fc80888f0b04347ae80c508a91e0e11b80a108d90efe1df8f768efb009405c80bb01ca16462c885970ca107b62b3865083d30bfc1808f45007e07b40f481070e8214bc32b876e86330c6418b86508ef714b420a477983e20d323b7c2ff0d491db621c83768ed709041354763888a03923acc01d20211d4601180ca8e9f0bec3524749801a3b423a3c6190d491d0e21486ce8e83033406a80b904d51cf627b847b1e651ce6183835c8e6b01241a6460188921802399c2271db11cc622283748e5f10e41ba440f881e041a396c30d06991cae013834e8e3b3ba40af47118ca61a92300c2270c011c3e18680e48e1b14bc35247098af61c4a0fbc43901c907ce0fb86a103e51c16186835083e30c4c1888650836307c40d84701852a039a047c03f011d0a56339828e851b0a343218294801301bc00444d189a2) (q (ReplayFast.packedGroup 6 0xb643e34c678a4a043a5f0c01317c217ee12080ca8bf317e405085fa98cb010c07f4c6188e6124a62ec519021d31460ad83ee989314a40874c43870e39ea620c48d0ca130ee32585a49873049c25980dc8827104c77b4c17982e0e641cf8e88986f14a420d4b5d82fe37523cfc65f0f6a1a1201ac79f16ba00d402c8053186e33a42a88cf7072e33f261bc053186e15445b58cf2986f15441c28381188130960f48f4503ce023a5b5c38b18491e7e3cf839f07322dac01a80590aa23a2261ac1d301111e7e5b58b5d00b21e7c60bcc391cdd30562ed885496d70e4c1c6838716ba1e7c73d4b5d986a00d23cfc55100690e3e3b286cd04b900d601a80170016099629580cc806b00d413285310aa509961bf838f00022dac3cf838707260e446248e7f182e099475b479f871e016402b879f1c2a0e9c70b479f96ba0e3c5b5800106fe016461d879f182a099461b4c3b830a0e3a5b5cc51071f01640298c4300b2014c1c78cf916d60cac132837f1a120e146778c37982e1a921c7c26506fe014c61d8c37182e31741c781b70d4931761bf8c3b186e016402982df0d4931561c7839b19d1311e17b800298330bf43524b5d96ba016462382651831311e132805900a6310e66e8ce3071e33925aecc4706fe016402983011886314466e8ce316ba0e0c66d8c171d6d314602c8c18988701646218c5107220e347304c519caa0e8c7294c2f985e39c41d38e74985f0e746174547870e0e4c1c88e7e806b0dfc01a854718a20e341c3839118aa313473e85431ced31562a38c5107220e3401a8c5518ba09947304c5d806a151c628839118aa152c1328e6698b7052c62cc25d18af2e3c2b84c5586fe0e1c1c88c4918aa314a624cc37189131561c88393070e00041bf86a5182e39fa629c39107260e3474a4c51806a151c02c8c2b006a151c2a58c50982f027c2058c1708d9314602c8e8b074e3a3a2a3c03500b2014c2a38efd19fa01640298efd1a1201640298efd07123412132c017001609940654c4d8036002c253852d0699310e02c805319ba338c1c48ce08a8f00d42a58546987b33f41c18cf2986730cc67c4c3b80b2014c61d8ce9073633f261dc05307060e3c6794c378036002c32b865506a1151e029805919f6341c1c78d0a806b01640298c371876151c67d8d0b070a30f2004c035039e002261ecc3519e130ee61b8c3b187a310c1c08c4c989f42bc1144c4d80a630d46794c47813e014c00d90bb188b0f6c1704c43986e30ec61e8c4180a6341261fccff07ee322261ec05307160e1461a8cec987730dc02c805319ee30ec1cb8c3519d130ee61b805300b233f261bcc37070e0e7c1cc80591876151c7474c3b80b215247434c378a9230da61cc3a51ce930de61b838d186a154473c4c3780b239cc61ac4a517fd30ce67783851a1130be1cf8e8c985730ac1d183a51d1930ae74283a71d1130a6342857b0f591ad635a8684984f1c6437c81a4984b0e146764c238aba148260fc64b0c7e13525fdcbfb197d169e38a825c8b47169c31f85a2983b179477b4c1998320e9c60dc3911cad306672a83931cd1305e00d800b0bba176c1a74c13813e006c6094af3823e2bca609c5dd07d130462ed844a981f155c2b54c0d8a522072159c66d05663362604c5e30d492fce33682b117e5301e2588d74980b370c0c88dee98071c2412a4c0182f605fc6694925924a278a5ffc017001603325fec4a30d492fee0bd8cd497f3061c6504bf785a21a925facfe30e361b045d0491d846a057a3f7c18502fe37423e3c5e302aa247413547c38f8e0a8414d87c28f8f1f1c15387ee97e7015c02a824105252fc62ae85a497df192c32781408e970b4c1634307860e0e0c1ae4037806e3b0a39bc7370e952fb62038beb861e0f9a5f4cf3102e1038608f80b301c12f9e17b82fd05892f862428bdf863a19425eec0b9002209140654bdb89f6154c5a88e9a97ab110c18e83e88eeb1ab43ba4bd381ce0a5a500c2cf14012f4602a80e7003a028a5e7c693059e1a925e6c47b179719cc32841f7878e07dc1e54bc9864e126c3b087650d161b342b78bc78c5a09625e2c327178315642b54b9d8c4e18a45ce4863864a17142b548578f1e147a42ac55d08951ace3598786907719cc26748278bd6156c2ea480386660d0c014402b801e00aa3acc75910151f367288ce7070e39623acc8030c1e13f43ac860f10aa1f341508827107603646cc485582d2026440f8827003e05c4176807b00f237ac6d782b91c19201e6f48dff0ba63822401c8270132007c0b887d70f42183c403880310aa215c43148078d4e201a42bc2a302d2381a403c8270132007c0b8860f10ae201c0b48e0705421f4a413cbc10fae1e843078bc510aa16ec2de886307b2209a5e2c5cd1782183c2e785b710ae0f644114bc18fae1e845e0866910ce17344354bc18132007c0b887d70f42183c04d8cd9178a218c2e38bc110992f16353860f19b2026400f81710fae1e8404d85c3109e2f062ae85ff0b412ef62ac8bb18ada24964928788907f1dfc33281690d0e163241cc07700f6178c0aa81fa8fe738b46b181cf1c6d1f5e3eb881e8fb3174c6fb47d790161f643f687df0c1e1fcc04c87d702060bb441c81ad10c120e603d80791b6636ac1378db48faf183c5d8884b0a4a13f403e80790a3a12a441f87d71071) (ReplayFast.packedGroup 6 0x3b042358fb71f653cee06786570a4e3efc23e851f01fa1e7c4e9892f131e334432b8527179e176c59a814b16962b14476808305563cec12e4fbf8bbe1fea7dbc5db1f6b10dc743ce8707d12e3e5c789e298271a4c609479f819e1e7c29585030aa610dc7608f6707d211f418789dc9f5b1a7c30d4efb842e18723cfc0cf0f3e3bd666883ed1dcf009400980ca9b7b19c42b286509b6714e416248638c9619044314d279df20b1c10f81c299a3195c2ee852f179d304e1248bcc90c705b42d4479f819e195c1e6847d0a4e2f3c2ef85db0bba1e7c43189c711f626b449d85590106304c190832507d614044d34c13828e0fea431c79f126a1e7c06785270cae2f3c2ee85db0bbe149c23e83cd132a2b2c59d814b010615641fd8321064a0fac2808aa28f3f1e7c47e879f019e149c32b8bcf0bb60f344e485590bba177c4d7893d0106218c7d689a890c70c9477a88628f3f033c60985270cae2f3c2ee85db124624442ac8fad1f6a243426d84f50b8a218c43a891b0d160aac3cf4c13819e11f4293851f0cae2f3c2ee85db1b7a304c2ef80fd1dce0f347d68fb509b613d40738cd11b66349c2ac8efb1f6e257c4a38863171e385a7dbc08302960fec19288b1150627bc06580d9008a344277dc55912ce29c40a585c51df615b2693cab9130a285c0418f3b1c2d334669385591f6e33444c4895f10fe19742d6886305563a8c3424cd18ab2020c0a583fb064a3344458865d0b5a0aac3428fbd8b4e1eba7dbcabf12ce16b40a58efb13c5349e55c8b31130a2a44470865d010616e41558d270d093ed6293847d07d63ece1878fb1808e0d3a7d6c46b1b5d3eae33786509f533e145aa4fa7972e0972693cd2702353e9622186209f4719c46364c518bb63142695cd2b03453e862f4822b0c3d3e763458b8a97772f045dd87869f3711cc2388af69f2f177c30d4f958c8633627c9c329064e29b27c7c29b04a93d9e21b8f669f1b004c07f4859865221627b3c46917093d664a3897b01b221fa78bc52d1ecd2e6e5cd849a9df71dfc3c486890d9a1f847ac8f169db33bec3c34db38ce21a4c03e8f0f1402146c6d98b731db200a27c5c23b0cca15ea407c43b0a420d1c4074f89847609527c2cb8f04b93e0e80d86229f0340ac3114f7d8caa2f3a7bdc67105253de6241883a9ee714e46b54f6d97362e827b3c4690aa53d9606c8f618eca1b0c07b4f5b8cde0db42674f59835628021fdc3fb0d6615ba7abc5070ecd3d4e1fd86b317813d4614c8cd897bf0c6c5ef4f4f9846168c3108cf907753d2e38d8f438d5e045a79dc7f90e353146013801318a13ce604183fa9e6f11ac30d46398c721a92792c6cd04b53c5e4b389f5029608ec12d4f0f859e092417282c698a30c741878c509dfb1e1c3c486cd0d823bf412d4f0d886e154a782c1f503f23c0e02081069dfb18bc24c4efb8d82126a77ac6b307f53bb618e85669c7f10dc71f4ee78916042c28f4ee586523c2276fc66f0b3d3b66349824914b13b3e18a843f07d13b361e0803d079104fe09f81c89d8314bc1ff843707d611fc23e90a68ff71a4c3fd4d659aca135a75ec2d70e213ace3cb86d917813aa605b80ca8eef1ddc15e4ea595da1a9c5774e99804a004c0684e8f855a2222746c48500513a2e36087869d0f0c74187844a827f04fc09885209d0b040c3e04e7d8c9618fc2674e79867a215273ac0bd021d39ce3d78e718e2a1d7412b8e6f8c5e1252733c4430bfd39862ae86690b3d395676b86509ca300a41288c2b890e1942376cc2b0dd9211e24380e3108d2db65b68ce29c9b18cc3524e3f8886187a3f3c7e71e4a3f6a372c6e50f2e176271ec4650a0e154a71dc33d07dd385e14f87489c2b0d1c706c15707dd37de7ee8b4a90cb219435388689bdf1a9c4eb4dd393ae374635389d89b970e3c24d4dc3826e08740e44d278f621baa67fc2210bfd30d6330899e96df016c5b744b78cbe12da612c69518491df6223877c985f113467f4033806630d23f7c1890fdd2dae1c98b6a8a8f151c6174bcd8cae2f325b0c5ad16c112d623884b4976714ac5d946f38272349a347c5ab13c5027e05286f2813b0004347401b813a015400d8691013e429c02b8fb3000534de1218d3690730b6441c440f807e103a5c3c693170d36f62ef85dd012936d602080929b6336c40e14db38022004c0e180a107d136c611082150c4136be34f8da89b57112411080a28f67111425e87b2823308ec14e8f17023136a628085529b4f04bc0b84d9f8ab22e426b5c249051d2e460a48b909acb20ec7f54d5389ee0faa69bc2d105892e2e2d88b8a9a6b085c0bb4d2d8b62051c0d289e31a571e0437b4d298046003c0b04d2784fe05d2690c12f02e907a632685a4811f07a4047475b84860b4416344b788e212dc26f875a9a3b397c73685d31c5934661948b54896f137c23884b69a0f198c32f8b448b9717042da85cb165d33fe1c68c1699f72a5c2f58a9c99f319c42ae859e99e317342db8a94985730ac77e4c539df2077437d46ed985634143768d089857314c6154cd58b9e17345474cd1952e0c9455f4c998b5617042df8a9496b72a3c5ad8a889913131479d4c7780723b2a639c13102bd31c602f88f298df149423e851e98db19440f88c6b8aca00a2634c30d0e5d301617682cf1df114e609b853896bb30140c28b5c8f8f)))) (q (q (ReplayFast.packedGroup 6 0x3cc40ba430788620c1a895c42509620c1a894c42b06160d72722c0bd18b90bce17986a48e8b1d743a2427784ee3912893c73f1dde0372892c33f182127864f0858ea247412c0a181ab03e944862ef82350c39447e32b849d0ca144762ed8e3d867e215270acb850bba3d9c3d44c258a5a38f234dc69b184920562f28e14814f178440a4033814e00ca876c52521d90d562f183549297149c4a54419816a039a20bc4190d3e105a88dc3990062018288cc03b1e4d445e11880a2a22b011c78380cca2270b643525111808e0d32887cf2d1e2a3f8a790c473092a3c847964f819f02186a886c1fd03f608c40e4510b80ee01f420e4c338a8e30ca884c0e309aa4304269510781c60a4a882d0a12159440e2fb8620a203089430e50ff8abe0ce422545998b32194287ec473093143ee33885a4a1f304fc0fd50f787da000a87ac04701a143ce5c28002a123158486f502b8ce640aa683cd072121387e6f18d0902fe387a878c24114b143be51a84ef114507560d681d4a1db14ec06a50eb9bbe358c0e88e2ca1d301140ad4f55845e3d5410150e78d9a1ee43424c2b8cde30aa86ec07900f63be27d2c07d21b9389622e8fa49b9b1a448734d559b9a38946aa81d11bad37366e681cd03a635326e6cd39039e3732873d0a11795313e1178003189e083280ac641202943962d1908906f9438e10a81c49797120c5e54ff7a1123fda628cc5107d1438610a81c09c6b37746b081d31c69437e2ed85209eab3d5435481cf045140c609881c6826719340999030a0eb3c3c17b875b056d2c360d687e68f7b008c3de4af795ee41d458650dd861e00a2747c2a91d1d436e1f6855f061e0fba86cc23503f9435e11382eca1ab187423190c2a1a7195435290d18c8a1482867c043069a157c29050cd843e0722865c9d11275313e4b18c4ea19342ec00150c781ce0a4a817c655217e1954856902ea18b088c0b950c3844e180a860c44506ed42c6858899495e712cc57950bf84822f2a380c701051942f671f8b84a16f19c48508650999b16ec54b47ef999a328c3f78dc0834705140d150b5828a3f6a859c2930183030432849d1934206b44e850b1969606b453450af87160e9466e50ad8ce630aa855c5210c9a09aa854c245048e00a2850c24b215133368508ccca153093401450a5992e12cc67e4627844a05ca249c6270925428e7018ddd02fe338a850c19102f632c284fcce51c6e0614703509d8ce6121c1268650a13720ec33990998c9e0a3a666cded0fde333284bc6750ca12d8e5b181a1033a062c6575095817202ec328508fa11e37b40c68ccca12733c454985bb153d424632e8b08a11f061c0cf8cb0a11b0b9c051508b91b213ac5435087a116421c27584dd11a5422e56a88c709ca29ea843ca8309c222c2842c21b046d29f622283c894f3139c46148cd919a421a4aaca79210a13ac2708a8087bf0f7c76a487995d623bc2708b1087bf1ea41ef8ee290ef21e427484ed10ed21e64aa84ef10f1255e4ab84e909da22aa4abca7509de230245dc4e909de22ea43dca7d12ae13bc43d4a7d89c6139c43b496992d213a426f895692d325a42718954919b29f446684dd1155422633785a094fb13ac2708a7ca10f2b3c46084e514e929e656988c509ca29e2842c8af09ba2342841d01109a9420632f8b12a0ff198451349cb8b5a16fc4e5494d929a12a283ec30d06f141ee2ac85d4a0f316bc5a0507788d60f2283ac3d1155d41ce3d786849edb051c7b68684a0e303646ca506f88d64152836c36d09f60f1a835c4fb0aa541a611d9046a0ab13ec82a50658ce21682831c66d1ead2eee3348f568b830c9c2e08bbaa0c311cc23c8ad29d3b116c05147758eea3a724cdc2a913360a94442505f8a7234da82ec66f0ca231ae2b18c6aa0b736f4014505980920d3c013815ea0af2d541e8877f1e3a144282ac36d0781414e2ee841e9a330ca476c8d18a0a3121452c4eb39d66412a601c23b053e300a7b6cea317551c26384825a8c1b052c826429d95b6236411d829d1ed914ce7458d1881b7036c30685329b6709246d98d6aa09f08ec14e8256a09b052449e42b18cda0ac466c504b8ab2175a823c14b177941162ad86650bd6410e0b4858c8f831f043ba85d4a0833fc41e1503f89323a2c5e0503d8b5e278a81dc1f1069d40e67e983c4a06f0c640725035807e0342819c22517d140c6225804902b515fe238857ea05f1214753502d88822e12815c4850ca140a621b8b84a04f0f3419084149f1f08ec0a28f8ea04b200c22550218a72407e14082c4a0370d0c210501988820fa280ac4831f8940262ae9008a00319bc800500f86da0f22806c13116cd402e2ae8420a0130db476f50078bb6308a801c5db087540061b685a49ffb0044013834c949b19542ae8a4c9ff73c04267427b8476198413d4ff99fd63aba7eccfd905893fde1ba85a29fe7198432e8a1c9fdb156c2f585d69fd3085411b4fe78b9a16ec4e54fe5858e0b2403d8fd89fc301e403d82c89fb3093c12880289faf15840a04fd5814208da5d1c65517453f3e18783e89f9b18bc12b4fcb8bb61c425e9c2e504922f4a7e4c14504a93f1e0b68fc58b4a16847e1c44706e939e62f08e789f8308942ff4fb38d2600a41278c6c9ee728041728f729e770c3c1f64ef5819e3bd4067847d0a4e3cec281855313ba) (ReplayFast.packedGroup 6 0x3b22604c655181147ce11a8302a3d3015c8f451f1847a052c12d51ef88f644128f6c6910a52444e32c9112a3d7178c1f74e318c7e19044094e27835a38c26ecc64d0c7e0a3a6e7c42702521b3a64cc4071e752d8605b810e83a32d8471381d11bb12d860e981cf1b9d2d6e5ad8b6119322a7a8f4c12f14bd479e1868374a3cb3cc40b951e38886086c8ea51e18b2a167432845998b261662166c74b0a720b32431c24b10c636f27ccc42904263e628efc42308a1477610d8fd0a3b718c422851d987021ce28ebcb730391039636d902306c1030622380e480eb108c1848074817f02fc060407380e6082c7cc45238632148a52fc1f114bd475602980a2807b00f476840af815e184422b431b88820c6a8adc3ff22b5474e01e91d187623b0a089c11309b1473e13591cd808a03328e5c92315ba295c7908b188983067c0c88de28973130425c8650a39347240e881cd1a29472668881cf1af1471e8508820a37b19cc269473787e61cda8ddc04906a52e060528b80a28f0fcc8a347e980ee1fa40fd509f96f62ddc0fd4dc7802246ea64ec00506b906060c08ddf1c0e05fc6724181993a06340c08ca2993b37040cc8cb0832b06546e381a1193906560ca8197197d32be5b1908f213d2fee099815c97f30efc41748418302063465540c381860432417cbfb105e21045fc482f97f6064c0cc8181195d14561c6838119e5100e201851522d5208e41191bd105d359e1e880831acd471623d8faa9807198460151c38bfe33e26a4c0831a91219e3538866a38311c426f8494970717845c14d25835a205e03e807700f601e40418d4b1a4a0f440818816a37f14ac40e51bd88ce46f2640c33f12c22eca5c1c52f068a442a426c33f1aa51fa6006801f02c10996006801d04ca032a3e7c15b200d09968df8265109a44dc15788190fd22e0c2ed87ce8fd301f403b800d103a000c17c8ed11ea9099600e800d04c91f3e0068ed1013208dc640807b0b9a1f3c3f482ad198a067c711484d909a32028dfc81919021f5c426c7a1107246fc2e6884ca37f171c64051bd80fa01dc19e8416a1bb0b3c86e51bb82e216826dfc6430c9a167a60bc393182d320643582b31902183c3fa875899030264159807b00f2216c6028643190121060c6819f033236fa095d0b502560752408c811035a2102650c24921b9320617b8cd898ff31fc6508c7d039a3202650c1cf03a232820f4c64303d12fe65fc8c9c995b32b42e98cc0a37312941a8485b80f601e442d485d80f601e416982c890b70b3c164481980f601e4168885a8fd31fa442e81ad103131fe63f8c9f03a6330a407c5e1101d309e6138258a28718fc32191428edb25243b6841a9fcb178422547118bbe1c423ddc025091204343dd4fad85a63eb40de8fd89f5b00a40858fe49c1b178c1a48e0c9397041c0fd49b19f5a154a359c6b31361271627d853b0aa5270e3d087d68b67272c4e185b31389226e35382ad110d1ace19489ac87fb0ff4359857082cb059489444018802226a75fcebf225146de20687aaa23702b488d51b58caa195c38251b38a7e2f6a46ec5b311b946c622383c8a35f17dc7e851ad8bee1872766c3c91d9a3b428d5c37309ad46a63388296a34f08f40d682bca087199482151a5a29634d430e41a39fea068a8d1c6870e2546860a4829b04762ef209cc223131605c409c8b7ca33f04dc2d444bd897a0df228bc22317d10c6e18d8517214d467632b829321662f34073472b80221caa8cdc24504d546662f181551845465e2f18520a20b14bc1a283ea9beb44140144bfb9bea2fec6544df59bea06140bf8dd89beb371c0c88df4a32b1a6434a81f5189d464e32b86910a4e1a9239bc30900ea1cdc1965191a1920c3c001518f87d6011c77f518d8a5613d48c5c04707d546262f0843aa30f02dc05d851e9aa711ec6a9477b88d21dea8c2c07b04423f428c1cb0711ca138457050998c824262516c22302e128ae0d68a2b07a228b28bfc22103913a0e21c837a9d032d8c3f74e1b864a15aa709c5030ecd162e7098e191d02162c7494e139d06384c2c28e1a9d0716242c38e82968345fc5a05181828a051c4e3517f8b76171c2e68b2c96832d0459b85b7165d2d062d885c3168145f62e48b36805f00bc030517b844e17fa8bcc2670df945de010834ea2eb1a9c47851738d4e24ca8b8c0b301b945be84a80caa2db3ba43d341c196e60702795c4e30cbe174415486851e563f228b5c44117d545a6285810ea2cf0d3c01280caa2cb3d7c0f75163856a3b1a8b0c4b109e1457e1d68c6886bf0c2c215835ea2bb00b4030515b886e3f3a8a9c00f22a50aee11f82baa2b3412469b8a01056d455e7ac808313ea22e406c8ab0a2ab21d406c891aa2a700941a751518bc6112a09bc137043a05c28a7c0bd01cd10fe21f831501c945360228068a27f44fc254851f08420c3c80c412d8bbe04b28a5c22502ed3c3629e8f0d08a94526167908d1a6e412418151478846114a0b1c04902c54516295846b1b51450e13586a10a4145062b183710b4944fe325851f09520c7480c513d88820f9a89dc64f0c86134a878c65921e144de16a9136a273121c26a5137855e1daa891c5590d161ab4891856c981b1a446064ffb9dc63fea89ac0491f4944ce02a8fe5017a00a2898c58b0b0e395a897c52d0edd06d605781b4a25b)) (q (ReplayFast.packedGroup 6 0x2948ae412d846a04b2605c66f22810c1e2568306978719dc68349558bbe25523fec5270ff9204623d918c8fcb18f432285f90b4a111c3488f0122f6000a354c691044e1f9400d81af04ca318c03c8bc30a9631d4286869305f2308434c80770d2a46140fc86a91022302a5f0c67317c14466029911895e710c457950b3849a42ca86cc2d72219405624490148c1b094c3064b6f84562dba627c693189d42fe32c90be97971a445e5495585ae4362453c8a712a909ee14f827a9b7b092c6de4c6986fa31a420d4f27808a3c9a915c0cb019e011c4a55171823e45c2914c043061e101c1a742f185e21a922f9c2210fc504a609485f29e9f11842ed85f506d63d3a596c63f0c9a19145964223844605da7bac30d1ee9489e0b98b770ac21482912c6691cc22fc461182251b4d488e04881da8e1f0f2c38783c8a44315745f8859f044a487290fc16d0281487622485fea4370df408252198aba029a267c36d0cde11ec26747fb8bca1fea838c4e720e1485e7fc89dca42b051c63e52138a06033a908c4690a5a3b962ee877b18ca106a5c6c329171a3b924efc65713bd2e365c68760a41f1a4423e80450e3947ce16b91f2a41b11b42a9520b964e040c4995209968a2d342f58b4aa39319bc26a51b985123faa539c701202122ee235850891532b5427688d2914f229c27188ba914f229c27384ed14e5229e45384df11513e8e29783ea96a3011c8dc41d383a64724689494988fa2e54348865709ea14ec8768791231a02dc5a8830f09a23fac3cc8d6504923e8c4a44ff99ff2154a903c55d1f55481626a80b52105480e0b491ff81b209f2822c5b7208947e611e825a8d1f3e143474b9182923e145c84b8f829216c45c7825ca3ab0a44149822323c943c615a8f959f2a2df2856c2d5056a09ac32183e48eeb140c76345d587a21dd42ea502f848240ba83ccf310c4d1bde37b81a48f4708fc3d1505b82961e0438a8bc7978e15b20c0cdd90b4105f60c0817c8c2b1854352503f8c9a0934125880318213c4677385671e2200440654b57867a4622492c5ad124920ee8de883b01c62d5a6cec44123f1362667683f519d535de4168d9c83a701fc8e48d7703a6362280dc31906e93ece008802301992d3e1338b4e886f10dc1f34fa7865240fa746c0bb1d19372621c84d699530904878905a983b0b5c2ef919296b71ffc0aa91ea966f00fc0834b2d86320de22e5c1490b8e3e9a2e2c5c71521065624584891d4d06060c0818b032916e65ad85cb166e17142dc8b2c966f172c6e48b3682fb06040ca818902fa32a2319c6330c7a30726e4c5690b9641e2636c023001e057a5d8c7ff0841297e1d586849097177474f4841908238846f2817f1a1921064208cc103323722424cf0f14020b9405e8b7b052d1b262ef82350c451ad633385c709be470415186b48d630ca42b545d78aba406a2c9c045226d130e120826b1042054c07180288757130c31486250b262c641d589c10b8e05241548bb08757198450991370cbe2be432e8b1f0b262c6446c81430bae171c84485a30c960d5c1b68b23150e2eac277805f23fe1e1c35883aa8baf212432f8af90cc2284c32e8b1f109623641568b190b8e050c0b3816f16462eac3c486c9034a016c02f8a8709f63a6c80745938cba2c7c3308a130cbe2be432d85930bae270233cc5210d421daa2ebc55d109621242cf836d150e174408890071fa606dc63645938b261984509865d163e157432a884b0cbe2be4424865b055223642cf837306da2a1c2e8805f0d4e2c9c8038c151fa6297c67245938cba2c7c2ae865f21122be2261c593138217a4088865d163e17dc2fa8b2324060aa48038c150092050c2ae865510961984509865f15f22124314865b0c4a130c33c8a870ba2095438c86ad14be2fc48a090a1215a00a40a789810bae06b4529869318263ecc3bc84b9098a3c5a856d0ad1eff3b0c0db4a5f84fe05b47bf9191240d19e627d846b23aa403a261c5931382044432e8b1f1646480c1549007182a01242ae865510961984509865f15f2212432d84c30cf21744543836d09f60ccc5f88c2d216e42840b6848714bd130e2c989c10222197458f8b2324060aa48038c150092157432a884b0cc2284c32f8af91092196c61884c302da4814903d0ad14bd4816124824d050e294c8bf810d1c8e38b415c8db88987212c32e8b1f0cc2284c32f8af91092196c5f891412142130a901c9c116320aa431485c7240305245de51ff86420c9c56d84f513b9130e32f8af90cba2c7c1b68a870cc2284c32d829311b2130c15584ef1cd119ee1b68bf08b27164c33d85cd164d19ee2c9867b0cf2212c32e8b1f0cc2284c32f8af9109217d42e385d116322a1c2ed8c1518da13ec06f919105ea30b22c9c66114260abc2c94c6d8482157481790068b27197458f86611426090432c884b0cbe2be4424865b11b2164c1568adb09ea11ec8c689dd018e30c463645938cb6197c57c86611426197458f86a7164e17dc2fa824111b213b415685931096212439990b90526166c8ff84d709f62a1a2c9c2410cb2208414785931cd230c425d90bea3ff0dfc46c8f7723fb017c67251fb8cb20b541209137055e0c0c147804516f147e618790a69aaf14e48d44d4f89f6135a0e8c07d0882028a0e6c1d11aae34ec0e68d4ea3ef1a8418151f588ca) (q (ReplayFast.packedGroup 6 0x30744af88b1175e036436e80f68e531ca451a4baf8f022ebc54e47298cc211e492787a30ab22a7215dd24705763d0c394524b94f62a44925925189da22c2925ca7b0cc2493c38a875d0e9226a432c82d51e462a1c24d86910652492a927c7af249b171c342524b909629c2924c5dd1819491e07e810321da2a1a922c52d17e548fe5ac8aa2a4673b9c80c4777847e06b43bb4041808205828f6cb73038d47761668296a35f39d414b515987ee1f828a4c5df13bd220e152829f11051b960d686e4951316ec544477787a211e408187770a25265e5b086fa83a7074c0788c7e8557265c155888aa08f0a8c156888a9c931dfc344904a9abf11ec82e4d5b847a411a643cd1b00ae03bc6af8c3f987e0fd41f98d5a987f39241fc8d5c80af015c61f83f307f2321a6afcd5f1cb60fdc7254da39a1203bc6d14a6b89ce29aa89ac64b0c9e48ca88bc0ff082d410e2f490428017002c91f4dab801636aa60fc00b183d122600584889beb002c6fa4f2780163c9a34ec00b0d3910b6005842c8a1b002c2865113801647b20d7c00b035d2ec60058bb0a07f002c81f4195801606525adc00b16b5074600581d08987002c2614e8d80163a32635c00b18d54176005905c9077002c41d4ca9801632a285bc00b226942a600591dc9e37002c78d4fad80163eb2850c00b216d1ffe00587fe9ca3002c728508d80164562839c00b235d3f660058fd8a0cb002c88b50498016452276dc00b1db53f460058fd09f4b002c7d24dcd80163732817c00b205d3c4e005908c9dbb002c8544e9d80163a7275ec00b2141203e005880e9007002c4014ea78016412258dc00b16351efe00587be8e67002c3994e9b80163c4a74bc00b1db936260058ea68147002c0514cd580163a6a014c00b005132160058e96989b1e543c64bffa29e0a425f9c5e522252d8e36091c0923b15643d1485990b241ca434c5e51d79219632c8241203520ae23486c8901314b423485dd1e2e0f7c07f841b00263b8a402cbab19aa1e223eac5e11d911f462ee8ec88f87002c03b903500523a5c3a2c3351f4503460b69064817f02fc07340579b12321202ac1550bc642aa029c5e1006b14b440e401b8bba1c3200cc4ed0e89002e0298057006a2d8c005803505320f6400d87d10031006e00c82a30069006601a829900ae0154404801785f20a32005c035002e034400582a30fa9002e13682990f860b5400d829900ae014c005801916c624740be401b80363f2c66c8c4d0c7e30423eac0d10fa31f4401a40d181a200d414c87d5100a1dd45ff47d5a48e2fcc43440d1806a0ab43ea4017802e002c415886510123ca45f9850301a11f4615087d0905700d415087d48b8311c42e041db8456016604181da806b00d4415924500b22192922d24507b20ad4923c0170016032a922c0351055490e36c86eaa3e316c46074059802e002c02c8501019936060bf8d80a0ef19542f18eb680b301640299076a31b177c8894e8988d6187a6d4c52b1b51310e2958552965f064465d456b8aae16ac2b54a958f121b348f84a4b88fa0f723ccc799017a2f4c5254a8f951e2cbc2e48a94951f16f42d88a8e8a2b14546828c431d1140ce6f58189199536fe32686430c92193c2d290331b7d30be10f918c8a2b30bc28a8cfc902718fc32085051025490691e8174a47f195c84a84a11e4d48f62b0812f0a4148ee1fa809ea2fb370c0f941058a5a0412719c5d31c651236292852b0919335636581d4951b45f42e38cd50ba22a328bed23b22fa2a7a91dc5c319a9039607280dca47310cc1b0500585a60b1203ac5d300e9307e33984d5183e191c3278df4941b197c506408988460fd42289005011140ae42a8695149937d68158df495e701c45794da1844a05c2245c6a7159112263488651091612240144d778d2a405c0fc4d1b905a35dc68d83f91b4148de2359040a46b10443d550a589de138c467504d894a033a685d0a51a153dbe3258e7d1d9e115253cc4df14f136ae03d8daa858312bc8b840c38582030a386c6570e193b4e16782c493ef3dbc7694891828e4132447c88f13ee225c26f889093ef13842768a0a911f223c4fb84e713f93bc677891709feb3fd40d44f0b8a5a3196234841a8e8b0ca476c86b08bab190c32685a08837106c632841489bb11e408185d48753137478587450751386e2218bea8b5f16bc2ab8e1aa467406c2d452318902032a8e3d1050c96029a873d0e71fc545de0069176a04b156c8214fbb819e20440654f6fa182307a34ec69d0d32401c2ae8339212a3c9a286c355204910b604c90a11edd036e038850d085a036a7b7c6731ede471a757c54b1d5d10be2178fbaa45f11ec4ee4eaf88f63abc4ee522d8d5e3cb2900c23d240147b6326824d2049478e0f98b7b105d47663c8853b0aa611948ec420f8a763c5a105c20f041637a28ecc48301aa1e642684b9989362e648fc51d787723ab460f51c5821a43b28cac78f21d94636321863b0c92193c8eb51858c9a190c324864f16e6370c8bf85a0a2bb04342544a0d8cc228328a0c6671451212612688488a2b0e2c28a47bb8cae47121f1c3e30f75405634991949e1b149478641b5885206d25b7c64b20292cb60c28b6e80eb0fcc03a46378c6e2cb2319c52d0c653d5621291d89a0f17948f64c7580fa478a631cf691ea91dee2ee877a9843) (ReplayFast.packedGroup 6 0x8a42e685d1153228cc0d6895a871f11842e685bb1686118493b867724f2475c34a86a10bc6374c2e885cd08c219dc5508ea524ee11847e0849702862c4c478838f1741125e23092771f8249c42ae865504ca402c2eb832106663af485080bf08de05b424b88030eca03143668d271fc6299a8ebc4610b9a275c93b8c230aba050c23092790ba2173433b8aa11f823a94225832124e2372a7e0c67106da475c67c8bf108be3f02956c5cd08c2174455052ab89f61e4478683e8817f1574338865517e216841b580bea4e3137c2769270a55316ec5a14729884210ec3258728a54f099421092a58abe15847a1450d8bc61432950c63f0c9a191432586550832475294fc173042e07d294cc65d13114a4610b8236a4f3173415682a9110d2a4e2e8867719e216ec54952718b9a233a05fc67122f602fc8d451d78aba19c4132836d17e205b481c88032442211a81cd03908413f1e2ae867104ca1484805869506920ce47e3926485df0bbc3524f1f8ce23c7c7a4886523ad49b62ae834924c9475e67c8bf1238705bc2ff4f1f8aba19c47e2837502de470a70ac439087a33e2230ce1508c22fd623586c8897713ec807446188c249dc2ed8e1501be08ac2358f831902164c89b82af0286054494b80b5016e3c3c7a7922723ae3c7c9368c1109b60c842dd8ae314ba2cfc4c4849b03aa02443b04461897649dc2ed8e1508d63d3c9388f8319021f8c500846117e912ee93b8e150bb63d3c6408521254a12ec31f884917eb19fc2dd8ae314ba273c5848bf511cd4356235800f068640e49524f4f8bb63d3c93c4e15a4ee435470a85db0c36188c2958655253a49c42218c450edd49c62ed8f8324e1491e0078349248e4a7a8eec0b5016e477286ad27721aa3332923d0ff0caa0994225864b0c8a18fc79350d588c609942ae92a10145385670a882b199a49dc60a855d0e6a0c3467c85f5248d385693b92991c2a333278fc5db0ac23bec31f864d25220a5c17a90d51281385632a8265182a401c0248e15004a0cdc188830f1e922dd46548fd32535385660a90070092157433885db0caa09947e287351d7a05b478f85111e1612242fa8fff1c294a6e9338002a53349dc666855d254219cc93f9270a52f099440187ff089549b61328025016a0304936828ca3af44dc0a882af0b26099481f85db0ce64a6494d8ed11b12200c9368365078903060608ecca233111c76644bb8bb64a9c8eb446188c20da476686730bb61b2430d87bd1e923f4c2219297254612ec88c52a788c209941b48e97108d3bee0b986271df5446632a82651dd2446440183c4a54b176c132843b2122200a94bc265207e176c94b929124da0bd44a051d78bb6099421d852106861ffc7c080e323ad4a8e6228940a54319c42fb816f0b414a6615780b525210306060861aa21319cc88447358bb6304439a8520a52f099494b8c1100923af494c8296a52f176c3269296a53f099421d852106921ffa94ec01500d610ea94dc28f02e6189c119928292c30d144b09104a533176c91e86272242056a94bc561052e189c5bb861c901f099421d8337101d4a561329293a2421b240d791f2a5230a4c148923d218927de2af89f688bb11740514ccd8ba2333245fd291159a139c45f529189da137c465528f8a4a1a92946c0270026057a93bd2772513171c944528b98de110494052898b762cc2943c41905192a262e385d115114a0e8fb861ca4ef3f6493b92871fb21b2494152879fb249dc7ec92870b8a49be132926f1b514a1e7ec928704ca3c7c28885f51d354a1e3388fd90d924a142e28ee70cae09942808da924c63bfc80c80cb1d7a3b348d4800309024782942c241055e44dc8a6828ea507033c7d991370b26057a940c47d0a4e45768ae80b7095149fe2fa83730b3d49f68a6927b88320a4a93cc2651d3646b4051527788d61712923c265248e448293ac5f5248d49ce491898501062ae2881c2650a4a154c29e80a31d36440a938c2650145355e12482e51aad49be17c87330c41355e7878a011cea355a936c2e924c1221615682a9110949ae2e388e0a4d3195c348847d0ca1499e6228c62a4cb195c64290a0a4c70d0401c83caa4c31184051525f8b8e2b72175c2eb014549762e38984a4b70b5c0fd4baf975e473a92cc46b1d99495e2e38b02a0bf19647df905e9e8703247a152558a56192c2b1918b069e27726b5c2491ad62ffc166404183ea01040fc45c58ba21712929c64b0b2a136278fc5dd1e3d48be408922ea49f195c8c58f7704f24282926c69f0c39492e40884f5245f0d3c91752478bee028a90bc4ef150522a645484df09ce231a859c5f506d6168a7ecc5c71e393eae3f285a09ef314ec7bc4f43818e00a25b7c52516de45720c0c6710432086c0c04f1d8d4e2ce262fc16d21f52ebe05a8292945742cc86348839d1a3eaa394c69f07d51c8e05b80cc8557220c15546e79e263f6236ecaa30577411c15d45118bba317a15ec47b0a560af216dc4f5245d0af627a9216857727bc91f924b0cae28d411f890d0a561b7426d82bb05b61ca4541847b248e48bc8ca8ff9150e14c429f9191022e1bac37387171e3a1c8c70b8511057a26a416a918d1096257c5158a9c8577243451a872905762a0a394c4e711611b764868a91146a198436e9247022e1bac3d8924c8dbb2a445418729150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc360811b23823c8c07e8b1321da2c9a549c6a7152611940054a939526195c2dd8fab001619dc04a85e70cfa374c6fb8993167224cc56485010a562f3c0a5808314ce34e40d690311a992a4e7d585bb0016119433b867f0cfa374c752899316722b24194814b1b9516ee353800b215e178c64084651f5602fc5b184fb1ede3b7c7f382a90b762a4c3a4871b0cfa1b047918b268b7702fc2dd4b639f5602fc33b867f1ba63a945898a2716c61d22857c6a721133eac809501d816e48aa809c5c71671286632f8661140516ee2dd8a189edf1e4429d852522b63dbc2254edf86da0d542ae867b1b423b7a7e3c43d0bfd3f0619f9002883f0cec20f405585b201527d5c00b17ea03b27bcc63b1b7d23262d688c88e4f156c3934b2182062c827aece9b0c410aee32e82ba9e9f193412282471e13200c60840ed801603b42358f090bb63cdc7c0844721aa11ac4a085db1e6e3e0422384430caa496476892a31e1715343b74f0981da4a2276bcadd09da2382729cae309da239a4cbc3cf0486265a6eec025002603326afcecf09ad3336337836d09ee312623d9204981b00942429082921b193c123908281db03b47a7800a886b0a8c1568898825310d409446e584d631b48e640ed81da1b9432c800b121a303423585011b52037c3108ecd2206098434a8c890b213036486800b01da0b54372830316df11ac937490d801603b437280bf121a0c045b7490d801602fc132890c96df19641328b7d048a36fc1b38f428dcb002c132846b0dca257e93a86208dcb002c05f82650dca24361dd90b31d351b96005925f0dca03b41808659017e2df46df835706da495c25b80d924d51b9e315856e83b70b3c3734097a49a025c0d7862281db002c486911d1cf2305480383210686050c0ad812f0cf602fc0ed8947054624f44b7823b01d9076e2ed800b12be0a8c33e81db11fa26bc4d989bd01be020c784822b24461d820edcf8f0e321c6c04886c103b62454784891a83b7372c55581db01bd257e05f867f0cfa27fc6e5899e8cf719bc33d490da4ba057400580bf0cee19fc33e85c71392051415b8ddd0a02033a372c0bf0b8e285a2e2c23f0dc90aee32f866114090aae29d82bc823303f408c40ed8cfa2e6a005cccd0556002c07680bf0ba219dc8cc82bb16b2177c16c869313bd0aae05f80ed0ba2002c2e285e30aba465c32b86770a560aac77b82b70fcf005413c413386920ce4014400b8ba22d6407685c5181a02fc2e885c501da312460a9007028627bc2ed86570a562f3c818800b026617d462883490546056c3de812f16de28d4486895f153a26a454381ad02061f9a6a5cee7245d33de2f2870c99d3482c5334c498aba173260bc6571abd2dae60b8b6b19d20e5c67b4393a15e33841c98e52981b176c87f900704ca05447a14c05835a020c6a5400b8cae176c2958bcf182a0d2487f900704ca15743379195181a49fc0058f5d0bee19246029190981b401c2ed855d211248f40ad4a33a45e0dc490247798bc2303239ac04701990dce1918dca81db03b42e88b58826718741dd873481db03b42e28677017e466415b929481db17148038c1504ca176c2ae8655017e03b45e78ed7026605443bc87350bea3a6c2a7894081db02fc2e285db200e0dcc0a887790ba230540768a330c7a20744f780350a4a2a0c4af8a9d121a28d4543877714e11cd630d915f0b450dce2e2855d0bb6401c7a48735182a01240ad812f0caa0dcc519863d225e14421b9c5c5200e3054024815b025e15741b98f788267176c32a8bcf059e1ef40998f490df6312439a4e518a9e20723bcc3bb235a05c2076c5c5200e305402482650bb6157432a80bf0cde1de41aa82d7046a448436485f7236e369c0fc8c0b027e03b472847798b8a401c60a85db017e1de476bc6930cde01242ae865504ca3c2c0a88ed703e23942785c2cf0d26195413287bd203a04cc82e8ef909060f723bcc5c50aba19bc93f9007182a01241328655017e3de40a88ed709123c2c3bc834d2322262c6054f0b8bb60cdc8538f0a9ef3176c3de8f490e6a3c2c8e290a696c72d8c38d48bd89de13a445e43738bea0dcc2d14ed78cb209946df83711db938f60a88159190a2eca70ac3371fc937365bd929e95bf42540664a938b762b7a519c55d17e20c347e2495b890e4422407c5e1101d1a0e19c926c8b9b0d147f244618cee3a921c7c803084106563c88ecf1ef102fe2309277032a0e3c05f8a93092f0cfc2808bb308fe3fc40fb40bfa4ee11840ca838f0aba099424b86950b9a0904526847f019212049328d8902da02fc7e345cda4ee11840ca838f092e178c34a92ad067e2ecc805864f202602fa24bd2770aba19c41328c231c7a43fc923844b253a3f1475e834502da49a493683ed0006125c140919924f209e21c7c52b24ee19541328673109a11ec27a8811152644144ee855d067237348508f3b00063ddc1958683249e0a047d5419588c206542e692a8832b0e3c120846124ee19dc132867112b61a5434f8a4d14663f0405f816d1c2a15dc0ca922106ce3b5a910c16f0aba475e67c8f1fa072117c2ff4e158aba1954132900b0bae07c42448ed6946746642ae867104ca44dc81785091e3e38542a984452441256e93b92ad071e308c0ac8151252e15743388fd30cfe49dc32a82af04f2425224bc6932062) (ReplayFast.packedGroup 6 0x1f342958a771eee0abc50e8acf036e145440e826704c22c24805851506fa2cae180869b082e179c0f98b0b826e20ba584c2af148618dc6218675223d2b3e5468267254d287650e8f77094a1bb255ac301105d0e0617182dd07020b7a552c8ef12622c444c88a25158e017c04180d918f52a6e02f8c7e94ef14ac1c98a770e5e457c23f855107d529de7bb8a77153315446194a779eee09e4295881d148a2a342a88e68948b0b542bb833906922df43b583cf1dba3de43ac43939eee0e4c50e83bf877e29141d2839719b5291667283991c9d28761868375088a129462148cf9cca396c2e98e2a8f9b140c8b145c185aa0eec8cd857887270e4c6728e63071a395a193d137048249f2191c5630aca3d0a0c6d087031a48fc0c6850906460abc47980eb162a28a406c8f7719290c8e191818d0a120c9a1a6c8d10b82237a193c5cf1cd10c8e0c6850911de2c445758ba10eca1b0c19382af06450c9e4778f7719c50c8e51280d90645063616a82b505660c9c1a687f519b217e467d86431cda09ac00a8d2119ce0634704434d864e0ad415980eb05aa1fd47638cd90bf218f4321826b002a0114066802506f21f341a6805316a11f363e688cf0bd62c2447380d9143927ae0a38804919f36646c683851b1d0c9e1598327115a27ac53f8a771eca2e82193caed1532233c02f8a4515fe17241934a45856a0b547d983a9239a25dc0e38a45035a3ddc6624327864e3b645e24a9995da23c45d087650d86017c07d45b98b7239b2545c4711625287e05082ec80c7141c03149f984d6011476545958b2a0a4a283c5071bed20c619f82672015141e15a850709b63b1a283c2b51062141c79480eb1b2a23b451180d9161d230672c8e090b1239b2031c0631696136c8b1406380c637da2dac0eb1eee325a227ca9b0b9e2d1a1dfce6319c20e7c72543a98f8e05548444063856a3b1c15a84fd0a060acc0318a1f11d22b945858a9908e2036424a87650d860c8e02f80f880c70ad427e8503056603ac0318323154a23044fc8a75159e113c02f8d93077e324a191c2b509fa498c03185031f260c8c02a8cd9239a18fc8a18159019a3c1c225869f0a92461c92f432396562ad457e8a8b226616d4227832307513e4e2b48f930696170c72740638a060acc296926b0bc220740318feea4d70ad416a8cd90c8618cc3725263856a1fd292fc92f14c63c84591525d89f6065291bc4651e2e177474b4c8993ba45146449236a4b321fc273897a929306544a78948a0f72c0c27388e0a04f1e043ca8bc1204e41ea1efc46907be3c5a92bc47d129a0c3c25450a194b231ac850462b8c561262929c07b00ee07ea5bfcb7f0d09493e39e894992920b6a3f4c5df00f61fa2926d0ed0f2214ec33f50438ab6410a923ccdf19ce174c662483982aa20e416c87c704d60ccc1a18edc9f1b3e3420b424f849e06f4917cb611df1253623e894d18dd22ce295884c914b0cfc5ad449189222f02437c8b309c62292436c86f09c621b2913d02d0005473e19091cea44305247c4425584aa18a4342520f9dba09aa901c55d0f75338e02f8ce2a39f11bc5d951cd85a23ecc12183cf1a4e056439151c5847e480a8d6c6910a4a46328c2c9df0c8e09e45d98f76a30700fc391490d8c8624328a0c643121a0d9476e4a338cde11ec27a8a32870f0e1c672513396560d64545512f814e2e0c9524b5b818e03245ad511d9072178c87f83551e8527de2ae89f68303085c0c04a8f8c7e494a544ca89151d440e32f91409c2b18ec8c240d18aca03423e8c4690fa135de34c8d76985f157c70a42bf857e30ba86ac6990d2a07f400381faa11b3c4c84644c385b2130a5f0c02517c1172e15485ca9953196465450b38482473a824c819209142be32b920e9fc3085c91348bf917e460a7d6cfe122652d6e41c8b5a90bb21747d65089808e1d02838d28107d21e3c945503b8d4e29e281cc1f12053011c1a950138cb2032481d4fe78cde0db423d84f721053f1e32881f1094244427d5cda117653dbe27484ef118d3d6e32c847b1022031c82e4edf89de138c4694e3d864215c2718c00309b33c046ce84d8959f2b3c06c88c09b430cc47a14d6187d6343e23f8f4280171a9c0054c818aba40a481c4a9389f62a4a44ac67b1b42402233fc79b1abd19f6132867e87830a8c44a400b801609941e090890cfa19fe19f8e3d254d19f67d589331f5602fc5138fab25524224718867d0cfe0f047d5800b017e39e46a69199012632046878ac91326020c0668267016a358468b84fb01b22c4a687c2d51cf235348cc80930aba1964132900b18463ecc40186950d3e220c0758b131592264c05b80bb01b2020c89f8d2719d2343a718cfab11e122561568894854b0a948384dcb8a0236fe4a5894f08fa3c34940833107d1133e27b84ce9b5f27ec2768894990319641328c809a9b05642eb4c819b7e0d9c76e45bb864241521e0c6a7019e14ac00585010b763eac33b8d4d1682320419f884d1b5e3b9c3b183c09a9b3eac067800b0a0216ec93190130a02195c2ae8f411c6245ba69ccb1308f22c9a549c4830a763d6a53cca7915a213b446749618bc225822ddc00b08ca2a4c2dd800b067e14045d98729090201140654b63a01219ec1128fc68b771a9c2dd8fab017e19dc33f867d1ba63a944c98a2712662b243a480830e36)) (q (ReplayFast.packedGroup 6 0xc642cc86950bca47dc8bb9153069e3214654830d131612942d181af044e48746214599829a063416a8659178a0c0c7b580770f560cd47a1431997f2054c0a68155031a1964600869503ca179406382630b32277492a864108fe321418c8eeb013217fc2cf4599831a1a542818551151a0b54063849d04c616642e9c98b195d166632c8b2b0ce232a42e985990a2a20943e48829055a3472600cbf9029a063416a86590a562f141818bcf0c8e43344ee8f050aa210525fcc155031a196411a81eb0fea2a340db8bc58a563bda2c3c5871c0603c46c1458781ea03bc6c245858b0a161c2c48e588b0b37f42c28e0896f32de465c839d1c1d2de61d1839519652da68a5882e946337f41c68e00914f145436e426f915a1a9c457418d9eee09bc0c690f10a12229c1958a3104860f3c5f38301081e14e44174a858bb63adc4a04a31831a09bc89b8fb321e22a145b4882f031a09bc89b82d51f6643c45428b69060228c42ed90aa96d3071c45385090af205d480386dd0a220254597cd5513e217240768982950b04b48bf9120881f1b244aa840f231928c613790f1226e06347d981c7114e142451886dc94eb39fc73b83a519dd28c670f85c901da2954599898311be06b402f8cc8921708cc17a81c31da523a64748c01194e06146eb48e99be62cbc6e2488b808e37741a845d5808e0d4215fc12d23e60afc5be426f802a099c53a8a8522c6063416a85d504de1a7c2ed86e504860914120815f0dba004c30cca310dd909be2ea8bc514ea2a148b188a70656063416a86591f06188c30d87e305f234dc30c815916f20a34137890b0dda27b444580ed11d1242e7e18b69061a305230cc6e5048a09040af86dd00263f0c37645d594ea2a148b188a70656063416a865917f2176c2ee86130c321b941a592830c9e190c12182410a2e1b742ea890a97f329d45429163114e0cac7284a85831a0b5428482b519b2153431e86431f961b9253ac18d05aa196436485df119a0ad428488a706563ada518cf3506e9242e7418c32919b1e84949459d86fa31121f3c18b1a3909ce2ce8ce5192e342c1398a06875332fc65e8cb51982323c53b85851f71060e0c18cba84ef011477486511e4e157c0af41839c220e6470e408b8116060c0c292468117022c7118e331c71022e0c4808a84e309c40c1818919a509c665d819b1be509be138826f04ee3652137c27304de366a138c2711c1506367bb818d075223341f390ad226e3ecc48589f19a12378c70f81910af239021f3c18d119a0ea48b1890b04ce458c47483e69217002c22748e9978a368c73443e791d61a9c47443a98a120ad47ca8509056a136c0c682d5075233643fa86410c7a190c1f386e50aa205648e69115019a02dc012854d0a920de428f8515150a242c53a8f2114610ea60c68a9d02a60b5428482b5075233643fa863306960334012855106f21452449c893190e27c24c5c3bb13160c0a0c6cf771836063433b88a70a120cac5fc80532229306e0c686770a12229c1958b5917f20d2c01a852d081628725fcc18d0cee142400588a71cfe34245ac8c3307323a546ee872e953f0e643978e94854b1a9c5138b13054a23c21a6c6a7132506861218d27008e1c8a0c6c2d5031a0a640d08a9f16fa19343a08509114e2f14023803908422fe41a641e98baa07a41b785fe953f06840c6829905aa196428488a7178a306c02a8159239a3ddc818832b187a368c13180cd004a02ec0298f0719260de46198cf1153d324e2ae8a4d19260c0c4c58a1f21ae3fda649cb7918a708dc050821b1fed30f645788ef10fa22842e78e26983700540d0834d031a0a645e288a70a122fe65468da2978b0b54075824113f10d36453834d115d2dae2b185a31cce0c7a5b2c515247d23160ee900c869b23bc1a688c496570904432c67124f50c6618c8eeb2035174e120865910ca0c6477541a1831a0a6416a8f770fea0acc66c864304d634840d08cae87cf014c93541a185aa0a641598ec719b218f4321826b008a033405b87f5004a348431f86410bf23ddc6298b650a9a152440e851f03d631b411b85771fca02841f3818b834216740c58a76834306840c490331c42174c70c4acf83123882045c08b19ae174c66147d99bce1f646f84aa599f62a8253bccad196d14565b58514901f331c67a85d319d51f3663183028b3b340466585d31a190e4e0c687cd0a56167426d8393055e3ddc4078acf13ba191c23f8267103a1ca453b872f1533151c61e4a778aa60c6c595480f89b60abc075852b1eee28748db8267018e29dc546880f0b9e44745524a77860220bc09b81f3039a291643e84e512f128762a986ed088a479a1c9ca1d09b614ac16a8f77072609e440e8a4513ba193c23f848104d636243978a8d0a8e3392522cf7722be29145468c1b19c928763e984e5107916760c687cd0cb229dc1578f77143a324c56781b70c1e099c1308bf9248a2cdc5e28a990872406c832859d105d2f1664a91e3087a34d45e24bf99926183c063852b01922ec41308f77159e06dc40e86590bce116c64a8a990e5e406c013847f0b3a0fac5fc82f516ce34dc63890b1199532561bd8a988c1f0abc40c860e99273ddc15791b704ce031c0748c93068a44743c18aa5094a173c260cd0909823902649cf77151a12946388d08978b48244204a1d831a) (q (ReplayFast.packedGroup 6 0xc9c36e82770a723f145448e1e84ef0b5413b4327864e30ca2fac52b031916e65b0875a8b6b090c16a85af96c2349a13bca4b1df103d613b80f48b331a44251830f1e763b8c78b44a3989e0bd400143fd8642006c5ba8edf148a128c46f8873116e051c0418c7d07460ff2251c05f09ca2abc48c8b01010648521e0c10320ad0e4e16a801b0e56129c5d142778bb615841f7413390961dec234837d070103d62ed83ef0abe3d0a031c06300ca0ad491f406380ca099c0328133056a03d413b80630e562a3420581b70069018e07a8277031a04cc2528355068a1e0c03183c109821a9c852427781ea063425284a7143903d6099802700460044032860f056a06345d88a8d01ea09dc54c852b064f1cbc30c42779cfe30cc54f8d0881eb019415a81330022183c0118bb1151a06dc07a826f8aa2145a07ac065056a04cc008860f00462ec454681b7031a1274122865901ea04cc1228065056a0044307802317622a340db8565064e050441781e11fd104ce03282770726099c0c680650c1e0ad415780c701d204cc137439380ca099c0328393055e0f921c9c18d0192128c0c680650c1e031c13b82b507262a340db82af00520c3419a86ed236e129c180881d0b3204dc0f985e68b331bb42d1843d0a964832251c18d094a09da1f2c17515690f060058062872709dc0c680650672183c7a1427780ca183c15a82af031a09dc06380e9094609bc03282b5031a183c13b80c709462a340db8d0f07ca019415a818d0c1e09dc06384a3151a06dc15783c11a1e0a641c984db00c60aec34286a70f5e1e045a18ac90b5e2ce22cbc175105d145e032818d04c20ad45848514894703245d843c1831a019413b82af018e03a415a900b078209ba1f2cfa301920f9419340f5a3c203d21f2c5e50aa214541be911684df2a341378b5913da2a0406c8d7f0b6a06440bf8d8b0af2361a1e0c06506020f021c9c18d07d61a7c1c943c180ca06343078d0f00ca0ad413b900b151a06dc0c6865904c20e4c34f83eb20162a340db85510a2a47844174393831a2774193c18d0946207213bc26700c903d62a8851480c7019414c839300c501967bb806481e7368c07a80f3192d09ce8a7828c83d3190c32781e902f90196139806502f909ce0328b7d0c9e1924321913703d30b5432c85c10a2e0c0a0d7ca31196101960d78273075207a40c682d500ca12942cc90591e8a0c9a032c2d504e6262c0f4818d0a5606bc32c806513ba252c32086470c9611fc1f28ba31f8a0de413b89970db909de28a8747195d01960f482d5035e063413180c7019209cc4c583a901d61964281849d078201940af928d18e61b7409a8693132e09dc2a4867503b61ff42fa90e48ae7411c2cb88ae80cb14ac2ed8ba3230a019482389ec878315447a2852b07820c0c6318ba3251a116e28a8fc30c410f062a883c104661f8c4c585510a061f442958c450c2a113e1df818b112509ce0f4818d0a5606bc16a80c71e8a09cc252832720b22e8c19c81b704ca3622193c5dd23260f7a139c18d018e09040f4852b05aa09cc5d18c150c7a22ac8634273835e063413989dd0c820c9a1f3ca71190e22c21bdc8eb190e2b0a139c18d0a0607a416a81af1e8a1f4406385930a5619648a6928d18e62cac5008379151241c41f685510a2a32bc0db861501ce0f9a0f4c1af031a09cc1bd83a90b3206bc1bd818d04e6012416a86591316057c25081350eea2a340db8ee90cea07a4657437b84e6063429580c706f615dc19c8d89103a09940db437b831a06bc13984a5146e14ac82c914d151a2cac0db907d0bf2207420586ed0b7109ce0c681af018e3d141bd89dd08fe113c1d48d8904e50ea640c87d684e7277423f86410c960f942958647103a113c16a898b1f8a0de4075894b0192057c5468c73159e179c00f8ec108b6076c36e85f90a82151c13983a8889f2774320847f0c96191c4a5852b04c6031c0648659145604bc7758541241a014c0af437b8aa2063441482d50a56127428181af1e8a098c32c898b159e0544227837b212606dc40e8573212d165e82382a113d90f9e1f3882486f70dec28a444f835e070c0c6852b159e1f5407582d50cb2157422586950ca2113c537859716ca399c10d822706052d9618f8f43171232ba537d0e5104a062c1f388cf187e002c537444f8cb206bc0c6852b159e157422586950faa03ac1df851506fa16445b2800b0316113a0e1c1c3038e02848244b65877e0f9c449c89305460a844754acf951a06dc40e85e7082e0df45b24829831a0b5424e8503035e098c2a88829205622ac536837b86f6028411b8cae94db17e428a8aa5212634345678e6c915725f45bb83029053140c9468a8d229a2cac1bc85f90a2a16e655285b91c420624686482594da321c45547c990321d622ccc151057f0ce47a141e982be01a40138c52835f06bc89b8b7d048a07a40ba817c83d306bc5be82450c920afc1e79137248a38540f48b3703e507a63268643046215e40f48fc4835f06340d781550cb21dd454481b7178a07ac8fb897d195d0f061be851486331a9c1e041af831a06bc03e837d0632307411a85df23e638fc7b38f1b0c3d0c660a982d5029a01f47a180250cb20c3c64289dd0a060c8c0aa8a8d036e2f1465481eb23ee262c872822716d506be4668bf902a605340aa818d05aa) (ReplayFast.packedGroup 6 0x23cc06c8a28838303240c4419b8fd606b440d418d8b5623ba0c4cc851f55060e348928e8273244c56c8a3f155213745694101917e0402089cc8515bd040658e8f2315c103b65be82d5226e015c8a084f70e81015e7bb805680c717ac393405781da006c16a84fd00ae1924135813900c60b5407680570c9209ac0228691003613f41cb8f450f9a0cd40a88b890202044c7808c44822718f43238ecb0225018e16a80ed00ae1924135801b09fa018c09cc155119a0cd2031c0570d2218f4323801b1e8a4a6c7808feb0225015e076801b05aa015c89b859300c619cc1208659248a055409c90b313f2121c089838523a904e680982da80c70b5407680630606006c02b86730482164c89b865902720a4c0978183218a15743dd8ade8307015c89b801b0ce603b41208139229a0a4a09cc2d5003644dc33982410b2619644fc847b05b62f34774857502bd018e00d80570ce6090489b80ed05f2018c8fd82db248a055480940638ce609042c9913705aa19648598adf13f200741498b770aba2a3c0cd853f20c9015e07682d50cb2018c02b8a85119a0b5407680570cb2018c42581e9060604e47f5801b251a416416d86e50c9e190c326824302260bb450f8377044e3fda07ac8e11172228c46c8875078223b202bc65905aa018c42580ed003613f411a8233012a0ea42e08e9b1fd614fc23182bd01ea06345d181510a4a15348d584d71d72111c88a8b6707ce015c5b68399119e0e8c1ca880e80af060c0c48056831b118c7f58659109613f482c86e50c9e190c12187930226070436e90ed1d72111c22740f581da0d2a031c0ed05aa07a44c58caf03d203d40aa8153248a19640ee81eb178a2074076801b09fa0b5432c82f91d6e153469b80630db903d616a80ed01ea174c0f44101857e0b6a07acfd503d2011413183bb075203b400d82d51fd641240c6805301ea1e0c0808577237e4452080c4fd05b629b408080cc831b13f437286dd09ea3d6c757818d072507a607681e916f90e664ab837a872f0b547a287cd05f20b54324826b0c7a208414792850006038c0978b77216e30520cdc2410dc9022e04587d9100e066c53b40f58cb203d21c9c6ed094a14521c2c2410cb22b7c4fc859486972df40be82450af106367ea928d06ed015e0c180570696063427782ad16d90d2e44681691169060e5bc8182866b2a340db4327869a2652076c30101d90c7e16e8385036d09de252911484c3085c5f441b38a7e3a6a0c6cabd13e62b0c0b48a7681db099c07640638dda1cb41938063074e0e6c1d08cec826730cc2a38c55153103d60a8855d110503b600d865901da03d429680530bc244bc3bc8bcf0c8e18f43228fb307de0d1c06680b509b2000c866901481eb03b4157801b01ea13d47d991152016165a07ac26101da183c15a82af00363fac4fb90df0842148418f91150d2a310c19c8f5b21821bb491f40ed8036063427a82b502662a340db80ed248a0abc32c826111160bdc2a48feb0aa23d1420b882f01ea06cc3378a8f0972167a0c6c2b502662a340db80ed248a0abc00d82771f66377417b8feb1e8a06342dc84830a7613443c8418d8dba071c0e6818d13e109de13080350c1e0ad4157801b0556031c15e881105b6305c5b0853f066a102c1bb86ed20ea1b72076c0ed056a04cc54681b7166e153440e82770bce45f4417427784c20abc5858be681db0ad40998a8d055e006c076834b1fd609dc36e831f064f018c193839d072a3412193ccf3074639ea18fc54b1b9211b213bc2f7055e49342dc41338a22183c15781330aa218844af8b68826704cc1a582b5055e09dc34982dd065606dc1cd86dc84ef04cc7d982b5055e006c2078b37249a16d436e81c7165e06340e683a718fd063643b896d09d621f209dc08307a23d4a099c2af00360b5432c82ab057a0b6c6ce80ed188e212a076c01b05b60abc51980ec81eb04dc0ba813b1da612e445340ed8e56165a032c55d2541018e53a8063072e0e6468440639a060e7c74a401b9eee019413380f5031a1294031818d01ea019430782af00361b242cc830112be0e4c2cb401b8036063407a82d500ca098403186590a56183c15a82af236e457c231915b12aa128c1c989df17460c047a1861303e203b436e86751e260c7a076c955105e04dc1fe80ed074e31fc522401b80ca063416a82610192018c32c852b055e03d430782b50656006c1c989df174646340498f43061a04cc50e8db117ce1b72099c32b17460c0409984c1026e03b46aa895d0b92260a099c32b0c261d1c2d18a89098103d6032826700c6019430782b5055e063407a813309b614ac4ee82610c82191c325847f103a463419386dd04ee14e455a432789b61864309872f0b3e2a2454c4133831a0194307806301ea0ad415786590bea0984193849d02661b743498fbf0aa2116c33a912d105e0bd44858b731da5116e307830112bd0c7e82f85a284df0bdc2dc413385aa018c32c8133063e09bc1b7cb3712a90c7e19385510d220634193849d00ca0984031860f0cb2145428b831f0b220dbc7ae426f80c60194193826f0aa20c7e180845a84df0194031818d064e1ff4251826f018e196425180c9093a09843078c6b063e16442a883010c411ff61be8f670a290c9e032818d0bea098403182af0c1e03d415a832b07d64634320864b08fe)))) (q (q (ReplayFast.packedGroup 6 0x15c06380ed199a4a2407a8ab912222afc51d896717160aac3c3922d156503d609c8057199a13dc06382ab057a3fc416d80950a6240441908301027603d44c488f7130247c49218f2c81eb051c421810101ea1dfc3c481d30d121b2c0d581d9010624845cf892e8277241c4a98a530276298a09cd27314ae248c15582bd021a025458c902d16422cd2074c00b0036015c074813913ea240c4a389ff09f6020c44c809509da35b209cc057003603a409c800b0d4e063c0eb8ac9157e259c2ed909102d2071c56291a509b9075e02b801b01d204e416a838f16fa16547a7809503ad0e3e09c8fb302ea3fc455a41d78d4e3a944788b43132624cc27d84ed0a25063e4838a3b12a6299c52e80830cc6176c0b48fe1012a3512076c0c901d904e602b86590cde15746118d4d0d2a2b7a074c8b300ad024e0c781d680c7149428f402b9552020c4b6401b8056006c12281c7012a03ac031402b803600ac0498435048e03a409c8a0d1152171c1c780c18d0a1ebc3ae80c0871f0254260434b8d4e2bb442c848a82732b7458184710271030642c8ab1174222e2049c01b00ae193c1228faa8057006c3268247048a0e3c02b401b803600ac0078093016a008c0e38063926a2b2c4ca81dd2162020c689402b80c6006c0078093004a02dc05d80b500ae2df414c80c1005612e4768839684c72b8c1f38adc81830a64506800b0182401c611869f227e0e543538d388183002c14c8057141a098c2ed90030642030434287af0f6a1d74355849b00162b8c4ff8ae920863cda060c4db08d60302131c299081e098a031c0c70037018c1a584a3012a03a4066844f0bae006a251c34b00c6025407480cd0072011c02b8b7d1a9a0a6425c8397872e0d5c50688a9098212dc4fa84a3142d12de25b85c70d6a216455844b791c212dc58144c1918e24545558ad513fe2b744b7808301b2171c68f44b781b212da25cca0d11523a94353848b1672128e2e38858889f24d4565899503ba113c25c434b8696372c02b446f8d4e299a1a5c0e91e7a11bc1a584a28973020c68844a394d224d459481dd089e040c6b7434b81d23cf42378057012a002c25184b90696051c6bf8d3b0982455c481434b9eb226041a588f6898335fc69d915722a912e658c92731246040c69744a394ae228c4f48a4912a6036427381470a0235f224ac05f190511be031805710622df2227cb3b028e265209cc00b141a22a434287af0eba12545208add15d224744ff40638cea018c09c8b7d1f6603340ba80391569103e6ee8a0d00161494260846f072b3a944548b7e82731a4432c84a280c7025433a865900c604e40668ddd00720e541f6929a87cf2e2c4b7413980ae018c2808ff10272451423584d0827314ac5a081b70bce2072031c05716fa0a641f38fb31bba05d440183ed2006015c20785070a2e04e4031844e87cf2df414c80e900ae0f9c04a8fc10cfa14040e08ff11fae059c69a80570dc6141c28b844f241212e42ad858d0f1a1e548588fec8dc745d41a681d302010f9e1f38fb3038d0f9e5be829900ae04dc0d580950cea19647e0867d0a0207047a08ff1004e01740e290e307da028481b80570e1e141c28b844f241212e47f6855b0f2e1b8c812858d128a0f9c4f9470fa2ea1a9c47484e7162507b60f881ec8ddb1ffc24446dd8cb21c72332c5c31261134e3df84d28cc7176c06f413982722b9a30ccb5d196a05ec6674613956e2c5c1e88b328c1f39245d545f584860b4491741ed9dd207b22f5c5c31649174e04183fb87a20fea176c23f05d9171633281690b6227845c545c188e62dfa2ccc3d10b3116e653285c314a9168e11a85df01be015a2ccc827189a411209ccae115d617ac09c459582ea34848cd459189a236a22a3c2d904d605347a145178a2e282c3318a1a8a2f19943338b0684c70a64131451592f2020c55744d982a2151a207c31904c50aee7f88e1e820323a409b8d5480c7018c28b88f480c7018c4c3895112f225fc4b2855b081d018e7cd8063045a14540d682bb0ec22e840808a0b15ee136215dc0910d5a075c7f682ba8a93152c74b45478ffe3c2228bc91f121e24644828929120224b483083d10cc6136228aca5b13ce294451c8a6102d20f4404180951a81144e04181691a8504e609c8ae689bb06b46f544d98ab617121a5c1031ae5018e43988e51142225c46b806310f90aee0418abc84c70aec35382628577002c15d86850f5e1eb43ae87730e3e1a9c1a584d91e462b941e88aa686970d2c46188d5113e3a14438434b857613641a58f2315a10d2e23c834b0a26040c47f91c5124d136657a91c115ad10de232843689a73a7476a43959bba3ecc1ca4063847e040c03144d194fa1c3a260d15d2032215a25cca5b12522c1c58e8a1b157a1ddc4c3413995c2156c09c44a3a0e22f7c940446792da2aa4041891288b715bc5aa85571679113e5a38ac7144a2c444c88931164a1ddc532440f8bd613721fec32117650f9e4808a111436288404183d10f390f1e39581f10acd0f060148e8d016a134a1cfc1f118810e6e01f80cc87332f2c7768790872f0f1445d83c6872b159c72a427384e60b1a1a8c02100fa442c20d846706a10e4e06380c90cb200a40f88d6086ef198442c434b892a28f2176c4ed08e630a215fc3651a9d098e53c887883d3129444541dd962a) (ReplayFast.packedGroup 6 0x178c16b823108761eac1a4919706aa07ec31f81c900f621243ff44b78d26092416782e51b66112431f8bcc878712dc1e181a117123f547bb889d02f9112612482cf05ca280429c8272878704fc0d082ff05f21342178c2f121be3f846ec423385ea0bec268413f834204e432a82330bc60b5c11884b903f6427c8cb813f0c9a18fc1728183078508ce0d084b70892438c04a8233069a03a40058e8f21d512de18081a08467400c0d08301096e068418082ff1ffa03a432a85db0466060c03581731e7631145d1854d1d1e428a25bc1a10892438c0748095001619dc6e9834d055243aa224c1a1027228045b38ffd0ac2108202ec06b06920ce4338855d0caa3af49348f3b189e1a0c02e813c834306842ae84490bc60b5c0fe87ab23d5113e34981bd24c9112625b8655027206842ae82ef200e112416d80e90a0d112609c81a1089212dc32a855d05de2dd47bb844f0d321f32227c139200e157432a805d027a113a224c655027206842ae82ef096e03a480384490d2a017426f82db0a0f19dc3538dd3069a48fc5898a67047a3caa26fc1390aba04f434a9007089f219c34144498a5615741f7806b05fa071632a86a50306436c627413d8496487a02ec67112c614e40e381c500ba47b409e80a110c646a4263913485df19c412482e514023c3c6ab853917961e648d441a18272010c17780e90342002c7bb86a71d1e23c48fe8aa085df03a47478139096e068407484c10bb619542958bcf1786002c34284dd0f5e1c5422485130bb6025471a8f770caa14ac5e785510c3e017454d41a182720a6425b80e9001619542608bc303421a8434c82cf087614845ba864b0c7e47b40e685068343002c14c80e9027212dc2608bc30d0a1ebc39282ef0cee068422785070d4e37dc6e98a6719d2469a227c1a1096e03a422741a1827209240d08f77105d137694c8506897711ec8c584ba85df176c07484b70a56195426f8f77189e0bbc26e451393523f8c51a45078d0a1ebc38a89531fc624f226fc5db1c7e314226ec4b705fa13462ed89df2326436c00144c1902211ec27a84bb9dce442406540438bc60b5c02181fc8973433c21d439785ca4332021c397008618fc8cb43978bc610ec1aa8396808728040de85e310920b3c65082e5049219546e683c30dda010c21d44b781d2033a045c08b131d126e178874f051d11de43684ef09ce2422224c889216a228a1f3c86f09de29aa1cac6771ba611d4752427d856e09e212bc6a7144d04e612b813901d20f9a049c09303b1095e1518139872a095c4ff81390892255413a8235200e42440ba80e904f911261ca8139200e42440ba825708920254555891512de12e4571444981d20e5412b89b284fb19dc25b425784fa13a426d8257027209ec4f7427d84fa04e400584490642400a23acb9d1ce61a12224c4490f5e1a143148b9a88931d7424d427d84ae03a44cf425784ae09f407488fc84fb03a409c82572122401c0ba867704fa08d44aa8275096d09f633b8095135e24f44e7808302d20adc69e42578272002c12b86610d0a1ebc38a874884f7401c2ed846b1f063cdc301846b2231095e26f84e909b608ec330900700161d2438c87130d56095c54e871f09be13b4274823b0cc22a5c0b4855b204a3e2c2c7827b04fa17bc23a847706ba04948934257a00e176c23590df1e6e15542bd84730c963e0422384491e1a39f457c4139872a03a400586a70272267483f8daf0d0a1ebc38a875d04ad04e61ca846101d21a9c4eb86a7001619843a486cd0f7204e434244b982d205140418d30896f0adc3f744a3a4461c621cac395067e140439443958a560e5416b85e321a230221cac39501d2125615183e7855a0aa444043958d4e03a400586550cee02547bb84a30aba401c83f82b704f20e5436687b90d0a0f9c408866f22dd0e561ca8495028a097224ac8f91356269444380830929128e251867701d234d415b817c894703a40058677056e3ddc6ef8e3703223392227cee720e1095e3a482571cde27ea207c6a707cf429453f84e711590e5649c8e1712850a0e339865109aa0a0c00140e981d20e5402b895516ae2cda1cac0e9072a2d6c1c780e9072a2d6c8f5855d226e118416c8ff30bc61f1c14c800b0caa1a143d7875d1e46060c08843c3a35e1d2a1cac0e900ae22941c78394872f1eac86c4395864203a402b8839053244dc8cc8ff300161a143d7875d114a126c230438fa2ea13b4230426f837e076a0ebcb63097503a689b80e883432dec80f41019ede494453d40ed96ce0bd416240e98cee03a4076810100ae400c12182d11f66349c39185d71fe60f3c14c800b0d4e3a941c78a8b072904061688fb3034103b607483cf04860ea433b80c70192015c3ff833f10620fbc34f884d0cea49a413740e9875219dc00d8b5700ad006e21a801b01d2015c076800b0202075c4b38aab028e13ec45c84ed1bc5075e005810100ae075c1a5c9ff1132006600c84ed0c4a21620ebc4fb1f66198409d846b031e19bc1b69055181a40a20c7c66102ea063c729805b122a13b443a405b8aae016c43f801912dd016e0b48557028e020c2e28d2d1a620d5c02d8b750785063e42c86851d46098a09dc6a71d4a0d2c09cc4ed11e1040650b927312462b743308ed70d0a1ebc07ac6d30eba046c79180fd21da2c62076c01b01d2)) (q (ReplayFast.packedGroup 6 0x50c8a29019031e0c842b8877f0f0e1e2434586890d5e1b2c3da8685027e17d40ed808b24b209ec04184e703b223b40d688a28117015c7e982d5228a14fc13380a31d36047418182270106022a13dcb0f12f62be45cf8a4883b724bc49088f7173e241a09fc13f0a7a076a0c7c501031d04ee260827b0b4604ea13dc13b0036130494691bb04ae198402b814304f60d2c57489151756020c3c4868b0d961ed40ec8685035606b426d88a9148249342fa434b8cc22164454906f065213b400d8d211b6a09ec4738875010605a469f425784ae10d4260805700362fd426e8501069513760a18a2317561e24365880b12060b544a3808303b206ac0d689e904861bec2fa8d370696292c7868f1289a32a545d544c18dfa006a25cc6a70cee289c8d08df682c71cac0b1449f966e443224cc3290931126e273865f21cd12562f4912089270aa444d401b8036006489b8e8e86df14fc051431989ea352a00dc01906320dbc00c8299092a19dc1d483cf003512068c5916707d511de27a894888df1f6c91b444f8a4e495a207c52712990f9e14d9220878709044864377804a256a09ec56502790bc623f874485df204c79742bb8d223c0404042758d3a3052127c4832555092e01f87c281b7048c06d4129842604a20dfc25123b904e61259112822b13a423a405b856e47da00cc00b0032016c09c824f037e19dc0a4811508de08f45de8df6837f14ac32b8fbf0cee06fc6fb424f8272006412781bf1589093e0a482ef15d206fe2ac85ca8273006402d8043037e195c29586a716723efc08a40198032015c02d804302722fd47ec41398032015c02d86770b46093c0638b370272372c79e86a7091637dc4338b2719d207041e8802707da36ea127c05b0032093c2d191370275085e69b82f5042d04ee33b86a720fe04ea127c0431e3a00642d1805a825b3e5c2f49122803326bc02189c90b8e016c33b8889003226cc1278dd3022b0b5c2ef8235025a25544ef8dc304ea0454117424f9392171c4448019136614ac32b86771f7e374a10bc1f323060b2a09cc2d700ae03241e788190382009c12780f5837a217417a81f280b7016c89b80f50576085c30680bf05e2416c3d786a71f0a02fc5d585710ada0c8431282db0d0a136c4a5813919120ce658984e711e10bc630680bf1f0a2eac4c7421780b644dc07a80bf112224f404a82171a750aee15d80bf05e22aac23a84ed11710bc605f860d05e2097438c868b10862eb41948ae885e325bc177c32918b10aee05f89b3127a26bc19488430f0e1b040e38329092621620e3c4ed111106fe0608adc81eb010c02d80bf24e6261489b89c9028a025469d40c19dae11d202dc00b0cee06fc021805b0cee033c02b81c7012a03d413d8147057622e44fa8aab09da1984060906f02750aee6f08329122a020c69d427b90fe251c4b3896f09da0dda07aca1715ba248c9398ed70cc21a143d7875d01ea098e8e08b0284670db427d91c883f70ca42b8405b80864a2402d8677037f06fc0218677056e07ec4488dde842f23f404189ae83f727244c29273028a025469941bf80ae0ea428081c1003609141e78be720ea06fc5258b611e1a028a0c7c94b1911016e021928903f6033c1d480570cee006c7d983cf02ea016c22f8ff1211a20ba02dc1751ca6010c76b84db031e13b448a8aab00b627fa0c7c0431132063c45c41fb819e015c0218ff30d0a1ebc3c082630eba3ecc0ba91c103f613ec15d41fb81822c0a0e9c4e91d4907261678e9b1e260c0a0e3c0431bba40a20e2c46b0a4a27120d0c0e323a90226054808882732c3c2718a9c80bb017427384e31161017690b88d28087068426d80430272071419f8fc11e822ecc320864b0c9e47ac02e8fd51712028c10b83012339017602181c5067e2ecc3258fc123d6120432081a109b614ac59b894b2016213409c80e900ba032c20c8ff10022071c353899303a623c20e2c04303420e3c26d827a8343010c09c80e90caa068419f852b0a0221347a08bb320161904325864f090207140658011218a0bdc51541c58086068419f8bb30c9647ac7e08139038a3f545c480a3042e0c0484c41c58086068419f8bb30c960fbc8f584810c82140459b894b201604e4074800b00ba47dc14c80cb0022071c6aa84dc8343071417c81a1038a04e42ed900721be4244326863f1df60c0414741c58086198c0d0c0e90016072202ecf0f1092043a021c04300ba178c21d87ab05ae19540fd8bc50d26068209fd28112960c3c838405d83f6010c295813f09b604e4074805d17123f5444e82f906020a3484c918e80bb3ddc07481390a56025409f84db0caa176c8038233097611dc43d83e70106080c1784043827201742f18c230085017609f80e9027207ec26d82ef00ba103c09f80e9027207ec26d82ef00ba21ec23b83e7010614ac04a85db1eee071417e86811aa2320c0c88d3280bb204416d84c10196007402e42ef8a563c3c525918b1d5107ee080813e8343178c11890f8827f068409c813f0aba0bbc8f587ab00d60f0c2f182d703f601ec2ae91eb0ce219547068339089e3af486c8dc324d2436c6228b73093e126a177c3c3027204fc2ae81a10caa0bbc871813d200e03a432a855d05de2e247bb850705b613d419586828787002c074813f200e07267478394827f068409c813f0786) (q (ReplayFast.packedGroup 6 0xd2e14c834b068d0f8e24883e31765095e747825689a317e41b1442d86860ccc216880289872dec86282c48343195432586450abe068225bc2d705f23c120d0c6731d7a0684014442d81c60e1421681728923178c2b0814f07dd0f8e3258e0d19090e1633983e2868f3a3c1598256866f0cfc5d942c789ea47ba12bc49113b1054e1248bff058d04d622e905281df0cdc1a38ebc8127024c09a848510d5024e12b80ef0126090414c838505b21dac0a9814d1d1a0c6c25b44b985b21dac0a9814d1d1a090425bc9f90466015a18dc2d906350e1612b80ef012609042b48299070a0b5437243858ce209047ad847b102213d423b86991fe21dac94680691ff60a3c7a2926684af03bc0498241090a04d42b48299226e164c02b82d51fe221940b7816d054e45340c4825719aa0e1434881b722ca19942f581030b710e166ee8671248a0e148dd83c48227196412086510b26044a077c093053203bc249c673048244dc02b82d511560a4c14789f905d214ac8d980a281df024c14c834b0532024c12082d508323fc402b8485026a15a43728bf5168223cc2fc92091a1a03bc6d2434ba26e0b54455928700ae0ba466a8ff10a021642153c8cd229907563fb82a70fa506762d88b44832f3c5408e4093890a04d414c84930696024c94a85c9032e067449d89a70836274c4e889a10ab2075438387030db21a245aa85d906420f340c7877b0d65024e2498299119a033c14c84b7090a04d41a588fb0a5624ec24989d313a215645d6877f0f121a2436585d901260f3404189ad09371774632434b8926121409a829906964a5415381490b62067443e88e50ce23dcc47588a103aa1c1c38b91f88697124c14c88cd090a04d414c82a710fa106c1a588a0866b0cd467b4493890a374c09a848509230a9c479425785ae092412b8a0105ca19c45bd8272890b19b47a844499f66107620e90c524f5107620c829086970d2c475441b9ee619cc22443e3849a441a0fcc1f903fa04c41cb43bd8f0240f21c7c53309310d2e0a584d085db27542d589cc854b0df4634841c851b177422e80a31c4a106a138cbef07d5057e5b989ca826b1a0415285691d1e0b5412082990dca15a41528e8f226e164c0af8135229a0a647e98057048214041958bcd08320a3417c8270854b0a9414c88cd10cd0a9617682d905321dac05f82a50bca00d47e981b6854b0d2c17682d905321dac1208659017e15a402b8fd3036e0e3c339903920da0a921c7c2d9119a40ec3b581430cee122c7528d191bed0d2e17682d905320c6e3b5814d008a062402b42ed8532233424942ab890a00a2152c67305b20904135814d1bba27e4261897d052509ee7468c1f107646e4913425785ca35aa0edd2311e65049e1dc8e688247048c6b881271b6d048e08f81231b2d074631e8e4c838f057400c408b886a022a09dd2450dc904b61f1852923b1022e2e3808b025a196402b82d5027617940e3866112061984506873d13fe14b45e78183113227a41d584ed1e41071e045813b0bca04b402b86590a5a49140e886a7038e072619d81c8838f15642f286590a5a2f3c16a818300ae071c5fa8a6715da23c41768b2683a324bc13d8ec4827704b402b808b0276074411381db0d4e41fa113c465067636a45d9831b1e8a105a0edc6771d4a0d348ba84ed1ed9074616a80570cb21774924884b03a21f441ef83bd036d07467cf81b6838f27fc44c8a1309da170209dc12d00ae022c16a86770cb2263c511814702762ba419d818f1bed04ee476867709da1ad46fb8b0f109613ec1958fd317b104b6045813b0a5e195c0e88677038e179416b8bc50ff6060c11381db047612e43308559025a1c647e6857c83b7195c2f28bc51ebe0b5c0c1852f0ff627a448181db1425089e7af867711fa268c4e081db82060adc5da41c7838e04ec0e8808b0d4e076c6688a2720d2264a0edd1a1128e356c4f441c7811604ec0e88677127a374c2ee8cd108d2268c0d68891100a3e84307413b838e04ec0e891a113fd071e09d81d103b6095a09dc9b30116074461a86770276374c09687b5038e1a1209dc6771ba6071c23485dd0a5a089c34289c10f5e04ec2f4902683b708ec33085590e9211d438c87130d1612442bd41d1811619dc0e885e503b614bc49782a519a237da152c65714c609ee16b8ef703063fbc0818b2283b7274c574847509da23b20e8cfdd03b6022c23489d319a21f5c2ee852f04f63c5c20d844103a23a6c30f8a23131e17dc11d814b124a2cfa13dc4db09ea283434287af20b6254c4bd849b10fd076e0ed827b069a416c35387af20fe0e3c342427b83b637ba12bc9ff08ea13b444c42278b8226ca0edc08b13a6288c33087490d9a1ee434284db08de255a0e4c2d71d422eca096c2d70bca08d4234812c827f06ec051413b88d21f6c29685dd0c3e106c1f08e9a811715a42e3808b02760ab4151888c8277022c24584c100ae2fd426080570116006c0a183a913ea24443308ac511722eac3c3868b0d5e1ed434284db09da139c5558ab1228a493408b853f04ce2acc08181c91475022e2e384350982015c00d813b008a022c0a68bb70311022e09d84c100ae006c28080450d4e095c3308db5075231b4639808b12660d34041813f0bea33a479e8d2e827f0aac07582670549022e00d80570a0201146398069251a) (ReplayFast.packedGroup 6 0x6d45f28e0704ca084c1888313217e3bfa109c04705f20a520e7c3a51c0d06d670380751bf600f4847409f9eee32c203acd3d07f20c842268ff1013e01d417c81b480eb14cc65883f900ea072c3c586c70c621bfa03ac2f91bf214cc658804b07f202a403786ff0eaa1d4c25f81cf046e07fc10a821b0d9e373c6f48e09024a048470280751b0636b47228dfe839f0bfc29980a900de11345f18be51d36073c70482130d9e373c09281211c0a360c6d6853d1ce9073e76d86150a9a0bb20dacdf900f201ec03e885b1b5a37a420b82b91019027e7f88cb1165a37b2019c3f90d8a1d5c04f8033036a072c0e78dc1081a3822299c429084e382476d8e048a43099470345178b0e1e6c124878e8a2712ac89441878852061a283d1df1bfd0e9e1d38e0689c731746d644df970200cc0e581cf1b8210362f98de887ff117461b43d580ca022c4cd43a1845a051c15081691a562e2a1c5c5a10b4a111c67f43638cd219bc28442e3845e0b5c13442959d7a0a52117c645102a3d7c34886930bc630bc8cb85cd0896050c0aa8321067a0d8c7ff8c99081a00dc4a0822f05c606dc3088aa107160e8416f832b0f661bc456b8a4f173226fa1b1cec30d22191431e81b725360f3478083ff214e0f5417184430716186c2cf8aa506c513760328278894743cc3524453845a3e3c0a284a2886715bc360862a88033d845d043db85f24a1a1c0cb411cd90c7e1578b7b250d0bd673c8e8685db0bb402b823285db154c34f86230466154c3518c4317ea0c0476684471d36007485983a885bb0dfc02b42339886033a114c23311d1080e17689c683bf00443a841878c0e114a055ca2501162852010c7ff1fc900260049181029224ea004d1811305001e00980210d263b0c00380090156000c6228a1f1e361a5430e40ab8026009401383cd0155002600380131d8600940138009188a0f6c055cfa5063e0f52004c0131d8600241178211030e06da004c00700263b0c3488025004e405c2bc8a2d02e208a411780ab03be000c05082251f0e0f347808fa51e7e2e141b183d507020b740f783f100a210cc20081210012080a003c0131d86009c0038aa10c8a18f40db82f50fca0d8c2d08cfa85eb15e40b8822f044a18241b1400780263b0c31e800704f233642b9400789be004c7618693004e141c108800709c61372003c0131d86009c26f850704221a44322863d0a260bd40038c4507b6077c1148f0107aa0ae42d28589046a3fbc0d689588a27137c0098ec3030e08ba283c6950af244040b844e38c8a18f40b38187181616942ce822e89bf004c7bf44dd93b605a451744d98aba19a47e28da7014208941ba8e608973055407444b3886247ca0d1c5b7045a05a40d18f8e89271ebc0a18bb8892308b4095c145025512360068ec2891345ac7558552890b017416d81008893176c7db861b17aa110c6088beb128246442ed86550a4a1dba218c057056d0c261f991470612200220fc049067e31ca098c1310b6a40c220ec5e11c7509a632a826886f7119420f434ba08a468c3a4434786da19bc902431b8daa3d8c2598431193a30e2119c23306360d1c0bd86190962323a1a3cca50962323218dcb5d032206146034233846612c46bc8d8119210ab609b8d3503e509ee4ee82738c82384a134c5e11d3d08ce30c8dd483ef3b9c1bc41d58096014466e41c3849a3c620cdc3452311062e8b98934812737f42188e0480cb01940498265001a3b440db40f38336217a04bc00d003e1e843e7409380ca024c00e829903160acc04b824105aa03cc90190b281e70194049818b0566025c02b8241149a0b540068ed104ca026c04c8021003a0a645e8848d21662e8c28080f310ce1f4a0c5c09300ca008400e800d05320d1c02b82d51da242cc280852b067e21340fb409783aa0ab415487c48127024c03287cb05660ab4427406585320d1c32c8065012e062c34c876b008a070c0a880570d2239e41b6867b09f609ea0e1c299068e0904032818b0d32191c04b805703860c6c4fc82328387015c1b686730d321dac322804500d216920c5c09700ca0d1c14c818b0aba40bc33c418b812e01943398347226e164c02b836d03161b748a68c3a83170d1c04b806504823d6c14c84b88277164c0a881a1205d044e5a081b6812f01941a382990925019604b8299068e0904432816d226e3f4c02b82d50b2619c432c813b2332019473c8489022636d4323902b0f9a3cec040413b812604ec15688e08277024c14c80970fea2cea04bc4df068e1374134813b02b20a64120818b0bb6136445580c7250e11240e882f9012d062e0c586a7055a23c20c5c18b09be0d1c26e826902760a64455928705d2498417c894083171074242834b09be0a641a3813b092213746da826902a209040c588ab250e17e40e182e919aa27e47f883c5087e0dea0c5c41d05320d1c09d8491090a137413481510cb215dc13985f92062060c4558ff11e76062c6fb427384820b942618272883b107409d834705320904224863d00a5107609d85e1068e137413481510532107226fc057068d1076120852f03a2107226ed137068d124616c81550ed504ee1a382d500ae164c89b824101260a6483188ab250e3f4c20c82e905ca0a4c66a863d06961b947d98ddd02760d4c46683c50bf2433421f8f031e3a0a641bdc18b06f5))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c36a831b225245c470284e31bfd00ce017852b000a00b41f580bb05b6039a017cbe5006600bc69e8f4500c2360c05a806fa48a40d2030c033005a380c0028dfb07060d5c2588061150611948204061805a380c25880d7006600bc69e8f450bca0d5c0028dfb00962f8c5f284d70a760b5c5b08eb51b5a082c7004033966e34f4017c02f1c020d5c0308d830066152c0494061805e38040168e03000a37ec1c1804b18ee32c461086b71ec60c1c1ae4033805a380c0028dfb0706012c25887390e7e17c4279800b1c0d00be0168e03000a37ec1c18425040a02a4208845119621d5c3748f912256360a002c02d1c06012c023802f246a129c29685251a7a00cc6fe806f00c237fc75584031c36380470280931c1202a42568b611d9636b40918d8315e602cc00280e50ea617b422b406f806637f40168e0307120e442068e00806700bc29684a70d461a7c023830d00660d4c87a90ab1c0e0994038406182ca10ac01792351a7a00b4701804b184201d435f84ad0c62381403085431c0100be0168e03009600bc6fe806f1c0246dc69e80891bfe02bc658831100e902be03783a4811301bc8ad8e0080e33624069406f805e37f40168e0300960e2403787570d7601c46ff80891a7a30840b24089880e2cda037c02f1bfa01bc6ee802d1c060e24212844d1fe232c4056845107e20f248884061815a0184189845080e300b470183891f220c44894406f9bfa00b47018389084a01c418782f11bfe1eac69e80a907ea11443ab806f1f22144a038c07100df123c6fe802d1c060e24212804b031a2a0c27883d9067e1da47038f6300de0d82038c4a1091e37f40168e030712109402584ab09e21da43688f630eae44a46ff8d650a76110489e8bed07e234f40548450805f011c10a8033005a00bc700915f075a13f439a84a100e211a4882820080e300cc1d6873509423ab48af866f0872011c5f28f7508da2e8c2908274805f00bc69e804d07e20fd47678dfe809b012c0168e030746308435f86310d723ebc05284510852108c7048dff00fa137c2998dec805f00b4701804b236e38048e98cb1015a0e8c03087570d7600bc6e08fff195d00ce186802d1c06012c05880b5016e360c6d6811f006634f402681b501ba1b6c318806100d632c2030d1b71c022cdc0168e03015a0e8c204404d8762381c109908e806702d46c180b71b5a047c038804d003a0c340168e0300962f8c5f2803306fe0ec41d68cb11c02029461086b70daa0b048b88e05095611143be80a31c1207fc3a14033816a360c05b8dad023e02c40168e03009606d406e8eef0d7a3ddc65883a7184100b65f18be5015e06bc01680331bf6011c252830d0e6a1c1488880b90a5a1784152876d0aba30aa019c125005a02bc7f88cb10822109c2118e05097a37fa016c0891fe232c40d78d3d005a0294057804b06fe0ecc1d780611c02381c6fd86bf0d7608143188033030e11646f68e090c0a4212044c1af1a7a02bc7f88cb10096072c2a88e0101120dfc1d78b8107f237ea044c0891bfe154470080af1fe232c41be84bd05ae13d470280cf084e10446fd80470e0a05543a040898aa238040e58ff1196206bc69e802d039e02220d7c125166e14b47a280af089a06bc28084f5094a486a0d7cb370a5a3d145f28bf3019d02be7f88cb11bfa02bc2a88e01035e109405684111bf6129410d83f108a20bac3ab421b882237ec056804b0f56444469e830f184237fc35f83f523b502be6fe81250a02033c6ee837f1fe232c421280ad082237ec0238e0705d61d5c2288457015e0fc430286071bda0d4c704821b107208da208c04b040a446c83386fe881b3d1c658440987e2101c28343a59e8e38021aec54b1c090ae6658804b05710c4e1fa8d3c800b3d8c36a835d000a0372188c4ab03190bae658804b0d760ae66108d3d195e084e7ff817c84173bc47aa420587e20fe459b8d3c84032a3470341eb9d96360a0dac4ab095e0dd42228e04831b12c420c8d8282cb3fc465841298252237446f41298b5a063203ac39102ca3082037c8c911a1012e7f88cb10252161c05a804b0832018e02b8fba80973fc465881290b0e3fac05a806f1c02117c031804b00f20bac086404b836a37b47f88cb10252161c0378e0108be018c58d8de90402152c702841909563fac03a8d3d014a012c5f18be51b5a43b406d8dff17c210da031c06f1c02152c7028465036a37b47f88cb10252161c20c84ab1fd602d403a8d3d014a012c6fc8a732132426c1028062836b01bc700846508be3a9c17c806f1c02152c7028ff1196204a42c3841909563fac05a80751a7a02940258df914e6426484d820b00c7145c0318eb91b5a036c6ff412980de04962a88e00820b033c06580bb07d501d60378e011ee232c42a88587166e119401f80571dfd01be0378b371e8a179403a844d17c62f9408284091ded04167a28105166d01d60378be317ca2cdc7a28411082501be1098d83036a01d46fd8d3d03d6380c2c38cb11eee381c1bf83b100de0be46fc406f9bfa12c41328533009a02a403781250252381476d8e090b0a3e647c89238825337f4054806f025231d46ff83f51d7d04a670485850c0e04a20f5cbe300ea37ec0da84a5008e2f9417f854d0ede03343a0857703d631b2109c41904263faa10ad1d11961084e03a8dfb008e) (ReplayFast.packedGroup 6 0xc942e4814918ae0f9a0abc149077904d623e85270952101422741258a064072091c5151231048619e87d4823f09748fc806513cd04260538042820b14b43fd40e5867e14ac28080e1808a041204bcb0515e20f4455640818d460b14164825118cd01f603e85db01021544311854d0caa0be43b78449000501f603e85db0102154430d8f830c46153407086550ede3ffc072813480fb176c04085510c46153432a807c8103176c32a80970a96151474b862300fb01f4040876e812f176c084854f0caa3c5c7da811f0d320bcc04b411f8bb6195475b811f0d52020430e410985da186a04bc2fd0bb61a8c2a9846b08c6038432a801505fe015c5e7861d012e270c0518225195d025e46685db0f7a2fec380812f0c4e025c83940e585f2000c221919081c3176c070892b0aa2188c32a90df0c8a3c2a070c0e5060203942ed82f905fe047c85580e121a5039680385db0caa198c0908f7701ca010c02787db08d22f3c30f81092186287c26e82f2821347cc084828c8243198c02b85db0caa0bdc17e8183023e03845d1864500060fbc79d84071c7e1ea208fc6550bb6060c23484630a9e128a072c66300ae095c7bb90070bb61954072861f08d2118c2a5854f179e09e401682f318a21e147408b7b14d22a8c6388c9a81cb198c7bb80e50213089474040e5a00e198c02b8f7701c9039e423806281cb3a040ef817281c315342a2823281b71954903400d81b600342ee86910a5203847be815c805f00bc002400d8a52036c2348ee5001a11a42ee900707c23e0206ec891130a05144e4400d8a52177406e869101c23bd406d85490bba14a400640098012377a006c00d172a0d42070c65917ed0376294849b01b71774294869105a6036c5d18d070fd208d406e81f5037636ac22e861e81bb03742ee852905a61a443528ba31a0e1fa406d80e10376078c1ff40e1846a18ec16987e90bba40143998fde81bb036c16985dd0a521a4428c83e10d4a0b4c31d874b16363be206dc0db0a521a4416985dd0c72115206dcd071de9035e041870b00b102be03280a5015e2262069c3d900ad02ee1e782d10df602dc01940af815e029414d88f3014a0a641ec8057111102ce06481c1004e053490740b180ca28a4057c065086902960328435014a0a840328a28814b0a643ba83d9013f015c06740938a360f72044c169000901d62d9820280db2154611922500921cb2027c52d0035005e00b80751fe232bc027838500da40fc17c8a7280db005c03a8ff1195e013c0368011004e0d5414a8fd5043242e2036c04f00ea0e1433d804d00da055c0d0850c80db019403a867b009e3fc413c804d027643a200bc0751fe2005c657404f80ea0194002826d1fe212ac03c807b00da01dc03e82651ac633947168e5f1b720294104804f01263664736811f016610ba027c37f1fe201d433d80650112001403d82651c5a082467280771ac6029403c8db900fa397c02784ab012600bc26580db1cd5024e04d809900ea19ec301408980fa099472f80771ac6026c03d8853195e347475d861710460fd47314075809a3fc4255837f025e01d42c1836d112a09b403281d5011201e403d807700fa09946b18ce51c5a397c72b8db9014a0d7c215873f1f223bbc0708d990512391c039c12100e5022632a80750aba013409788951fe2019413c909d100641b203ac04d1a422dc404c812f085a25f45bb807523ee112a03ac04d1a422dc404c812f008a0682026cb57009a400c1a190070666176c7f8846b141e3cdc8d88f80809b01347f881d680df20bc83c8070809b2d5c021810924123fc402685f900e101365ab8043021201bc0268ff11faa3aec44e884080e301c403a8d0d0322379203ac19f032632aa038ce4319ae06646ed406f82122d5c7f885e306aa0b5c8cb855d1b9a010c030d2090bf22102026c07b00ee012c2f1925a8097099403b807b171207343f5402fa2622302016c2d7181100160028dfb0096360c05a802d1c0208140178c77196201341cd8d3c805f0b6c20c402d805e37f4002802d17c62f9421c806100de14ac16d83eb0c82193c291901b06fe0ae2037c04b1b0602d40028dfb005a380c63b8cb1073a01ba030c02f1bfa10e40258d83016a00145f18be500c201d41ba8ef305b6131c63b8e0704ca01c203ac02d000a00bc6fe831713ba004c02581ea80c31ae42c0802f1bfa00146fd802d06fe0ed4232846b19622cdc7038ec7006234f40308305062a0d9c6ff83f715760cb2030c02f1bfa381c13283b50096360c05a8be317ca0184327864300e33c9c0be4061805e37f470382650096360c21c841921723fac26682e9051d012e0168e030096018405b8dad00e23fc403a8e0105721adc36a82c106b901d67f88cb100c202dc6d6802f1bfa00146fd804b17c62f94208911b08521adc70486d50efa12ac8b84071800a37ec01680711c0501860028dfb005a380c030807186fe0e7404f4061800a37ec0168be317ca0184702854b0a8a38041028ff1196201342088d3d08523d1459b8e09248a06c46d5903504e2092a030c0611b5a00b4701804b095e0b0436d8eef0c6a1af4278848f02ca01be0258be5184234f47a2806f166d0186002802d16c21e3c4a58033819e033402283ce805f00146fd802d1c06012c1c1802f091e14ac1f580bb0066360c25891610ed2)) (q (ReplayFast.packedGroup 6 0x159c0ba91e1072e0a5a0bac09d00220b5c01f90d5011e19cc23d865717fa135204ec08f1d860b6c16b9253026a0104339847b094a13548de830d0a621114860834f02ea0aec864809d03ea087c269417588f6195c01190a0811f0b5c92980410ce6019423d865701c60b6c25280471d8605940f8802916e6023c92d41658d22057c1878ffa81df03bc24f415f84f23d3400141358a5600b427a8697109a1914706822f0d220104032847b0cae0fac79d8003026a0a0c15d8b371ed104d676182788267008c06540ef8022057a053c4f90ce61d9a020c811049a17ea011c48701c60934007801d004619cc02080ef2272019c05383b10266033c32b88b301460ba410a81c2826744dc032865904ce09e48ea40ef89f60106007801d00460194020813303d2129413b80ef019e099c3f3413380820ddc3398025003a003c01183c101c644e422291b5026a04cc06783971a521ef42bb8345096d04d624380e3049a009433990c91042036c8b6413384ce005409a404181c60094007801d004619cc76181330baa454c5a880c722720f0422281650d261a5434c82bb219242ec8668041189d05960078ec30cae038c3399139018e14bc25d8135090e09348f082f7052d04d6243824d00ca0e1413c91e0826719540078ec301c609343398057019e41341a2913913ee3b3c7e391970576313a092cfd304f103be32a80ef0aea37d2070c34306663af432a836d0aba06bc44140a786d244e415584d4810b02140ba406ba2062c52003cec7026a0ad4003812516c1001e76381350a56029c7bb806b09563ca40758133056a001c2a980e106020bf40eb8f77095603ac1e9807d20ee3a0c23680a10349001e76381350a56029c7bb806b09563ca40758133056a0bdc18082fd000e05941e98c09148648cc0bc81770de60b3405092810a8106960bb8179845205c63de8ee082cb04d429580a702663b1c15a81d6826b05947634071908234d403840a79d8e029c09a4165856a033a09acec706023ca45dd82b51fe2077c37e8596826704cc3198766826701ac2558133177630942328ecd087e1d8c009832f222d04ce0998f291d8e01ac25580eb056a05e409a80a11eee0c0411481df02e104d60bc8f291d8e01ac255852d01d60ad432981351eee059460c840b04f6033a09ac1791e523b1c03584ab0a5a03ac15a86530aa60bf47bb81651d621504067894b024a04d20bcc52d00d612ac1be81790aa6111439891e71f1905e603584ab07a63a0a099cec7056a04cc0ae41658656081c25882de82673b1c15a8961019d03861ad832b095e081a035c3d31d8e0ad403586fd1fe23b1c79482b503be0f92053c2b5014d01ae76382b500d6029e17780ce812f05e437982231da501ae5d388d31eee01ac7638a8300be3ca404b82b5133205a417b85bd05323b9c1bc80a7126e34b44da807d137208b40d386f50d0e41144e940a79d8e0ad4067852b1dce3ca416b80a701c221a47d8813281c3191c001821107d648a41808d76814f3024070800680d73b1c15a80cf1506017c04b85bd1d8e0a6479480a700d624fc0a281a504ba01f438c8f9d140501ae2958ec7056a0a647948a0702ca097438c868b1756280c070806a82cb14ac79481430292280c8e3806b80d600b2053cf291d8e14ac541805f012e16f414c81690476413c17b8c270e32050c0a486f90d56069c11582fd02ca07dc32386950c8a001c00183eb03fa029c91441f79812086c57e904515fd059611d8a830b7a017c0b48c27028a084c03e8977069625d204bca831d8e0ad414c8f291196281402f82370a563ddc5418ec7056a3ca4502824b0532232c02f823703ee3b1c15a89b71e522814556816515f6232c02f8ee70266011c065825105ae178c6049193012e0fb41704251955a26dc48b809512e61ef40a2808318f9092e7638299056a3ca45028a831196017c11b81f71eee04cc29782b5136e0a64190834515f645e42e4814918b608344348972846f26dc465904f0e361b845418acd09d603ea119c1490652096438c871b0d1610ca109c149042506960a2825d0e321be40d281a902d208b450442259a522d3a044ca170112238210dc2d70e2108661168058842b191c8c889dc842705144b8405d8d4e0172105d1371379017619c805d1152082c8a28541088a017423584db1d99082e454805d09b6252c19f907b09b6252c105844f01fa0c84109800b17821e1c357821509ce045c48d4215822e21d2109c8ed09ce2c3a105c4db1152253c02e4209804602e42d741298252238c46d85bf168908167b8803d1d9100ce05b80330f1d022615080888407274c0058baa81c30d1407091c6840314ac6d08d6083ff165400241eb84a6033a0f1d1c7008501ae281852b0c8e1a444ee848900d62cdc94d41d784e612020eacf5f02063ddc0f7413b8276157481741a38cb211ec7748392833f39e40cf40a98536068a043c0a9010d073e69082ac839b0cfc1f141b58cae2f120d8c2ed136106be2b28c5e8133026413740ed85f603b20d0c2412281067e7808c80832717741ef40d3856a034a0a9c241051e0a4409781531f59001e348800721ed01b626c8c2f1e92178c87f806c831b0adc466418786fe16f402f929d197d05f617291f30835054e12182d10d2619642618289051641440a94173845a05147fa8fc882cb) (q (ReplayFast.packedGroup 6 0xecc1da83ad0a6e402c8a88e4f1b6a358c1fb8caf106642a2039c03100ca39e42ae86710b4233e40688ecf00e60ecc1d685372016454460892911b6a14e43f98d1d131901ce731855d0b4239e47678087075e0ec403940879cbe39e42ae91511c9e14e41f98d1d0fea2b0a039c55d1862195429b83cb00e601ee84a880280e701ec68e885e806300c48048174806300c42ae802f00ca06bc87d8e5702de05cc734805118223c7a028c0651fa633941dc85771cc6014472f844305e901460568425002e01441bf858300ca0d7c185873b1f2212fc7d78087049204e470a828700f238b472380731b71021e19f80651862157432a867102ee200c1cf80770a16358c1eb923b0106021a0bbc065186242520b9c01700b900c600b80651cf20dac1b381731cc601741bf856900ca39a41d783b71c9e33941f48031015a397c353830882eb15740178e7906fe15a433880651cda168467c8fd306d60d9c0b98ce51cc610a402e8e69075e4544727853907d200c468e87371cbd05ce1d9805d1cd105ae02b816b029226a20b5c05700ca057c3d789a900820174080848502cb2044099415f8f02169c10141578ce243ec8e1859e8253393c1c38e5682270ca40a480af046618b4317856f1d161262088c145161903d6853924907d103ce16a8303079e231469b40a9828a0862036c503000d019e0338b29000e02a44e080ef1426019c594806d150e13fc282829d15f103be0338b290cda01b47ab8a868153019c59482b1142603bc15088d880cf02a44e086a701e62c9c58c85c70116019415791370b26050c0338a5302ae1a2c3da8a5f09b603d4466898081eb24840e58c731e8a2c8c0c981ad1a922aca054c2a9015226040798b190116052c05f825d0e321a2c0ab40a9815202fc08840a981ea0524154808b01521ebc46c8a5f09da139c56d801115f102a63c0815680db04a40368b290ba202a452f87af0f02044c58c82dd138205240abcbab1645044e03680f3165102a60368b2900ca0a8c509406d815e055c46c805f06fe015c15989c1142608ec03685db0bc62c9c4c085cf02e501b61bf80571382055c05482b3142608ec003885518460c8403684f902262b6a0abcb1902520dfc02b8007138202bc0a48bc90a062b6a054cc4b01522c6458f82b314260b744e0829b02d216f40ab81490ded04d605781a8815301f459380a90566284a054c8d9163e0dfc09a85e3130202a402b89c0826b05a41369241030d04a646c84ef09ca2ca45a98af88227422c5cd40ef84da044c594926301de05a458f411384da044604580f5963203ce03e811081df0b5415a926303fd02ae18a831d0b5100be20e8042803b0b64435801d0a6202cc29585010402031c77083010392154c59b81f308be06e4051401d820600740178b14813b229404e8b9510322e0c3f587dd108a20cc0798816813b0cfc063833708fe12746c48728811f0b5412082af0ce60a9c5d74085935a23ec041893a80eb09fc810406796c23c3a030c14502d5012616891370b260abc50082e5063e19cc0a94041817e019434282550c4a2e5a017c1170ee2143a00fc011199a14ac00e82db0682032c05b80b90022007c017808b067e0c84020873d05ae195c788844f212a01249178fbf035648240308689209637da030c08b168a1dfc3898c0f0ad604a403a904f015501260ef80610286127c2ef804880c3116c3c486cd03a2177c53491f91ba5012690485f9056e095c1c0402f803e0074008818d0e7a0b6c19f801f003a0d04198804109ee004423d86570a56093c7fc80cb1e224254264802f1e3a2d12017c1df1e7617e42a580af07920214017858b0f4e006c309401f89ee001a00ec011003e007440c8fe70eb1007e00f814d08f63eaa00fc011199a1f2416d83311e861cf459b82d7003e01240088ccd018e0b6c1a08331067e13dc39e847b00c203d46df406197ba006c1908f3b00ce0ec45d381cf12aa0182033c1cf0036420c31f866b02822d140d58955168217e49048df70b163acc309404989ee03240d0826a808313dc00886930e7a1a4434b8d531e76000c5d38a1f0c7a11ec7a083471892430c1d891210225004623d8041026a0044047873d09ee0b6c198809d0d220fb400180670ce625f4024917905250126024867300ca03ba033c0490ce6019403380ef81c63b440b2409d8022195c0208135011e0b6c339847b09ee07b42678fd30a96403a047c65708f619cc02081350022023c053809d03da0b6a04eca89002a06da047c08f0cae19cc008847b1dd204d4022805702c1023e008808f08f60b6c34886450ce6019400a82790b4a0a041428e30811f0dc416d808f04ca12340db408f8022010404782670a8d023e008804502650046008808f026a01045e691371e21004689b801109ee11ec34b83eb231604ca047c01109ee1cf4032847b00ce133c071808f0d2240b4374815e811f004427b847b00ce038c89b873d008219cc16b8657011e42849158e7523163c3c34f80ee811f004427b847b00ce038c89b8ba4802719cc32b83c71799004609a80410ce611ec32b80110d2a2f340098f31011e159c0f882da8027004c047c0110bca04d423d80410d2a195c52c924a8027004405385e50bbe01947bb801900c1004609a80410ce60b5c23d8657011e02740088013007e496c88690d51826) (ReplayFast.packedGroup 6 0x1de0a5825c806301dc018406f80ee01ba09fc07723c904f603b8398827701dc130413980ee47b209bc0770e3904a603b884a824f01dc6de410980ee3bda080c077179d03ce03b8be881df01dc328403f8cce47fa01ac0350bca089a01ac52f06f600fc19d8bb30c8e140401a81da81cf09042c99137055e01a47bd40d184820abc43240c581ce00560688015001603cc06880c500ae018c33b82b702023d240828577069203bc03b852b04f21dbc6574105800e0efc16d872f0251040633b805701a2027c03140f381a2015c03181df05c643a2077c3bb247a04dc0ad82d71e09034603180430016034406280570cee039c0f1921909b63fcc34287af0e2a1a9c6e98749144d039e00580d1018a015c00380e18cee074c1ca40d180fa018a062c0571d1d018e0038057011603144428063117a285c56e86611ce21ebc005868480c7022c003806309de2382031c08b00ae03440708f1d0bba018a070c0770116285c330852b00ae22140628bcf14ae002c87340d180ee0b5c062808b000e2cd478e82350bbe060c03380e100362ae485e814307a203440da801505c1038603b85df05ae060c0338923015a212c0ea8a5681a3285c56e8ab9053e13a41b940c580ae022c4e440bd86420c940c78006816b0abc02482e50ce2054a056c0770209027e2f181b5170e073400a8e8f04f9023e2e48006810f0ca4373849880f7027402b40778cae1964067400780ee001c02b921300ef01dc5488aa3011601dc551816b152101de03e923e80e70b4c09f82c480130574004406387aa071a025c147167501062b090e880633c3c5e780c518cd00be018800d0f5e1c54032802f0082010a017c04b005e00c40318073028a0b8c4b440738062012c0318143200e01cc353814505c625aa039c031017e019423a4063806201947de800c809700c42ae804b021100be2ae802f0062012e032800d0f5e1c54020c14304b900c6009802980ae0abc00b401380fa37ba006c0130d4e02fc0328031001a004c35380650ce6219c478804b00520b5489b859304823f4c13c813b0dba11ec37240298d4e004c478802909da0102014c0130d4e37bc05f8065001a0d343428029173a3c7457682c71166010c3de80628097004c006834d0d4e02fc03282af1bde012c3428029173a3c7457682c702e2010a025c6a70cee13b42778aed247e22cc39e81c680832bb401dc81102660b6a018d08106721a12006c013001a012c35380bf00ca19dc49988f100622c4c0088ea509da3c8434291950755004e009803b0f4201048f982e90146118c29f8f9705da111c27d80e68083004403e8065055e20ac11280188077004c01d84f509f6027a01dc065001a012c009807300fa19cc03b8c2d0082006c01d8593011e11ec36e407780fa019415781c701ba05745ec8bd705fa212a039c07d00ca01cc15781c701ba057423485dd040a0bf4106870d019d01ce26d8041032a03bc03987df10c21fb4692883480e7136c020807d003601cc23580770c461a7c8fb855305d20dba03bc46b003601f403281b31b52023c0e3407380ae058c2424041841e202201dc065038d004e02e804100ca02fc00986850cbe014401d89bc80a30abc466404180ca02fc009807d00ba1a1432d865f12f600a410589bd04820abc93e402982960102009c07d160600c4470400d84921a9c05f80650cee0b9416790dd001a004c342865d21022d0c0148ea5173a37bc15780f280530924349865708f62044008847704124172009c24921ba2804167869300ba19cc47884ed15da195c23d881105b6004423b81f116e60824014400d849243747878a0105ca1a4c006805d0ce601f40398051052e121408080bd0cae11ec4088cd120ba004a006c0bf00ca1a1432d824921ba3c3c50082e500e60a5c006914e80e7087429c86c91fa24482006c17d055e01f412490dd1e1e28040328073038e003473a40738bbe08d40dd8e75014638fc3c84051838a39d414b8bf50a71012e35380bf00ca207c533807d0096268c15791370b26015c12082a700a21a1432d865f0cba0a4c5248a5d016a31ac8004051848244dc157807d103e019426d805d0ce63f4c04782790a56068a025c6a714ce01f452b803b0096292427388a28097094c3538a6700a201f4032804b038d01460088a4109da228a025c4db08de43ba01dc149008100c632f84e70d09005e018801704ca00ec0b7804b06d6028a025c16f0aba30448eb403b8aba00c4608844b0ce22fc42d0836b22f617fc0c091f68063019433880311fa609e4199801704ca0d0c75e80e10aba195484a91e9145500c600b82650aba195433890df2016308c34a9095100605b41c5813c802f157432a867100ca30c4018803b035e005c86f87f52016465c025807a802f00ec00b80651cae01cc0188e7906fe160c7e98ce500a210f4043833f0772049c7e785371cbe0d7c81186bf015a01dc41e88371ac6138461040ad807601cc028843d010e15740d786550ce205dc40140878aba30440ab40518aba00ec87d8fd300ca395c0d78073079201441e2403b80e6166c1b5855d00760ebc1db8c11010d00ee01d83b100e6166c1b5807d010f32bc0c085fe807714dc032803100e639e47678e5f010e398c2cd836d06ce30c42ae86550ce2402c72783cb07e600ec4198ebd1455021e2cd8e790aba)))) (q (q (ReplayFast.packedGroup 6 0x279a04cc0051035022e0028944811300145124079800a2412034c0051269018e002897880bb001449d4051800a2462027c00512010116002891280873d2c827402f800a2d2a013c0570132063c2fa8b61083e41d41e74025800a2652011c0051629008600289d8803711f403340198d2609240774013a26e4534943400d8a5a0402005c895025e19ea002c00d000a00640058051006a0d145c18057008a1ef4010400b801a001429680190bc201f400580af0cee1a9c1a68df70202299c0098dd3072a044426d805d025a482a009c0570046006a006c00505c60062002c013000a0064021800d00ae497401782d5055e3f4c45583db195d003600c807d0cee374c009800d0f5e1c5400c804302860056057825c8027006403e80150026122a00ac0050a4a015c00a853b02b6035200ac01900fa00142928691005a013c50680af0016017434287af0eba1a9c5898aed174223c2009c0050a4a0064348802d0086050c03e800b015e3d24009801500ba283434287af0dae1c547c48903128e02a45134015849e0312009c0130031001600c8043028601f433b8067000a12e40a78015013e00946f780190972006403e800b015e19dc3538df71d4a03845138473000e300c44a855b16bd009602186770972027c057800b00ba12e403e8394802b006402180050286006400687af0e2a12e403e80af0cee09746e940058032010c0a1807d0cee001400687af0d4e122c1a68df70dae24cc04181d9035606b45008a66800b019c00c80431b6a01f40578677069a1a9c2458df71266289c1e88083002a2d7c6908169000a35045c283ed014200947a487e3021e0b5412f8d231df233a200ac01900fa002c021834d00ce1a9c499848b010619dc6fb83d11b6a005401383ed1ad10056033801900fa002c05786770d4e122c6fb8933144e0f4404180630e9a3ce41908069000e015c00a80e080d3067c6b44063a0fe006400580af0e2e1ec47c7868513ae017444a8056809f0064074815100ae002c057852b109a140402e86ef1cd1006e2f0833d01fe47d200cc0191246013c05a801900f2018c00d83f10115006e348801910a2006c0ae8c6d215e011477085351eb619cc03480891661018e05a8019130a2cd4057806700c6006c6da8ab902ba4a3404183d107da099c6ae4063809e02d401a80628117493c55c4079816a01e4031c063001a1ebc38a8057015e006406e825d139101e602e804f016a00d400d928d011601e4207408b803200d400d8db500ce0fb459a8985157214046b34079816a013c01a801b18da057403c810d01322d82027c6a70182002c00c80b5017e0344491808b130a2cd459c81c500ce03ec296804f157236d4946813107a20fb42fa8c0514ad03ee00c8b3908d6071427d88511dae154c5b0853f23963c4c3ad40c18016006405780d101822722068c01915b902fe05f800d0f5e1d7400c826315b902fe057800b00ba006450c86850f5e1d7456e80d1160502d600580af003202d456e80bf00ba2c0c32f86850f5e1d74068cba111c102fe0058019016a2b7404580d1017d022e00c800700ae022c4e440d1801a1ebc3ae801915ba002c0578ed71e4611d403389c915263ecc120813c817f006405a8add001602bc0318a170cc23b5c23a868513921ebc3ae8f2300ce341c0b140b58032238405a80af000e018c02f84ef001a1edc37080fa816b006442880b5006a130205ac05705b202cc01a91790035022e057811480a3066c00d402382b203a200cc01900ca022a00cc08b017e00343d787810046006c0a18bab0032014423f864f01a202d4430816b855e151a05ac08b017e00343d787810046006c0a180b480a3022c011801b001a1ebc3c080bf00a2050c2b8832100320c945d9800682bf09041578671024a03ba05ac71502d50146353801901a2014416986930046022c05f801b028600343d787811756452456040518046022c00d80bf001a050c3d7878117562b04045802301a2014451d8023135e008c045801b0926003200cc08b016a00343d78781017e008c00c81fb0286006a00cc0190046122a05ac4610033008c00c814301a20144006815f0f5d008e05a8023011600343d7871502e205247ed41718046052404580bf001a1ebc3c08bab14c503365498066804705c402b80351bba05c404580bf001a1ebc3c080231756050c89b40b5815a0342011c02302e2022c06882d9011b44dc2c980b4804719dc0688171004646b46fb402382e2015c232852d01a200d433b808b019a02342f28023082a429c22191371ffe3a246fb402380ce00343d7875d0642008c02e8c6115d103360b880d100ae00d40458fb305b2179488691f5028600343d78781017e38f2011c023019905c6045800d0f6a02fc06885e513a605c46f78235092a448a0b8c2d701a305e44c7817902e2022c00687af0f0202fc2b4817d00ae44dc0a1914d13c615c41908b3f20de03420bec08b02f202fc032800d0f5e416c4e94179811600343d78781017e15a45d58177828644dc06e417182e20d320bac45500cd05ce15782d51b5242ca0b8c08b017e00343d787810d4e2eb45a4416fa26e0abc120914d18da1c020b6cc6f00cd05ae5e38202813311f402b8fab019214040138f0d0132028a0b1d0ed0a76056e127879b057d055e5d084e11ec9054e2f2852d0211) (q (ReplayFast.packedGroup 6 0x3740108ba905b60c847d4802e80f72ea4459804f007713dc008847b068d0046053801105b601ec0b240118ce6004423d803b0192031c04b91368097012c012409780ca04dc7708124811302940c64081803605b40e489dd038e3f3a03ac2cb00ab02dc8b4403d809e178c02a82d700ea494c0e6803d009e0b8c2f182d71f66127a038c1af00e100f601e804f0bc60b5c03a925302023c4c05181bb010101d602a804f02aa039406740718372042201ec04f007a015404d81cd02aa033a01ec0a1009e178c0b885f9232e192c322863f027e10ec01e884080ab061c0eb804f05c6178c0b885f918f204240da81b900ea067402a8155055e01c203ac02f04a63a640e78e9307a20352027c0051682013c0578187011205c42fc80751cd902260578b8f033901d6157826700e33fc4038406f82263a92027c171015e013c5a08005030e01bc03a80c5030e06340cf832680eb155c0748089107e2e2a037d13702de0abc63682e91cda17f4300817280b30164034404f800a061c2ab8b4101ba02bc0278dd10aae1a3c0274051815e0adc004404f81d201dc4eb40439fe20ea40d9805706ca0db426284c9088a03d406f862124220f2c34a85e9237601ba01cc04f00720b3c0c680a5011a106c5008075005e06ac07f88fd028a097402187190316043404886ad00fa076400291591f51013e01c818d014a025c15b80d702ba03747f58d7b031a013c06780d900a2071415e40d7807203b204bc03900ae025c235818a812f035c04b40ed80fa062a06bc057006a03b204bc05701ae06e404b40ed875206e40be810081af00e40c6804f00a2011406c80a5174213847b04039807200ba05dc1b9038a2f6a01cc2cf031a029401c808d08363c3c03a80fd0086035c076807d017503b6002817701da023c5d540d79e1e03f4046818d014a035c03e800502ee03b45aa8321031e033a076c7870f121abc366811b04ba021206bc18d014a02ee05d8dd3028a0c9a05dc0bb135e01744eb822d01ad02ee12e871b017e1fe2021cf0f02160b3c0d7812904d200140bb8043151a2d044f284650ce23ea42dd8bd2808715640128077004100e616781af031a029401c812904d2010c15b80cf006a076a021c0390372015c2328043012f071483540438072015c01a82cf035e04a40c680430a623a9401184b50189010e01c8057006a090c05d84650372154c83a84db01fa063405281170dd61b7c0bc80f6807306e4080818d014a010c01c808503ba015c1d4817d0326011c0ab8122808f06e40e281b709f605d433f806680730314021818d014a047401c82b703be1e6c06782bd023100e60dc80571fd600e40db84fb1abe05d201cc095037204041d4817d04860b3c7d98d270e4600e402380bb01da1bbc7f5818d012e00140a780d91a2a34440c88c7a812f00e402b807d012d04760dc8101059e063429881c501d6047402b83a9048602540be8ddd01763ecc80c86ef01da349c3918047007204b42f380979a9a05c42fc80971ab2322c0c28d46825b01f42358005029e12d406c8d1b0259053e08880630fe2053a0bec057013a009c2f3411d831a029415b8119825e036404a8d16808706340528253056e03143a4871b0d5e010c0e280eb023a094c05280bf024601f406c815d02fa35ea021c18d018a094c0dc804304a6063408c81de8087077405f80430f3e03f40e540b59e5a02d408e41df82da033a0eec08b0106045203bc14b172e01da05fc3270106035205ac0b5010602fa0edc0dd02ba2a346ef41d5838605d20bec0050292067406e4133806e2d02003c0af000e3d1c67285511cd2076c72b854b22be0af402b8132800f02bc7318f7719ca07540038e691cae13d483e84a50a120d8c66c40f19cba337c07884191b2102f64d7807d000a02f40be4007871a001a0edc391000d017e02f800683af16f400341d58746001a0e9c359000d07462e78006839f142c1f640678a3e019a0e5c51d00cd07262548066838f14f403341c58a76019a085c10b00cd070e29380668373149403341b78906019a0d7c69100cd05ce0b9805682d709040b54133808e04ca072c09d01c906a60578b90834f02bc900412b815e04aa0d2c0af0921068e0578d2c811b0b3c04641a1815e42d204ec2ef013902ce16c80b2833f16dc1d0419d806e374a00cc55d0ce2006204fc23d0476027a0cdcefd21fa15bc3b2862d1e4906561e683d12502019a01bc5df05ae1e8411a86c92242144478284630442028a001cbf5032a019402b82d7046a177c8a48003006e07e20cac2d7032a4522001c0031c7e3b9c864419597ea015c12b84b3046a3da401bc03705ee09e2002c005167501ee002807a809700140254009800a0022042c00501090076002801c813b001404e4193800a119a0c6c00511e501ae002806a823f001408f4123800a048a0c3c005168900ae002802a830700148654181800a06720bec0050d6505e600281dc82e300149044163800a42c20adc0050fb90566002886a829f0014569413d800a2c42098c005148d04be00289ba825b00145544115800a27ca088c005155d043e0028ac6821b001448740ff800a23d207dc00513f903be002896c81d300144c840e1800a2d3206ac005159503460028a68818b001451440c1800a2bba05fc005147102d6002895081530014532409f800a) (ReplayFast.packedGroup 6 0x1c004800b0066013a005c03700120abc000818d014a015c04e800b08fe005c09985f902e239b200bd1370ac6057a005c0090002023402b803502d6004404c801d02b5002600480190016015c0008009006a027400281870aae005c1908331005e004401280d500d2012c2e940178012000402b809d031e013a008c1c300360042005c0010a56015c01a8819020205f400088190382090c0a680288013000400380570a5603ac035809d000a00d40c6815902f203140e08323048a002401b80b3029a03847f88b370b86081c40e800b002e00a60de80750019005e0178001000e008c05280d1047e005c0148721007e059c0bf814103c23242014c5590f021e8c8e78bc0802f08ac0bd819103e6370c647400b991a0c046bc81f3030a06f46e18d74801300040348057006a03540c680a5013a0254012804b010634441338d168003000401d803d00ae0094060822d015e00242db85c3030e001473c80d5031a00a4005802302f22e8427087610eca024436180f903320162004c0c1031a002401184e1002e05e40578400801300f400b80c500ae00043028009030e013c01580d5005e16640234009800200f401d80250012034400b822d00ae002c0218004802f00f4000803b004a08b489b85930082011401e82af00ae0004302801702e1010601e82af226e02bc02b803b000218140208fd5009a005c0a880491d7643840b18e2e809b00ec000803d226e164c012822d008b00146398a0101a2010e4f5802e808300f415780af000200ec012822d1c6d002e005804c807b07ac6e88000807700f401d80c101aa07ac0ce9199000a00042e1805700823e9c017404188e611c40668022807b0004302803c807700ec0f5819d015a03440348057079a17940a9807108ca3d7c0818ed51ee207ba01dc02f018201a40f5819d015a03442f2805700021814015815300e211940028f5f020615645df860b0f810006067800101c200dc01d805709f611ac03e82d50dca091c12083c30086404489d403b81c2000401d807d000a0b5401b80c1008206343728649047204a406a8329005e09b40358559004613842bf40418162031400082d501c244dc020812502510106070803700fa44dc946859318e600bc0008177018200141a9804100c604c408881ad065238a2020c02f01c201f40028471071e035201dc07d05aa00dc12186e4800303040708041031a0a64000815700450006000802f00fa0014157829905aa00dc0458147111e346408a81291fe200ea000c03705aa0abc0c6807d000a061c2ab8025018a008c0c0816909c22e340d180d5000204a2020c03700ae0abc27d846b00fa06c40218ecc8077191c322820d04f2057c5c9402b80ae014c0158e791ee205c426840338832039a018c02f034a374a015c4650241009e03081a080231e3c008401f80be0632007c01f001e0acc1698ca1001a007c33882e51e1e06fc8b4401f8566006601b803c801f28040f281bd011a003c0b080310031003e50081e51e1e003c8b48070801b0b4c006823105ce06ec5008d3700b607d2006c693037200b4006801f005e00142ac803702a606740138f0f14020b9408581ab00e6071c015801b03aa032c8c58501079a2a343f087970db205242b6402b800a01bc06a4027801a007c01381b900e2016c0158033039205d416181c70f7e07ca019c071079a00cc34d81f280671a4c0dc802d04ae00bc002819d03561f843cb80c50e2e1d22015c00d003e00dc34981b9005a013c16981530c82192c0158e6701263b3c8cf8ef88057006c0068071003e009c02d81b900561ccc0e582f7006500ae038805b006e1a4c0dc802d009e054c051864b0c8206e40e381cb058607cc6e38106804f01c40f082f91da5007e01b8693037200b402781530c9e190c3268249003e419409d81c702ea399c76785a8803f0924321864f006e1a4c0dc802d009e01c40a980f300b6030c00881c91cce02aa008c1c92032019a006c00d0bc601c2006c2d3048609ac00682430192015c0c481bd17cd003689b8feb1bba00341698243042e09aa006c02f000a15640c68057006e06ac75280ad01763354038800d2052079c3cb87e101aa05e4416400d8db21d7c5d0813d0222170c3584009802200242ee800c8013004400f80090072035403e8005000e009c08980ee804f0014003814b004e08ec07d83290335009e002814b000e009c12d80450056065a013c32904b63bf438d86c1010d00460708011003f09243398f0f14020b9429c82970072038c8b4401180121a4c1678025015e1814062818b005e1d2438c868b0c0a114c6cf80bf04d20012004c009000e00e416882431f66015469340098d26001c02e88fd13660b3c6e98129007226bc05e90fd0ec21a3479c83d1005d001e5d48007000a007c047803b0012001c00f8ba900220b5c0138ff10669004601d8ba9000e004402840099752007c0088431175200ec12b8007175200dc004403b803e015a013c007003e0c62003cba9031a007c02b8ba9002211ec05282db1022032c7bb8431017209e406d818703ae001a00fc01f00f6009c04e912500823f02013c03b004e007c5d4804a804f2ea404b8005030e155c01a801f00f6004416d9145038a0c842b7877f0f0e1a2435783a9004e02d401780ff021a2e7c03c40979752095c5d4801f000a))) (q (ReplayFast.packedGroup 4 0xb40178005011215640d4800b800a000405481a702922a341fe8fa8800f002c0038009033a01a406880af221d002e0008007005e00240ce80370a561a4c01680050ab206a40704007804a0004004800b00fa00140038cd1005e156406e8089002a02f404283fb135d001e005800900fa004c23c802f01ba008403e80050ab20004003801500ca01ac04f8708802b01f4002855900023ea403b8321031e023a005c01701aa00540328019028a002c12e4015802a00660048dd2802b00640a2801500171c6437c80e1028a000401a822d03a2002a00cc017001226bc086810f022a02fc22940178012374c0c58083028a065c00a40138002001c01140038032004c03e80028027000c0008007092e000c0c380090002001c0eb80130bf205c46f280170c6e41f42104017830e075c00080071d22074c097814500c5004e0c381d7001200040038f4906f2005c0e9812f002604f200bcf77003e33f2009c18703ae050c01280af045a097438c86f90017007c09a4003809e00140c385b10012000400180dd030e00142ab856d0f121b3400a8020801300040038057031a00d404e8005001244dc157808d0286002c019928d030e155c00b80131fa600440e78b6f005e02940008035000e15b43c385010d5e03c405a81950219005e0008057013a) (q (ReplayFast.packedGroup 3 0x1401b8cf7005a003c044800b151a003477382b71eee0412006d1770e561e94006400b800e06bc0008003059e001467b801b0a560024280918b0102042c06540058006001c01c40038002001c00d81af000600240098015005e0634057801704da19c40938139000a03a44eb80a9001604ac0d683370456009c02f807f21d23ddc63f40058002001401a818f06620042002c07d01ba0574002818d1fe200bc047805f1756327c3c481830d9a047a00bc001000e0024057818d002a004c15b80e100fa057406e8ee71fe20044651803500bd005600480130c0a0c9c01880d080270004003801b035e14ac0048037033a) (ReplayFast.packedGroup 0 0x3019e01b4000400381a6000600182cf0002001c0d7852b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36000 : (runProg 6 (evenMask 217) (s36000,get4 s36000 0) p36000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h63 h64 h74 h76 h80 h84 h96 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s36000 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),Z5473,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,Z6468,Z1954,Z1954⟩,⟨(R Z2876 u127 127),Z7592,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z259,(R Z4784 u76 76),Z259,Z259⟩,⟨Z1372,Z5678,Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3090 64),(R Z7821 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z606,(R Z4964 u78 78),Z606,Z606⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5805,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u112 Z2279 112),(R Z6872 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3524⟩,⟨⟨(R u20 Z974 20),(R (R Z5291 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨(R Z2612 u116 116),Z7216,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),(R Z5504 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6528 u116 116),Z1977,Z1977⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7632 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4824 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1402 20),(R (R Z5706 u63 63) u127 127),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u74 Z2171 74),Z6795,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5035 u63 63) u78 78) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5832 u117 117),Z1712,Z1712⟩,⟨Z2345,Z6918,Z2345,Z2345⟩,Z3574⟩,⟨⟨(R u20 Z990 20),Z5338,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1835,Z6208,Z1835,Z1835⟩,⟨(R Z2661 u116 116),Z7278,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4636 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1265 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z6596 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7728 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4864 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5747 u117 117),Z1485,Z1485⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,Z3372⟩,⟨⟨Z859,Z5214,Z859,Z859⟩,⟨Z1753,Z5866,Z1753,Z1753⟩,⟨(R (R Z2453 u79 79) u127 127),Z6965,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3649⟩,⟨⟨Z1070,(R (R Z5396 u63 63) u127 127),Z1070,Z1070⟩,⟨(R Z1865 u116 116),Z6284,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2678,Z7491,Z2678,Z2678⟩,Z3881⟩⟩,⟨⟨⟨Z163,(R (R (R Z4720 u63 63) u117 117) u127 127),Z163,Z163⟩,⟨(R u74 Z1317 74),(R Z5582 u117 117),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2062,Z6664,Z2062,Z2062⟩,⟨(R u57 Z3022 57),Z7759,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R (R (R Z4893 u63 63) u76 76) u127 127),Z519,Z519⟩,⟨(R (R Z1578 u32 32) u63 63),Z5781,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2246,Z6843,Z2246,Z2246⟩,Z3437⟩,⟨⟨(R Z914 u84 84),Z5260,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1790,Z5996,Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z6997,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨Z1106,Z5423,Z1106,Z1106⟩,⟨Z1899,Z6408,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z7544 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4366 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),Z5478,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,Z6484,Z1959,Z1959⟩,⟨Z2885,Z7596,Z2885,Z2885⟩⟩,⟨⟨Z270,(R (R (R Z4798 u63 63) u76 76) u127 127),Z270,Z270⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z6726,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7825 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z625,(R Z4993 u78 78),Z625,Z625⟩,⟨(R u1 Z1666 1),(R (R Z5810 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2292 u76 76),(R Z6879 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3531⟩,⟨⟨(R u20 Z978 20),(R (R Z5306 u63 63) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1823,Z6084,Z1823,Z1823⟩,⟨Z2623,Z7227,Z2623,Z2623⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R (R Z5508 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1987 7),Z6548,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7644,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4840 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1409 20),Z5715,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2183,(R Z6804 u116 116),Z2183,Z2183⟩,Z3318⟩,⟨⟨(R u7 Z725 7),(R Z5049 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5837 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2382 126),Z6922,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3595⟩,⟨⟨(R u20 Z996 20),(R (R Z5362 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1839,(R Z6228 u116 116),Z1839,Z1839⟩,⟨Z2665,Z7309,Z2665,Z2665⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4646 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z6614,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z7742,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4870 u76 76),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1497,(R (R Z5751 u63 63) u127 127),Z1497,Z1497⟩,⟨Z2232,Z6825,Z2232,Z2232⟩,Z3382⟩,⟨⟨(R u20 Z879 20),Z5224,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1758,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1758,Z1758⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6972,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3663⟩,⟨⟨(R Z1075 u117 117),(R (R Z5407 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1869 u116 116),Z6356,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u20 Z2682 20),Z7500,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4730 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u74 Z1331 74),(R (R Z5586 u63 63) u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u112 Z2070 112),Z6680,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z3046 121),(R Z7764 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4898 u76 76) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1584 96),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,Z3452⟩,⟨⟨(R u20 Z926 20),Z5268,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1796,Z6012,Z1796,Z1796⟩,⟨Z2560,(R Z7025 u116 116),Z2560,Z2560⟩,Z3725⟩,⟨⟨Z1114,(R (R Z5430 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1920 u117 117),Z6420,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z7568,Z2825,Z2825⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z5486,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6500,Z1968,Z1968⟩,⟨Z2897,Z7608,Z2897,Z2897⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4804 u76 76),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1390,(R (R Z5697 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2138,Z6753,Z2138,Z2138⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7832 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z5011 u63 63) u78 78) u127 127),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6903,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u20 Z982 20),Z5310,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1827,Z6100,Z1827,Z1827⟩,⟨Z2651,Z7251,Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4540 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1210 96),(R Z5528 u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1995 7),(R Z6564 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7683 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R (R (R Z4848 u63 63) u76 76) u127 127),Z387,Z387⟩,⟨Z1424,(R (R Z5724 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2198,Z6808,Z2198,Z2198⟩,Z3326⟩,⟨⟨(R u65 Z843 65),(R Z5054 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,(R (R Z5856 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2401,Z6946,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z1044,Z5380,Z1044,Z1044⟩,⟨Z1848,Z6248,Z1848,Z1848⟩,⟨(R u20 Z2670 20),Z7332,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4692 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),Z6632,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2964 121),Z7747,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4874 u76 76),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u126 Z1533 126),Z5758,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,Z3388⟩,⟨⟨Z899,Z5233,Z899,Z899⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6982,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3677⟩,⟨⟨Z1082,(R Z5413 u117 117),Z1082,Z1082⟩,⟨Z1879,Z6376,Z1879,Z1879⟩,⟨(R u20 Z2686 20),Z7512,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4748 u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1347,(R (R Z5662 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u57 Z2086 57),(R Z6696 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7799,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,(R (R (R Z4902 u63 63) u76 76) u127 127),Z555,Z555⟩,⟨(R u96 Z1634 96),Z5791,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2264 u48 48),Z6860,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3503⟩,⟨⟨(R Z964 u84 84),Z5279,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1805,(R Z6024 u116 116),Z1805,Z1805⟩,⟨(R (R Z2586 u54 54) u58 58),Z7178,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z1121,(R Z5460 u117 117),Z1121,Z1121⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R Z2849 u63 63),Z7582,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),Z5500,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,Z6512,Z1973,Z1973⟩,⟨Z2920,(R Z7621 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1394,(R Z5702 u117 117),Z1394,Z1394⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6767,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5027 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2336,Z6909,Z2336,Z2336⟩,Z3568⟩,⟨⟨(R u20 Z986 20),Z5318,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1831,Z6188,Z1831,Z1831⟩,⟨Z2657,(R Z7255 u116 116),Z2657,Z2657⟩,Z3806⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4588 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1235,Z5540,Z1235,Z1235⟩,⟨(R u71 Z2010 71),Z6580,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),Z7696,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1461,(R (R Z5742 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2217,Z6813,Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u65 Z851 65),Z5205,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R (R Z5861 u63 63) u127 127),Z1746,Z1746⟩,⟨(R Z2427 u63 63),Z6955,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3642⟩,⟨⟨Z1050,Z5387,Z1050,Z1050⟩,⟨Z1855,Z6264,Z1855,Z1855⟩,⟨Z2674,(R Z7360 u116 116),Z2674,Z2674⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5577 u117 117),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R Z2056 u48 48),(R Z6648 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7753,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z503,(R (R (R Z4882 u63 63) u76 76) u127 127),Z503,Z503⟩,⟨(R u126 Z1544 126),Z5766,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,Z3427⟩,⟨⟨Z910,Z5253,Z910,Z910⟩,⟨Z1773,Z5984,Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z6991,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5417 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,Z6388,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7520 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1359,Z5670,Z1359,Z1359⟩,⟨(R u57 Z2095 57),(R Z6712 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3079,Z7809,Z3079,Z3079⟩⟩,⟨⟨(R Z570 u10 10),(R Z4949 u78 78),(R Z570 u10 10),(R Z570 u10 10)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5795 u63 63) u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2271,Z6865,Z2271,Z2271⟩,Z3512⟩,⟨⟨Z969,Z5283,Z969,Z969⟩,⟨Z1815,Z6048,Z1815,Z1815⟩,⟨(R Z2607 u116 116),Z7204,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3754⟩,⟨⟨Z1126,(R Z5469 u117 117),Z1126,Z1126⟩,⟨Z1937,Z6452,Z1937,Z1937⟩,⟨(R (R Z2872 u117 117) u127 127),Z7588,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4360,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z5475,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,Z6472,Z1955,Z1955⟩,⟨(R (R Z2877 u117 117) u127 127),Z7593,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4787 u76 76),Z267,Z267⟩,⟨Z1373,(R (R Z5679 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z6721,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3091,Z7822,Z3091,Z3091⟩⟩,⟨⟨Z609,(R (R (R Z4965 u63 63) u78 78) u127 127),Z609,Z609⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5806 u63 63) u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u112 Z2280 112),Z6874,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3527⟩,⟨⟨(R u20 Z975 20),Z5301,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,⟨Z2613,Z7217,Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6532,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7633,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u20 Z1403 20),(R (R Z5707 u63 63) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u74 Z2175 74),Z6796,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1723,Z1723⟩,⟨Z2346,Z6919,Z2346,Z2346⟩,Z3589⟩,⟨⟨(R u20 Z992 20),(R (R Z5339 u63 63) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1836,Z6212,Z1836,Z1836⟩,⟨(R Z2662 u116 116),(R Z7288 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4640,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1268 121),Z5551,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z6600,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7732 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4865 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5748 u117 117),Z1487,Z1487⟩,⟨Z2224,Z6818,Z2224,Z2224⟩,Z3373⟩,⟨⟨Z864,Z5219,Z864,Z864⟩,⟨Z1754,(R (R Z5867 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u112 Z2482 112),Z6967,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩,⟨⟨(R Z1072 u117 117),Z5403,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1866,(R Z6288 u116 116),Z1866,Z1866⟩,⟨(R u20 Z2679 20),Z7494,(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4724,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u74 Z1322 74),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u112 Z2064 112),(R Z6668 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3032 57),(R Z7761 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z4895 u76 76),Z535,Z535⟩,⟨(R Z1579 u63 63),(R (R Z5782 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2250,Z6844,Z2250,Z2250⟩,Z3439⟩,⟨⟨Z915,Z5265,Z915,Z915⟩,⟨Z1791,Z6000,Z1791,Z1791⟩,⟨(R u121 Z2547 121),(R Z6999 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨Z1108,Z5426,Z1108,Z1108⟩,⟨Z1902,Z6410,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z7562 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4368 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1143 7),Z5479,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,(R Z6488 u116 116),Z1962,Z1962⟩,⟨(R u64 Z2886 64),Z7601,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z271,(R Z4801 u76 76),Z271,Z271⟩,⟨Z1387,(R Z5694 u117 117),Z1387,Z1387⟩,⟨(R u121 Z2128 121),Z6730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z7827,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R (R Z4998 u78 78) u117 117),Z644,Z644⟩,⟨(R u1 Z1672 1),(R Z5811 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2295,(R Z6881 u116 116),Z2295,Z2295⟩,Z3533⟩,⟨⟨(R u20 Z979 20),(R Z5307 u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1824,Z6088,Z1824,Z1824⟩,⟨Z2632,(R Z7246 u116 116),Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨Z35,(R (R Z4510 u63 63) u127 127),Z35,Z35⟩,⟨Z1182,Z5521,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6552,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7647,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4845 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1410,(R (R Z5716 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2189,Z6805,Z2189,Z2189⟩,Z3319⟩,⟨⟨Z811,(R (R (R Z5050 u63 63) u78 78) u127 127),Z811,Z811⟩,⟨Z1734,(R Z5853 u117 117),Z1734,Z1734⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6923,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3608⟩,⟨⟨Z1023,Z5370,Z1023,Z1023⟩,⟨Z1842,Z6232,Z1842,Z1842⟩,⟨Z2667,Z7320,Z2667,Z2667⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2024,Z6616,Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z7743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u78 78),(R Z4871 u76 76),(R (R (R u74 Z487 74) u76 76) u78 78),(R (R (R u74 Z487 74) u76 76) u78 78)⟩,⟨Z1498,(R (R Z5752 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2233,(R Z6827 u116 116),Z2233,Z2233⟩,Z3384⟩,⟨⟨Z882,Z5227,Z882,Z882⟩,⟨Z1759,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1759,Z1759⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6976,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3665⟩,⟨⟨Z1076,Z5409,Z1076,Z1076⟩,⟨(R Z1870 u116 116),Z6360,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2683,Z7501,Z2683,Z2683⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4732 u63 63) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1336,Z5654,Z1336,Z1336⟩,⟨(R u112 Z2073 112),(R Z6684 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3047 121),(R Z7766 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4899 u76 76) u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1590,Z5786,Z1590,Z1590⟩,⟨Z2257,Z6857,Z2257,Z2257⟩,Z3454⟩,⟨⟨Z943,Z5274,Z943,Z943⟩,⟨Z1797,Z6014,Z1797,Z1797⟩,⟨(R (R Z2581 u54 54) u58 58),Z7026,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z1115,Z5451,Z1115,Z1115⟩,⟨(R Z1921 u117 117),Z6424,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2826,(R Z7576 u116 116),Z2826,Z2826⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4402,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6504,Z1969,Z1969⟩,⟨Z2907,Z7612,Z2907,Z2907⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4809 u76 76) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,Z5699,Z1391,Z1391⟩,⟨(R (R Z2157 u46 46) u58 58),Z6754,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7842 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z5019 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6905,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u20 Z983 20),(R (R Z5311 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1828,Z6172,Z1828,Z1828⟩,⟨Z2652,Z7252,Z2652,Z2652⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1217 96),Z5529,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u7 Z1996 7),Z6568,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z7691,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4850 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1427 96),(R (R Z5731 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,Z3328⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5055 u63 63) u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5858 u117 117),Z1741,Z1741⟩,⟨(R Z2423 u48 48),Z6949,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3632⟩,⟨⟨Z1046,(R (R Z5381 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1849,Z6252,Z1849,Z1849⟩,⟨Z2671,Z7333,Z2671,Z2671⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1288,(R (R Z5565 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2053,Z6636,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7749,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R u126 Z1535 126),Z5759,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2238,Z6835,Z2238,Z2238⟩,Z3390⟩,⟨⟨Z907,(R (R Z5234 u63 63) u127 127),Z907,Z907⟩,⟨Z1763,Z5968,Z1763,Z1763⟩,⟨(R (R u112 Z2501 112) u128 128),Z6983,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3689⟩,⟨⟨Z1088,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,⟨Z2735,Z7513,Z2735,Z2735⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4749 u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1349,Z5663,Z1349,Z1349⟩,⟨(R u57 Z2089 57),Z6700,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z7800,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z556,(R (R (R Z4903 u63 63) u76 76) u127 127),Z556,Z556⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5792 u117 117),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R Z2267 u48 48),(R Z6861 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3505⟩,⟨⟨(R Z966 u84 84),Z5280,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨Z2593,(R Z7186 u116 116),Z2593,Z2593⟩,Z3735⟩,⟨⟨Z1123,Z5462,Z1123,Z1123⟩,⟨Z1925,Z6440,Z1925,Z1925⟩,⟨(R Z2850 u63 63),Z7584,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),Z5501,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,Z6516,Z1974,Z1974⟩,⟨(R (R Z2925 u116 116) u128 128),Z7622,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4818 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1396 20),(R Z5703 u117 117),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6769,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z5028 u63 63) u78 78) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5828 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2339,Z6911,Z2339,Z2339⟩,Z3569⟩,⟨⟨(R u20 Z987 20),Z5321,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1832,Z6192,Z1832,Z1832⟩,⟨Z2658,Z7261,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4604,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),Z6584,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z7705,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4859 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5744,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2219,Z6814,Z2219,Z2219⟩,Z3353⟩,⟨⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,(R (R Z5862 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z6957 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3644⟩,⟨⟨Z1051,Z5388,Z1051,Z1051⟩,⟨Z1857,Z6268,Z1857,Z1857⟩,⟨(R u20 Z2675 20),(R Z7386 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4707 u63 63) u127 127),Z141,Z141⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5579,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u112 Z2058 112),Z6652,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z7754,Z3018,Z3018⟩⟩,⟨⟨Z514,(R Z4889 u76 76),Z514,Z514⟩,⟨Z1553,(R (R Z5767 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R Z911 u84 84),Z5255,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1779,Z5988,Z1779,Z1779⟩,⟨(R u57 Z2518 57),Z6993,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5419,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1895,Z6392,Z1895,Z1895⟩,⟨(R u126 Z2809 126),Z7521,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4775 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1363,(R (R Z5671 u63 63) u127 127),Z1363,Z1363⟩,⟨(R u121 Z2112 121),Z6714,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3080,(R Z7810 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R (R Z572 u10 10) u16 16),(R Z4950 u78 78),(R (R Z572 u10 10) u16 16),(R (R Z572 u10 10) u16 16)⟩,⟨(R u96 Z1643 96),Z5802,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2273 112),Z6866,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3515⟩,⟨⟨(R u20 Z971 20),(R (R Z5284 u63 63) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1816,Z6052,Z1816,Z1816⟩,⟨(R Z2608 u116 116),Z7205,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩,⟨⟨Z1127,Z5470,Z1127,Z1127⟩,⟨(R (R Z1949 u46 46) u54 54),Z6456,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7589,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4362,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),Z5476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6476,Z1956,Z1956⟩,⟨Z2878,Z7594,Z2878,Z2878⟩⟩,⟨⟨Z268,(R Z4793 u76 76),Z268,Z268⟩,⟨Z1375,(R Z5683 u117 117),Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3095 u58 58),Z7823,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z615,(R Z4977 u78 78),Z615,Z615⟩,⟨Z1659,(R Z5807 u117 117),Z1659,Z1659⟩,⟨Z2282,(R Z6876 u116 116),Z2282,Z2282⟩,Z3528⟩,⟨⟨(R u20 Z976 20),(R (R Z5302 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1821,Z6076,Z1821,Z1821⟩,⟨Z2619,Z7223,Z2619,Z2619⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4500 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z5506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6536,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4838 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1404,(R Z5713 u117 117),Z1404,Z1404⟩,⟨(R u74 Z2177 74),Z6799,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z5047 u78 78) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5835,Z1724,Z1724⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6920,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3591⟩,⟨⟨(R u20 Z994 20),Z5360,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1837,Z6216,Z1837,Z1837⟩,⟨(R Z2663 u116 116),(R Z7292 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4644,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u121 Z1270 121),Z5556,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z6604,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z7737,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4866 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1495,Z1495⟩,⟨Z2226,Z6819,Z2226,Z2226⟩,Z3375⟩,⟨⟨(R u20 Z875 20),Z5220,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1755,(R (R Z5868 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6969 u116 116),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3653⟩,⟨⟨(R Z1073 u117 117),Z5405,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1867 u116 116),Z6292,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2680,Z7497,Z2680,Z2680⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4726 u63 63) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u74 Z1326 74),Z5584,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u112 Z2067 112),Z6672,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3033 57),Z7762,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4896 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 Z1580 96),(R Z5783 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2251,(R Z6846 u116 116),Z2251,Z2251⟩,Z3443⟩,⟨⟨(R Z916 u84 84),Z5266,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1793,Z6004,Z1793,Z1793⟩,⟨(R u121 Z2548 121),Z7016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨Z1109,(R Z5427 u117 117),Z1109,Z1109⟩,⟨(R Z1918 u117 117),Z6412,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2818 126),(R Z7566 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,Z6492,Z1963,Z1963⟩,⟨(R u64 Z2887 64),(R Z7603 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z292,(R Z4802 u76 76),Z292,Z292⟩,⟨Z1388,Z5695,Z1388,Z1388⟩,⟨Z2131,Z6750,Z2131,Z2131⟩,⟨(R Z3121 u116 116),(R Z7828 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5001 u63 63) u78 78) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5812 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2310,(R Z6883 u116 116),Z2310,Z2310⟩,Z3534⟩,⟨⟨(R u20 Z980 20),(R Z5308 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1825,Z6092,Z1825,Z1825⟩,⟨Z2635,Z7249,Z2635,Z2635⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1195 20),Z5524,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1992 7),Z6556,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7650 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4846 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1414 20),Z5720,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2194,Z6806,Z2194,Z2194⟩,Z3322⟩,⟨⟨(R u1 Z823 1),(R (R Z5052 u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5854,Z1735,Z1735⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6926,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3610⟩,⟨⟨Z1032,Z5371,Z1032,Z1032⟩,⟨Z1845,Z6240,Z1845,Z1845⟩,⟨Z2668,Z7322,Z2668,Z2668⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4684,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5562 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z6620,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7744,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u74 Z488 74) u76 76) u78 78),(R (R Z4872 u76 76) u117 117),(R (R (R u74 Z488 74) u76 76) u78 78),(R (R (R u74 Z488 74) u76 76) u78 78)⟩,⟨Z1499,Z5756,Z1499,Z1499⟩,⟨Z2235,Z6829,Z2235,Z2235⟩,Z3385⟩,⟨⟨Z895,(R Z5231 u117 117),Z895,Z895⟩,⟨Z1760,(R (R Z5872 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6978,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3674⟩,⟨⟨Z1077,Z5410,Z1077,Z1077⟩,⟨Z1871,Z6364,Z1871,Z1871⟩,⟨(R u20 Z2684 20),Z7508,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4739 u76 76) u78 78),Z194,Z194⟩,⟨Z1341,(R Z5659 u117 117),Z1341,Z1341⟩,⟨(R Z2079 u72 72),Z6688,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u121 Z3048 121),(R Z7768 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,Z3456⟩,⟨⟨Z958,Z5275,Z958,Z958⟩,⟨Z1799,Z6016,Z1799,Z1799⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7032 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z1118,Z5452,Z1118,Z1118⟩,⟨(R Z1922 u117 117),Z6428,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2832,Z7578,Z2832,Z2832⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,Z6506,Z1971,Z1971⟩,⟨Z2908,Z7614,Z2908,Z2908⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4810 u76 76),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1392,Z5700,Z1392,Z1392⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6760,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z7844 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5020 u63 63) u78 78) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2323,Z6906,Z2323,Z2323⟩,Z3564⟩,⟨⟨(R u20 Z984 20),(R (R Z5312 u63 63) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1829,Z6180,Z1829,Z1829⟩,⟨Z2655,Z7253,Z2655,Z2655⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4552 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1223 96),(R (R Z5531 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1997 7),Z6572,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z7693,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4854 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u96 Z1433 96),(R Z5739 u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5056 u63 63) u78 78) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨(R (R Z2425 u48 48) u63 63),Z6950,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3633⟩,⟨⟨Z1047,Z5384,Z1047,Z1047⟩,⟨Z1851,Z6256,Z1851,Z1851⟩,⟨Z2672,Z7334,Z2672,Z2672⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4700,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5575,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2054 u48 48),Z6640,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7750,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u78 78),(R Z4880 u76 76),(R (R (R u74 Z492 74) u76 76) u78 78),(R (R (R u74 Z492 74) u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5760 u63 63) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2239,(R Z6837 u116 116),Z2239,Z2239⟩,Z3422⟩,⟨⟨Z908,Z5248,Z908,Z908⟩,⟨Z1764,Z5976,Z1764,Z1764⟩,⟨Z2507,Z6988,Z2507,Z2507⟩,Z3690⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5415,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1888,Z6384,Z1888,Z1888⟩,⟨(R (R Z2740 u54 54) u61 61),Z7515,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4750 u63 63) u76 76) u78 78) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,(R Z5668 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2091 57),(R Z6704 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3069 u127 127),(R Z7801 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z566,(R Z4935 u78 78),Z566,Z566⟩,⟨(R u96 Z1637 96),Z5793,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u112 Z2269 112),Z6862,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3508⟩,⟨⟨(R Z967 u84 84),(R Z5281 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1813,Z6036,Z1813,Z1813⟩,⟨Z2596,Z7202,Z2596,Z2596⟩,Z3738⟩,⟨⟨Z1124,(R (R Z5463 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1928,(R Z6444 u116 116),Z1928,Z1928⟩,⟨Z2857,(R Z7586 u116 116),Z2857,Z2857⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4418 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6520,Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),Z7623,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4822 u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1397,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1397,Z1397⟩,⟨(R u74 Z2166 74),Z6793,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R Z5032 u78 78) u117 117),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2342,Z6912,Z2342,Z2342⟩,Z3570⟩,⟨⟨(R u20 Z988 20),Z5324,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1833,Z6196,Z1833,Z1833⟩,⟨Z2659,Z7266,Z2659,Z2659⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),Z5548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),Z6588,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z7708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4862 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5745,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,Z3355⟩,⟨⟨(R u65 Z854 65),(R (R Z5207 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R Z5864 u117 117),Z1750,Z1750⟩,⟨(R u112 Z2429 112),Z6961,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3645⟩,⟨⟨Z1054,(R (R Z5389 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1859,Z6272,Z1859,Z1859⟩,⟨(R u20 Z2676 20),Z7489,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3868⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4712 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5580 u63 63) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2059,Z6656,Z2059,Z2059⟩,⟨(R u57 Z3020 57),Z7755,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,(R Z4891 u76 76),Z515,Z515⟩,⟨(R Z1574 u32 32),(R (R Z5778 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2244,Z6841,Z2244,Z2244⟩,Z3433⟩,⟨⟨(R Z912 u84 84),Z5256,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1787,Z5990,Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z6995,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨Z1103,Z5420,Z1103,Z1103⟩,⟨Z1897,Z6400,Z1897,Z1897⟩,⟨(R u126 Z2812 126),Z7527,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1365,(R Z5676 u117 117),Z1365,Z1365⟩,⟨(R u121 Z2115 121),Z6717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3088 64),Z7812,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z599,(R (R (R Z4951 u63 63) u78 78) u127 127),Z599,Z599⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5803 u117 117),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u112 Z2274 112),(R Z6867 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3519⟩,⟨⟨(R u20 Z972 20),Z5289,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨(R Z2610 u116 116),Z7211,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3763⟩,⟨⟨Z1128,Z5471,Z1128,Z1128⟩,⟨(R (R Z1950 u46 46) u54 54),Z6460,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z7590,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4364,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R Z5477 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6480,Z1957,Z1957⟩,⟨Z2884,(R Z7595 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z269,(R Z4796 u76 76),Z269,Z269⟩,⟨Z1378,(R (R Z5686 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7824,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z620,(R (R (R Z4978 u63 63) u78 78) u127 127),Z620,Z620⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2285 112),Z6878,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3530⟩,⟨⟨(R u20 Z977 20),Z5305,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,⟨Z2620,(R Z7225 u116 116),Z2620,Z2620⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4504,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6544,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7641 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4839 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1408 20),Z5714,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u74 Z2180 74),Z6802,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z723 7),(R Z5048 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5836 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2380 126),Z6921,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3594⟩,⟨⟨(R u20 Z995 20),Z5361,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1838,Z6224,Z1838,Z1838⟩,⟨(R Z2664 u116 116),Z7308,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4645 u63 63) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u121 Z1271 121),Z5557,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z6612,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z7739 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 Z476 74),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨Z2230,Z6821,Z2230,Z2230⟩,Z3380⟩,⟨⟨(R u20 Z877 20),(R (R Z5221 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1757,(R Z5869 u117 117),Z1757,Z1757⟩,⟨(R u112 Z2485 112),Z6970,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3658⟩,⟨⟨(R Z1074 u117 117),Z5406,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1868 u116 116),Z6352,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2681 20),(R Z7499 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4728 u63 63) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u74 Z1328 74),(R (R Z5585 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2068,Z6676,Z2068,Z2068⟩,⟨(R u57 Z3034 57),Z7763,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4897 u63 63) u76 76) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1581 96),(R Z5784 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2252,Z6847,Z2252,Z2252⟩,Z3451⟩,⟨⟨Z917,(R (R Z5267 u63 63) u127 127),Z917,Z917⟩,⟨Z1794,Z6008,Z1794,Z1794⟩,⟨(R Z2556 u117 117),Z7023,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3716⟩,⟨⟨Z1112,Z5429,Z1112,Z1112⟩,⟨Z1919,Z6416,Z1919,Z1919⟩,⟨(R Z2821 u117 117),Z7567,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z5484 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1965,Z6496,Z1965,Z1965⟩,⟨Z2888,Z7607,Z2888,Z2888⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4803 u76 76),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7830 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5010 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6901,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u20 Z981 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1826,(R Z6096 u116 116),Z1826,Z1826⟩,⟨Z2637,Z7250,Z2637,Z2637⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1206 u32 32),Z5527,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1993 7),Z6560,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7651,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4847 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1421 96),Z5723,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2196,Z6807,Z2196,Z2196⟩,Z3323⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5053 u63 63) u78 78) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z5855,Z1739,Z1739⟩,⟨(R u126 Z2391 126),(R Z6930 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨Z1038,(R (R Z5372 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1846,Z6244,Z1846,Z1846⟩,⟨Z2669,(R Z7330 u116 116),Z2669,Z2669⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4688,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z6628,Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R Z7746 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u78 78),(R Z4873 u76 76),(R (R (R u74 Z489 74) u76 76) u78 78),(R (R (R u74 Z489 74) u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5757 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2236,Z6832,Z2236,Z2236⟩,Z3386⟩,⟨⟨Z897,Z5232,Z897,Z897⟩,⟨Z1761,Z5956,Z1761,Z1761⟩,⟨(R u112 (R u80 Z2495 80) 112),(R Z6980 u116 116),(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,Z3675⟩,⟨⟨Z1079,(R (R Z5411 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1876,Z6368,Z1876,Z1876⟩,⟨(R u20 Z2685 20),(R Z7510 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4742 u76 76) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1346,Z5661,Z1346,Z1346⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z7798,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z554,(R Z4901 u76 76),Z554,Z554⟩,⟨(R u96 Z1633 96),(R (R Z5788 u63 63) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2262,Z6859,Z2262,Z2262⟩,Z3501⟩,⟨⟨Z961,(R (R Z5276 u63 63) u127 127),Z961,Z961⟩,⟨Z1803,Z6020,Z1803,Z1803⟩,⟨(R (R Z2585 u54 54) u58 58),Z7174,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3732⟩,⟨⟨Z1119,(R (R Z5453 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z1923 u117 117),Z6432,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,Z7581,Z2837,Z2837⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4408 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,Z6508,Z1972,Z1972⟩,⟨Z2914,(R Z7616 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),(R Z4811 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1393,(R (R Z5701 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z6762 u116 116),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z5024 u78 78),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2332,Z6907,Z2332,Z2332⟩,Z3566⟩,⟨⟨(R u20 Z985 20),Z5315,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1830,Z6184,Z1830,Z1830⟩,⟨Z2656,Z7254,Z2656,Z2656⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5534,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2007 71),Z6576,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z7695 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4857 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5741,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,Z3351⟩,⟨⟨(R u65 Z849 65),Z5199,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5860,Z1744,Z1744⟩,⟨(R (R Z2426 u48 48) u63 63),Z6951,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3635⟩,⟨⟨Z1049,Z5385,Z1049,Z1049⟩,⟨Z1853,Z6260,Z1853,Z1853⟩,⟨(R u20 Z2673 20),Z7359,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4704,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5576 u63 63) u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R Z2055 u48 48),Z6644,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R Z4881 u76 76),Z493,Z493⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5765,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2240,Z6838,Z2240,Z2240⟩,Z3425⟩,⟨⟨Z909,Z5249,Z909,Z909⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u57 Z2509 57),(R Z6990 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5416 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,Z6386,Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z7518,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z5669,Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z6708,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z7808,Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u10 10) u16 16),(R (R (R Z4936 u63 63) u78 78) u127 127),(R (R Z569 u10 10) u16 16),(R (R Z569 u10 10) u16 16)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5794,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2270,Z6864,Z2270,Z2270⟩,Z3509⟩,⟨⟨(R Z968 u84 84),Z5282,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1814,Z6040,Z1814,Z1814⟩,⟨Z2605,Z7203,Z2605,Z2605⟩,Z3739⟩,⟨⟨Z1125,Z5464,Z1125,Z1125⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨Z2858,Z7587,Z2858,Z2858⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4420 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),(R Z5503 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,Z6524,Z1976,Z1976⟩,⟨(R Z2928 u128 128),(R Z7628 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4823 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1398,Z5705,Z1398,Z1398⟩,⟨Z2167,Z6794,Z2167,Z2167⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z716 7),(R Z5034 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5831 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2344,(R Z6915 u116 116),Z2344,Z2344⟩,Z3572⟩,⟨⟨(R u20 Z989 20),(R (R Z5326 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1834,Z6200,Z1834,Z1834⟩,⟨(R Z2660 u116 116),Z7267,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4620 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),Z6592,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4863 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5746 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2222,(R Z6816 u116 116),Z2222,Z2222⟩,Z3359⟩,⟨⟨(R u65 Z856 65),Z5213,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1752,Z1752⟩,⟨(R u112 Z2432 112),Z6963,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3647⟩,⟨⟨Z1060,Z5394,Z1060,Z1060⟩,⟨Z1862,Z6276,Z1862,Z1862⟩,⟨Z2677,Z7490,Z2677,Z2677⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4716 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1316,(R Z5581 u117 117),Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z6660,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3021 57),(R Z7757 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4892 u76 76),Z518,Z518⟩,⟨(R (R Z1577 u32 32) u63 63),Z5780,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2245,Z6842,Z2245,Z2245⟩,Z3434⟩,⟨⟨(R Z913 u84 84),(R (R Z5257 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z6996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨Z1105,Z5422,Z1105,Z1105⟩,⟨Z1898,Z6404,Z1898,Z1898⟩,⟨(R u126 Z2813 126),(R Z7529 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4120 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4783 u63 63) u76 76) u127 127),Z247,Z247⟩,⟨Z1369,Z5677,Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3089 64),(R Z7813 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z602,(R Z4963 u78 78),Z602,Z602⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5804,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2276,Z6869,Z2276,Z2276⟩,Z3522⟩,⟨⟨(R u20 Z973 20),Z5290,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2611,(R Z7213 u116 116),Z2611,Z2611⟩,Z3775⟩,⟨⟨Z1129,(R (R Z5472 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1951,Z6464,Z1951,Z1951⟩,⟨(R (R Z2875 u117 117) u127 127),Z7591,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4340⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36000 ok36000)
