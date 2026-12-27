import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s20951 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8412634131997808754742) (lf 286739) (lf 286739)) (node (lf 3557187603) (lf 134704670638088) (lf 3557187603) (lf 3557187603)) (node (lf 15772442819) (lf 7969876235535350530084) (lf 15772442819) (lf 15772442819)) (lf 3506539)) (node (node (lf 46732801187861) (lf 9150611983537613340730) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1130507971886301232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1974449) (lf 972881979022852158) (lf 1974449) (lf 1974449)) (lf 112158642372619)) (node (node (lf 4228112411) (lf 126452293746752) (lf 4228112411) (lf 4228112411)) (node (lf 12175328511995280900106) (lf 972874282441244680) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 69826438225983) (lf 1116978477951549468)) (node (node (lf 1333096279248781348) (lf 9150593984532266614870) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 53332287348821) (lf 90164651393046) (lf 53332287348821) (lf 53332287348821)) (lf 3473717) (lf 1026919677798383668))) (node (node (node (lf 4630618117) (lf 8634058111277509328950) (lf 4630618117) (lf 4630618117)) (node (lf 1387139475112755220) (lf 137998105427980) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 13208400242012121219142) (lf 828753595599355942) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 10256777044239291965446) (lf 128649974579264) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 16845226054) (lf 69823350956091) (lf 69823350956091)) (lf 2056371) (lf 1117021358502264843)) (node (node (lf 2886000675) (lf 119855223881800) (lf 2886000675) (lf 2886000675)) (node (lf 16175079629) (lf 738667307118805004) (lf 16175079629) (lf 16175079629)) (lf 3514795) (lf 94562832351276)) (node (node (lf 128655344099490) (lf 8855473103149164445786) (lf 128655344099490) (lf 128655344099490)) (node (lf 16711885015) (lf 6789149501329412243482) (lf 16711885015) (lf 16711885015)) (lf 3162439) (lf 954862085505450036))) (node (node (node (lf 352267) (lf 1080963974583681078) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 1130500273828397082) (lf 34638307581975) (lf 34638307581975)) (node (lf 61030076604459) (lf 7969786166841337839658) (lf 61030076604459) (lf 61030076604459)) (lf 837768490630152203)) (node (node (lf 102265051635858) (lf 1026937269984591936) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734412161093) (lf 91262015422472) (lf 46734412161093) (lf 46734412161093)) (lf 8523800631) (lf 8633913981795782049820)) (node (node (lf 6778429477) (lf 1026932873683042380) (lf 6778429477) (lf 6778429477)) (node (lf 8043744303020015894674) (lf 765688907164893196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227927) (lf 9150566939844758159404)) (node (node (lf 97318390243469) (lf 9150639028225121796196) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853197) (lf 828750297064472608) (lf 14832853197) (lf 14832853197)) (lf 3375445) (lf 9150639001836842729524))) (node (node (node (lf 1140957193) (lf 102263037689914) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023607) (lf 137999716040740) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676941) (lf 7231979461982978293816) (lf 15906676941) (lf 15906676941)) (lf 123151745286155)) (node (node (lf 121506840682651) (lf 1117012562409111616) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 90164651393032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16711884985) (lf 9150548916650155622428)) (node (node (lf 88859811120685952352403462) (lf 1008922873220038740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 6125057704176870785044) (lf 1761367) (lf 1761367)) (lf 3457321) (lf 819754092523339828)) (node (node (lf 7449600047) (lf 16441851912) (lf 7449600047) (lf 7449600047)) (node (lf 53332690018337) (lf 7231916400593078714404) (lf 53332690018337) (lf 53332690018337)) (lf 3277151) (lf 837769594705231926)))) (node (node (node (node (lf 1335429) (lf 8265096208204882935862) (lf 1335429) (lf 1335429)) (node (lf 12148170915) (lf 16442572808) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542244) (lf 90167336026148) (lf 195719848542244) (lf 195719848542244)) (lf 3309935)) (node (node (lf 117110136283283) (lf 9150639005135377612858) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029098) (lf 1130507972423172152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1666396739890462770) (lf 972885279034245188) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117656200593419)) (node (node (lf 6375858207) (lf 1117024657037197376) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199620) (lf 101160036270088) (lf 182524098199620) (lf 182524098199620)) (lf 1040449) (lf 8264952087519248678956)) (node (node (lf 58827831877675) (lf 1026938371241181270) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769431) (lf 855775192826560534) (lf 66526963769431) (lf 66526963769431)) (lf 3408183) (lf 1116991671687970868))) (node (node (node (lf 11074183301) (lf 8486511180285328752694) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 137999044263958) (lf 103916265447573) (lf 103916265447573)) (node (lf 15504007335) (lf 828753598283710502) (lf 15504007335) (lf 15504007335)) (lf 3416479)) (node (node (lf 14564139169) (lf 954875276826345536) (lf 14564139169) (lf 14564139169)) (node (lf 12819316918) (lf 138003205570648) (lf 12819316918) (lf 12819316918)) (lf 9224480056518695862450) (lf 774704902110019612)) (node (node (lf 12013838499) (lf 1117018059967332424) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 6789140486433576091660) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 1008900880973955116)) (node (node (lf 24741897609229) (lf 9150639022727563657306) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 7969849208440028119066) (lf 16711950553) (lf 16711950553)) (lf 3342663) (lf 9150548929844295155764))) (node (node (node (lf 80999653353768227677749252) (lf 954865381221597242) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 137999044624410) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630361895557480490) (lf 828759093157494832) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1080962874132037643)) (node (node (lf 119859250946194) (lf 981902372551442496) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926090784102505085681668) (lf 738675003700232200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16712130791) (lf 963856087936139292)) (node (node (lf 125906229436579) (lf 1117004866230616140) (lf 125906229436579) (lf 125906229436579)) (node (lf 1531270608053633044) (lf 792710504929165324) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244315) (lf 9150593961442522431532)) (node (node (lf 8707709976289488486540) (lf 9150639029324633423974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101304989) (lf 747687702794911780) (lf 15101304989) (lf 15101304989)) (lf 3490133) (lf 837769590544482358))) (node (node (node (lf 3288473609) (lf 9150539925943575281722) (lf 3288473609) (lf 3288473609)) (node (lf 8120639541) (lf 1130504672680280102) (lf 8120639541) (lf 8120639541)) (node (lf 62129856929895) (lf 882806687000985656) (lf 62129856929895) (lf 62129856929895)) (lf 136347495432203)) (node (node (lf 103914386186381) (lf 1053965465221333056) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504384708614) (lf 90167335747592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2056379) (lf 8412724189696705167388)) (node (node (lf 126456052375714) (lf 9150621005030519259220) (lf 126456052375714) (lf 126456052375714)) (node (lf 48934106488855) (lf 6789149498030877360148) (lf 48934106488855) (lf 48934106488855)) (lf 3260715) (lf 8855256909476329340980)) (node (node (lf 4362477613) (lf 137999446966280) (lf 4362477613) (lf 4362477613)) (node (lf 123709823844512) (lf 792723701753053220) (lf 123709823844512) (lf 123709823844512)) (lf 3391845) (lf 963870381587300406)))) (node (node (node (node (lf 1597603) (lf 954863185017077814) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 1130491476795719692) (lf 12282388627) (lf 12282388627)) (node (lf 15369789637) (lf 972867686848200740) (lf 15369789637) (lf 15369789637)) (lf 3424627)) (node (node (lf 14295408773) (lf 1116994970625966138) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 138001460871230) (lf 12685107373) (lf 12685107373)) (lf 2007251) (lf 1053965465221333003)) (node (node (lf 10625612834976808796176) (lf 963886874261880904) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14832738501) (lf 882809985133166600) (lf 14832738501) (lf 14832738501)) (lf 925793) (lf 819749694476828716)) (node (node (lf 102815948431523) (lf 1080981566769725526) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426865737) (lf 96763331870742) (lf 66526426865737) (lf 66526426865737)) (lf 3391803) (lf 1008905279020531764))) (node (node (node (lf 188423) (lf 9150611981338590085174) (lf 188423) (lf 188423)) (node (lf 9002857885867424759956) (lf 138001460477974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711999717) (lf 882796792738512934) (lf 16711999717) (lf 16711999717)) (lf 85770362912779)) (node (node (lf 14497022112) (lf 1026932871938015296) (lf 14497022112) (lf 14497022112)) (node (lf 4362592305) (lf 792710503452475400) (lf 4362592305) (lf 4362592305)) (lf 2007221) (lf 8633886960198017777692)) (node (node (lf 15235080355) (lf 131949851967560) (lf 15235080355) (lf 15235080355)) (node (lf 14698586323) (lf 738667309669056524) (lf 14698586323) (lf 14698586323)) (lf 3195149) (lf 1080958476085624876)) (node (node (lf 1351106279510458380) (lf 8486529217773582450784) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1558297154224275530) (lf 7010501426313609642016) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443) (lf 8412724202890844700724))) (node (node (node (lf 95118293049477) (lf 1026922976333267002) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986675685277862) (lf 137999044952090) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126029664987136170) (lf 7969849220534656024624) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 1008906378532012043)) (node (node (lf 15944730714125) (lf 1053959967663112256) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 792721498568917000) (lf 125908377247941) (lf 125908377247941)) (lf 16577781943) (lf 1035913683047809052)) (node (node (lf 125906229436549) (lf 9150548947436481200212) (lf 125906229436549) (lf 125906229436549)) (node (lf 117112149942421) (lf 828739301948194828) (lf 117112149942421) (lf 117112149942421)) (lf 3490077) (lf 1026915281496997932)) (node (node (lf 3288719399) (lf 1117019159881777254) (lf 3288719399) (lf 3288719399)) (node (lf 53332690034775) (lf 6789167521225479897124) (lf 53332690034775) (lf 53332690034775)) (lf 3227993) (lf 7896044233139708969014))) (node (node (node (lf 1812111379) (lf 8265123232001670463546) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 137999850127398) (lf 16711622839) (lf 16711622839)) (node (lf 61030076833839) (lf 101160036384824) (lf 61030076833839) (lf 61030076833839)) (lf 131948912115723)) (node (node (lf 103914386137229) (lf 1035953265466703936) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166948361) (lf 882796790993436680) (lf 48933166948361) (lf 48933166948361)) (lf 2007261) (lf 1008892086894460956)) (node (node (lf 2617548809) (lf 1080980467258097748) (lf 2617548809) (lf 2617548809)) (node (lf 103367511432038939215151174) (lf 882786895523250196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325) (lf 8264979113515059462196)) (node (node (lf 91882494649641645491191824) (lf 134701985955848) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7181492323) (lf 7969822192339821985828) (lf 7181492323) (lf 7181492323)) (lf 3539301) (lf 1035927976698970166)))) (node (node (node (node (lf 1409359877) (lf 9150548930943806783542) (lf 1409359877) (lf 1409359877)) (node (lf 1387139475112869924) (lf 1130500272888872972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15369543845) (lf 7231916401692590342182) (lf 15369543845) (lf 15369543845)) (lf 3375481)) (node (node (lf 117110136283269) (lf 119852807815232) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992669) (lf 16844931142) (lf 12684992669) (lf 12684992669)) (lf 2023635) (lf 1080989262411497483)) (node (node (lf 15033704604) (lf 116556688949320) (lf 15033704604) (lf 15033704604)) (node (lf 1062970472097415308) (lf 107756837699592) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3227907) (lf 819749698637578284)) (node (node (lf 102266125508770) (lf 1008926171754922074) (lf 102266125508770) (lf 102266125508770)) (node (lf 136903762043093) (lf 104459913379862) (lf 136903762043093) (lf 136903762043093)) (lf 3522875) (lf 9150503893848021368884))) (node (node (node (lf 4899086345) (lf 8855491097756464660534) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 1130491477735243802) (lf 1499191) (lf 1499191)) (node (lf 16644882660) (lf 972868786359828518) (lf 16644882660) (lf 16644882660)) (lf 1026915279751708683)) (node (node (lf 50031738724379) (lf 112158642372672) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 792714901499052040) (lf 14161584323) (lf 14161584323)) (lf 8121147479) (lf 9150404801462079504412)) (node (node (lf 3557072931) (lf 9150566957436944203852) (lf 3557072931) (lf 3557072931)) (node (lf 14430134467) (lf 747674508923813900) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 9150503889449974857772)) (node (node (lf 97318390292621) (lf 9150666047623862812768) (lf 97318390292621) (lf 97318390292621)) (node (lf 137453719216282) (lf 738678307201253408) (lf 137453719216282) (lf 137453719216282)) (lf 3440973) (lf 9150593965840568942644))) (node (node (node (lf 112161729912964) (lf 1116994970222854202) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953558581) (lf 1130500274499485732) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906726061) (lf 882802290296651824) (lf 15906726061) (lf 15906726061)) (lf 1080966172666970123)) (node (node (lf 1279038238836817932) (lf 1008926169741606976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839618) (lf 792723697592205320) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8120901689) (lf 85770363207708)) (node (node (lf 1026919682161262724) (lf 981901275455766612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9003002018649834406036) (lf 855760899712466956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244321) (lf 1053936879261270060)) (node (node (lf 4228243499) (lf 1117024657439916144) (lf 4228243499) (lf 4228243499)) (node (lf 12913288357932669026334) (lf 765702101572861988) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3473755) (lf 8486340043499488362550))) (node (node (node (lf 12013707411) (lf 981886981804605498) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 138000118366250) (lf 34638576050203) (lf 34638576050203)) (node (lf 1974385) (lf 882809985267433534) (lf 1974385) (lf 1974385)) (lf 1026932871938015243)) (node (node (lf 2214846491) (lf 125352782102592) (lf 2214846491) (lf 2214846491)) (node (lf 1477229061188648968) (lf 828755793682972680) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1126034063100707004) (lf 1035913684658733084)) (node (node (lf 3825606693) (lf 981902374967394390) (lf 3825606693) (lf 3825606693)) (node (lf 135254427492562) (lf 765702099425329174) (lf 135254427492562) (lf 135254427492562)) (lf 3309873) (lf 954862082686713908)) (node (node (lf 16107577516) (lf 138001460477960) (lf 16107577516) (lf 16107577516)) (node (lf 15369789603) (lf 855774093852000292) (lf 15369789603) (lf 15369789603)) (lf 3539303) (lf 100064014368822))))) (node (node (node (node (node (lf 548883) (lf 8633995060882726027318) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 138003205521416) (lf 3959873587) (lf 3959873587)) (node (lf 15772442787) (lf 882795694300626980) (lf 15772442787) (lf 15772442787)) (lf 3539307)) (node (node (lf 12147925139) (lf 1026922978078392378) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559963) (lf 138000521019440) (lf 105016045559963) (lf 105016045559963)) (node (lf 811091) (lf 972881979425620030) (lf 811091) (lf 811091)) (lf 1053958868151468043)) (node (node (lf 6375596059) (lf 1080992560946430016) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519691862294538) (lf 855785088431357960) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1040505) (lf 6715425585324827770924)) (node (node (lf 1333096278577676296) (lf 1008923972731666518) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48934106603593) (lf 972867685371379734) (lf 48934106603593) (lf 48934106603593)) (lf 3506485) (lf 1035926877187342388))) (node (node (node (lf 10000375941) (lf 9150566945342316298294) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 1130488178797658132) (lf 101716973740197) (lf 101716973740197)) (node (lf 13208400242012121219110) (lf 828753595867791398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 12416458901) (lf 131948912115776) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956087) (lf 16845094986) (lf 69823350956087) (lf 69823350956087)) (lf 1859795) (lf 128651317035019)) (node (node (lf 3422871587) (lf 1053965465221333064) (lf 3422871587) (lf 3422871587)) (node (lf 16107962572) (lf 765688905285681164) (lf 16107962572) (lf 16107962572)) (lf 3547567) (lf 954857684640202796)) (node (node (lf 1417261) (lf 9150621008329054142554) (lf 1417261) (lf 1417261)) (node (lf 136904298930389) (lf 7231952423892539605018) (lf 136904298930389) (lf 136904298930389)) (lf 3211591) (lf 8043744285419708792884))) (node (node (node (lf 614411) (lf 1116992771602710582) (lf 614411) (lf 614411)) (node (lf 93696104730989123407855654) (lf 1130504671874973722) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630363545429098570) (lf 7231979454286396899370) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98960341893131)) (node (node (lf 119857237680274) (lf 1080980466318344256) (lf 119857237680274) (lf 119857237680274)) (node (lf 55530505183301) (lf 96760244649992) (lf 55530505183301) (lf 55530505183301)) (lf 7986798679) (lf 9150422815860589019164)) (node (node (lf 55528894341157) (lf 9150621000632472748108) (lf 55528894341157) (lf 55528894341157)) (node (lf 1744981) (lf 765688907433328652) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 981879285223211052)) (node (node (lf 130304007577741) (lf 1053967665586847844) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853149) (lf 972865486348402720) (lf 14832853149) (lf 14832853149)) (lf 3391829) (lf 1053941277307781172))) (node (node (node (lf 2214731789) (lf 9150503897146556252218) (lf 2214731789) (lf 2214731789)) (node (lf 8120639543) (lf 1130496976098770982) (lf 8120639543) (lf 8120639543)) (node (lf 15906676909) (lf 855785088968278072) (lf 15906676909) (lf 15906676909)) (lf 126450682822667)) (node (node (lf 86322065875085) (lf 119855223881792) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839556) (lf 90164919828488) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1121531563521802424) (lf 963856090620674076)) (node (node (lf 127005875298467) (lf 9150611997831264501844) (lf 127005875298467) (lf 127005875298467)) (node (lf 48934106587159) (lf 6493992585651732906004) (lf 48934106587159) (lf 48934106587159)) (lf 3522857) (lf 8043600170231632674868)) (node (node (lf 1450033) (lf 16844505096) (lf 1450033) (lf 1450033)) (node (lf 6510338081) (lf 792723699068698660) (lf 6510338081) (lf 6510338081)) (lf 3318163) (lf 100060390490166)))) (node (node (node (node (lf 1597573) (lf 8486457137089800208438) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 16845225992) (lf 12148170899) (lf 12148170899)) (node (lf 1603336999258325028) (lf 972867685371691044) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 12147990677) (lf 1053944575842664506) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150620029082) (lf 138001460543550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023669) (lf 118753564753990) (lf 2023669) (lf 2023669)) (lf 1053962166686400523)) (node (node (lf 1318945) (lf 131949851967552) (lf 1318945) (lf 1318945)) (node (lf 182524098199564) (lf 972878680487821320) (lf 182524098199564) (lf 182524098199564)) (lf 991345) (lf 8855247897879028072492)) (node (node (lf 90067113590792198824411146) (lf 9150621006130030886998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426882121) (lf 792726996127137814) (lf 66526426882121) (lf 66526426882121)) (lf 3473719) (lf 98964502741044))) (node (node (node (lf 13221666949) (lf 8855446061760190873654) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 137999446966294) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577781927) (lf 7969849215037097885734) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 12349341844) (lf 963882476215304256) (lf 12349341844) (lf 12349341844)) (node (lf 1564858) (lf 16845226078) (lf 1564858) (lf 1564858)) (lf 2040053) (lf 9150359765465805717532)) (node (node (lf 15235063971) (lf 125352782102600) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 7010501415318493364236) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 1026915279751872556)) (node (node (lf 26941055082509) (lf 9150666044325327929434) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867454570708) (lf 6125057710773940551712) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408201) (lf 963869284760207412))) (node (node (node (lf 81000833945388945089052676) (lf 963872580610555962) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642841255) (lf 137999044657178) (lf 105015642841255) (lf 105015642841255)) (node (lf 13355938164155175485482) (lf 7969822198936891752496) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 98964502642699)) (node (node (lf 1286173) (lf 1008923970718318656) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 828746997589819400) (lf 117111747289283) (lf 117111747289283)) (lf 16712130775) (lf 981870486714056732)) (node (node (lf 99517413499013) (lf 8265105231896812109908) (lf 99517413499013) (lf 99517413499013)) (node (lf 1531272257522401300) (lf 7969786150348663422988) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375389) (lf 1008900882987483180)) (node (node (lf 8707709974640019669132) (lf 1053968765098475622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832804045) (lf 7969741127546529169444) (lf 14832804045) (lf 14832804045)) (lf 3539285) (lf 837769591081353270))) (node (node (node (lf 3288604689) (lf 954865384040333370) (lf 3288604689) (lf 3288604689)) (node (lf 8120705081) (lf 1130507971215212582) (lf 8120705081) (lf 8120705081)) (node (lf 69826572574827) (lf 7969876246530466807864) (lf 69826572574827) (lf 69826572574827)) (lf 8456241163)) (node (node (lf 88521223348365) (lf 1080987063388209216) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 792724797103849480) (lf 48933166964805) (lf 48933166964805)) (lf 2056429) (lf 8486511165991677591580)) (node (node (lf 15436529831) (lf 1035944470984310868) (lf 15436529831) (lf 15436529831)) (node (lf 47834326425623) (lf 7231952420594004721684) (lf 47834326425623) (lf 47834326425623)) (lf 3309867) (lf 9150404814656219037748)) (node (node (lf 7583703085) (lf 137999715434504) (lf 7583703085) (lf 7583703085)) (node (lf 1859683) (lf 7010591500505180471332) (lf 1859683) (lf 1859683)) (lf 3424613) (lf 981884780365217846)))) (node (node (node (node (lf 106663500726404) (lf 8265105215404137693238) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824083) (lf 1130493675819008012) (lf 12550824083) (lf 12550824083)) (node (lf 15369789605) (lf 6789167522324991524902) (lf 15369789605) (lf 15369789605)) (lf 3506547)) (node (node (lf 14295670933) (lf 112155286896704) (lf 14295670933) (lf 14295670933)) (node (lf 12685107357) (lf 134703328313412) (lf 12685107357) (lf 12685107357)) (lf 2007219) (lf 1080987063388209163)) (node (node (lf 10625756950164884652048) (lf 1008922871206674504) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15906480325) (lf 104458302767112) (lf 15906480325) (lf 15906480325)) (lf 925761) (lf 8412535047308448284716)) (node (node (lf 129204227498147) (lf 1117010363788755030) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526963769417) (lf 882806686598234134) (lf 66526963769417) (lf 66526963769417)) (lf 3440955) (lf 1080962874132201524))) (node (node (node (lf 319495) (lf 1026920779055136822) (lf 319495) (lf 319495)) (node (lf 9002839869819446395028) (lf 16844931094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16712081639) (lf 972868784883286054) (lf 16712081639) (lf 16712081639)) (lf 810742494416699403)) (node (node (lf 118759605141652) (lf 1035940071326974016) (lf 118759605141652) (lf 118759605141652)) (node (lf 4362592289) (lf 828739301008310280) (lf 4362592289) (lf 4362592289)) (lf 2023543) (lf 6863008536317934354460)) (node (node (lf 15235113123) (lf 136347898544200) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 7969732107153134878732) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 1116987273641459756)) (node (node (lf 1351104630041640972) (lf 1026943868799320160) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558297154224275482) (lf 7231862355198526914592) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211) (lf 8486511179185817124916))) (node (node (node (lf 112711552966797) (lf 1035930175722225722) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 1130500274231050272) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16175177963) (lf 855780693606121520) (lf 16175177963) (lf 16175177963)) (lf 1080963973643681803)) (node (node (lf 18143888187405) (lf 1080981565829988416) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 828750296124751880) (lf 117111747289221) (lf 117111747289221)) (lf 16577650871) (lf 1053928081825726492)) (node (node (lf 810742502000967812) (lf 963886876946251860) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119311307415701) (lf 828739302216630284) (lf 119311307415701) (lf 119311307415701)) (lf 3522845) (lf 9150620983040286703660)) (node (node (lf 4228259887) (lf 9150666053121420951658) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701915) (lf 7010528450110397169700) (lf 69825498701915) (lf 69825498701915)) (lf 3359067) (lf 8043618185729653817398))) (node (node (node (lf 1812127763) (lf 8486484160886587736122) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 137999850258470) (lf 16711622837) (lf 16711622837)) (node (lf 69826438291503) (lf 972878680487936056) (lf 69826438291503) (lf 69826438291503)) (lf 954875276826345483)) (node (node (lf 8117414157133615939732) (lf 1053967664244621376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1477229061188665412) (lf 91264163037192) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1941725) (lf 9150611967044938924060)) (node (node (lf 3825606695) (lf 1117009264277127252) (lf 3825606695) (lf 3825606695)) (node (lf 135254427492562) (lf 882786897133862932) (lf 135254427492562) (lf 135254427492562)) (lf 3506477) (lf 837768495193604148)) (node (node (lf 1450156) (lf 138000520839176) (lf 1450156) (lf 1450156)) (node (lf 15504023779) (lf 828752497698340900) (lf 15504023779) (lf 15504023779)) (lf 3359079) (lf 1053942375476887606)))) (node (node (node (node (lf 2483101701) (lf 963870384271835190) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869908) (lf 1130507969470382092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003074083391570215076) (lf 792724798580326438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 7822230220957683957892) (lf 123151745351744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 851282596235411612) (lf 134704670638150) (lf 851282596235411612) (lf 851282596235411612)) (lf 2023603) (lf 125352782102539)) (node (node (lf 1335331) (lf 1053959967663112264) (lf 1335331) (lf 1335331)) (node (lf 1843405) (lf 107758448312328) (lf 1843405) (lf 1843405)) (lf 3260675) (lf 837764092986343468)) (node (node (lf 128654404575394) (lf 9150612001129799385178) (lf 128654404575394) (lf 128654404575394)) (node (lf 14564384981) (lf 972885277557686294) (lf 14564384981) (lf 14564384981)) (lf 3350935) (lf 918833288486420532))) (node (node (node (lf 9740205138888510980100) (lf 9150639002936354357302) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638441930775) (lf 1130493676758532122) (lf 34638441930775) (lf 34638441930775)) (node (lf 16644964582) (lf 6789194546121779052586) (lf 16644964582) (lf 16644964582)) (lf 1053936877918584843)) (node (node (lf 85232590957989897477251082) (lf 963886874261880896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 828743699054886920) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 819740902544556060)) (node (node (lf 3557138469) (lf 981896877409255500) (lf 3557138469) (lf 3557138469)) (node (lf 14430134419) (lf 7969741114352389636108) (lf 14430134419) (lf 14430134419)) (lf 3293455) (lf 8855392013067104190508)) (node (node (lf 103915460059301) (lf 1080987064327864416) (lf 103915460059301) (lf 103915460059301)) (node (lf 1126020867820241050) (lf 6494001599448057430048) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3457357) (lf 1008905281033994292))) (node (node (node (lf 112161730035853) (lf 102263037624378) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655861) (lf 1130507971080994852) (lf 3825655861) (lf 3825655861)) (node (lf 16175177957) (lf 972874282441424944) (lf 16175177957) (lf 16175177957)) (lf 102263037575179)) (node (node (lf 88521223397525) (lf 1026940568519524416) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 828752495148040200) (lf 954875284410613892) (lf 954875284410613892)) (lf 1693419988264353848) (lf 85770363273244)) (node (node (lf 1026919682631049348) (lf 8486511196778003169364) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9002984002601856041108) (lf 855760899980902412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277089) (lf 9150666019036560490540)) (node (node (lf 7449468971) (lf 137998104625160) (lf 7449468971) (lf 7449468971)) (node (lf 12913288357932668993566) (lf 7969759141945038684196) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3490139) (lf 8633913996089433210934))) (node (node (node (lf 14161191059) (lf 8486511182484352008250) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 138000118399018) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7584210993) (lf 7969876249829001691198) (lf 7584210993) (lf 7584210993)) (lf 1053954470104891403)) (node (node (lf 2214846487) (lf 1053968763756265536) (lf 2214846487) (lf 2214846487)) (node (lf 50032947060803) (lf 828759092217905160) (lf 50032947060803) (lf 50032947060803)) (lf 8523735135) (lf 9150638988642703196188)) (node (node (lf 3288637449) (lf 8412724221582542372950) (lf 3288637449) (lf 3288637449)) (node (lf 16510550231) (lf 792723697592205334) (lf 16510550231) (lf 16510550231)) (lf 3375413) (lf 963869282075672628)) (node (node (lf 1466419) (lf 134703328296968) (lf 1466419) (lf 1466419)) (node (lf 15772475619) (lf 7969849213937586257956) (lf 15772475619) (lf 15772475619)) (lf 3359083) (lf 1008906378532159542))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150503894947532996662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 16442441736) (lf 12282405043) (lf 12282405043)) (node (lf 1876069) (lf 972867685371658276) (lf 1876069) (lf 1876069)) (lf 3244399)) (node (node (lf 14295408787) (lf 9150620990736868098106) (lf 14295408787) (lf 14295408787)) (node (lf 103916399583387) (lf 138000521216048) (lf 103916399583387) (lf 103916399583387)) (node (lf 811059) (lf 972885277557702724) (lf 811059) (lf 811059)) (lf 1080980466318344203)) (node (node (lf 4228112407) (lf 1117021358502264896) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 882806686598234120) (lf 1679437) (lf 1679437)) (lf 1040497) (lf 810742495222071340)) (node (node (lf 1333096279248764936) (lf 8855464093750886432854) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 66526426882133) (lf 792724797103849494) (lf 66526426882133) (lf 66526426882133)) (lf 3522869) (lf 1053941275965259828))) (node (node (node (lf 11074117765) (lf 981884782781349942) (lf 11074117765) (lf 11074117765)) (node (lf 103915996995733) (lf 1130491477332590612) (lf 103915996995733) (lf 103915996995733)) (node (lf 13208400238163494748198) (lf 7969822193439333613606) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)) (node (node (lf 14563942549) (lf 136347495497792) (lf 14563942549) (lf 14563942549)) (node (lf 69823216705591) (lf 16845226058) (lf 69823216705591) (lf 69823216705591)) (lf 1859763) (lf 131949851967499)) (node (node (lf 11208532131) (lf 1117015860944044104) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 792710503452557324) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 963864884029161516)) (node (node (lf 26941055131685) (lf 1035947769519194202) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272277) (lf 828746998529589274) (lf 15101272277) (lf 15101272277)) (lf 3227975) (lf 8265105214304626065460))) (node (node (node (lf 1155085) (lf 102259413745722) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 1130507970409906202) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630363545429098538) (lf 7010591507102250238000) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026919677798285323)) (node (node (lf 119859250954395) (lf 1117009263874179136) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042054213) (lf 101158828032008) (lf 55531042054213) (lf 55531042054213)) (lf 7986798647) (lf 837755301054070812)) (node (node (lf 99517413499043) (lf 1035940072937799756) (lf 99517413499043) (lf 99517413499043)) (node (lf 1531272257522516036) (lf 7969759128750899150860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326231) (lf 8412724198492798189612)) (node (node (lf 103915460010125) (lf 1080989263351119972) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 3424597) (lf 1080962875072053300))) (node (node (node (lf 3288473613) (lf 918836587021303866) (lf 3288473613) (lf 3288473613)) (node (lf 4362543157) (lf 1130500274633703462) (lf 4362543157) (lf 4362543157)) (node (lf 15906480301) (lf 7969849224932702535736) (lf 15906480301) (lf 15906480301)) (lf 128649974513675)) (node (node (lf 103914386186389) (lf 1026943867054456896) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 972867685371379720) (lf 56630687899719) (lf 56630687899719)) (lf 2056427) (lf 8265123215508996046876)) (node (node (lf 12215181474) (lf 8634112170965712289876) (lf 12215181474) (lf 12215181474)) (node (lf 52232775721031) (lf 7231862348601457147924) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 8264961099116549947444)) (node (node (lf 35737416622125) (lf 137999044263944) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305049) (lf 792723699337134116) (lf 15101305049) (lf 15101305049)) (lf 3514795) (lf 918834384642506806)))) (node (node (node (node (lf 1335443) (lf 8634031089679745056822) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 1130484879725854732) (lf 12550856883) (lf 12550856883)) (node (lf 1603336999258325028) (lf 90166262317092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 14295474325) (lf 9150666026733141884986) (lf 14295474325) (lf 14295474325)) (node (lf 9224218816401005428890) (lf 138001460576318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056437) (lf 1080983764853276683)) (node (node (lf 35736342749213) (lf 136347898544192) (lf 35736342749213) (lf 35736342749213)) (node (lf 1495237412451287052) (lf 101161378447368) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991329) (lf 810742499382820908)) (node (node (lf 90068884478223274941366282) (lf 1035945570495938646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287332425) (lf 96761721258006) (lf 53332287332425) (lf 53332287332425)) (lf 3522871) (lf 954862082686779444))) (node (node (node (lf 13221798021) (lf 1008906380545622070) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 137999849668630) (lf 103915996881045) (lf 103915996881045)) (node (lf 135255434215590) (lf 882796791127900198) (lf 135255434215590) (lf 135255434215590)) (lf 85766202163211)) (node (node (lf 14496825492) (lf 981896874993221696) (lf 14496825492) (lf 14496825492)) (node (lf 1564854) (lf 738667307118723080) (lf 1564854) (lf 1564854)) (lf 2007269) (lf 810733699129049116)) (node (node (lf 11476983971) (lf 126452293746760) (lf 11476983971) (lf 11476983971)) (node (lf 5839151171) (lf 7231862344203410636812) (lf 5839151171) (lf 5839151171)) (lf 3260681) (lf 1035922479140831276)) (node (node (lf 11068262641749675245580) (lf 1080983765792981082) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794139) (lf 6493992592248802672672) (lf 1794139) (lf 1794139)) (lf 3457353) (lf 8265123228703135580212))) (node (node (node (lf 81000834017446539126980612) (lf 981886979388473402) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855785096552530086) (lf 1130522264061280282) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 137454793089250) (lf 828759094768107568) (lf 137454793089250) (lf 137454793089250)) (lf 100059853537291)) (node (node (lf 18143888236565) (lf 1026938369496236096) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 738678302235164680) (lf 125907840311491) (lf 125907840311491)) (lf 16712130743) (lf 1008892084880932892)) (node (node (lf 125906229502117) (lf 8634040113371674230868) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307530437) (lf 7010591487311040937996) (lf 119311307530437) (lf 119311307530437)) (lf 3440925) (lf 8855464070661142249516)) (node (node (lf 8707709976289488437388) (lf 9150666050922397696102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832803997) (lf 747687704405524516) (lf 14832803997) (lf 14832803997)) (lf 3359063) (lf 7527109351664846848054))) (node (node (node (lf 1204243) (lf 9150548933142830039098) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 137999849930790) (lf 12416639157) (lf 12416639157)) (node (lf 69826572574823) (lf 882806688343162936) (lf 69826572574823) (lf 69826572574823)) (lf 112155286896651)) (node (node (lf 103914654638221) (lf 1117015860944044096) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 828753594659684360) (lf 40136939708425) (lf 40136939708425)) (lf 2056413) (lf 8855446047466539712540)) (node (node (lf 3288653861) (lf 8855491114249139077204) (lf 3288653861) (lf 3288653861)) (node (lf 52232641372183) (lf 828743699994705940) (lf 52232641372183) (lf 52232641372183)) (lf 3375405) (lf 819754096684089396)) (node (node (lf 4362477585) (lf 137999849668616) (lf 4362477585) (lf 4362477585)) (node (lf 6913040483) (lf 7231952429390097743908) (lf 6913040483) (lf 6913040483)) (lf 3457381) (lf 1008906378532094006)))) (node (node (node (node (lf 1089541) (lf 8486466144289054965814) (lf 1089541) (lf 1089541)) (node (lf 6863008549520194945170) (lf 1130494775330652172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15906676933) (lf 6789194543922755797030) (lf 15906676933) (lf 15906676933)) (lf 3539315)) (node (node (lf 99516339626117) (lf 116553870278720) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1103500669115629636) (lf 12685058221) (lf 12685058221)) (lf 2056439) (lf 123153758814219)) (node (node (lf 10625756967207516209168) (lf 1053958868151468104) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13758931085) (lf 972881979022753800) (lf 13758931085) (lf 13758931085)) (lf 794689) (lf 8855256905078282829868)) (node (node (lf 129205167038635) (lf 8486511200076538052698) (lf 129205167038635) (lf 129205167038635)) (node (lf 12691900407449987498068) (lf 104458302767126) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3473723) (lf 1116991671688036404))) (node (node (node (lf 581639) (lf 9150620988537844842550) (lf 581639) (lf 581639)) (node (lf 9002857884217955877012) (lf 16845094934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16712081637) (lf 972868784883318822) (lf 16712081637) (lf 16712081637)) (lf 94562295316491)) (node (node (lf 1269787) (lf 1080976068271767616) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 738671705165299720) (lf 4765294659) (lf 4765294659)) (lf 8523817079) (lf 819740898383806492)) (node (node (lf 8338730055520019054755) (lf 9150539935839179931724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916691) (lf 6789149493632830849036) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 94566456229932)) (node (node (lf 1351106279510409228) (lf 1035951068054077536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1558295504352788506) (lf 738678304516898848) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293515) (lf 8634085131775761973300))) (node (node (node (lf 94568470126724) (lf 1053944574500143162) (lf 94568470126724) (lf 94568470126724)) (node (lf 1107989974220161190) (lf 1130494776941264932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906726117) (lf 882802288686039088) (lf 15906726117) (lf 15906726117)) (lf 100064014286859)) (node (node (lf 1279039888305635348) (lf 1117010363385823296) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 747687700647411720) (lf 125907840311429) (lf 125907840311429)) (lf 1117028512710705334) (lf 1080949679992602652)) (node (node (lf 1026919682631049378) (lf 8265123246295321624660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510330671253) (lf 7969822179145682452492) (lf 121510330671253) (lf 121510330671253)) (lf 3178785) (lf 1035922480751755308)) (node (node (lf 7449485359) (lf 1080992561886003306) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701911) (lf 7231889378995314442276) (lf 69825498701911) (lf 69825498701911)) (lf 3391835) (lf 8264979114614571089974))) (node (node (node (lf 5570224147) (lf 8634058113476532584506) (lf 5570224147) (lf 5570224147)) (node (lf 136351858475188) (lf 1130500274902138922) (lf 136351858475188) (lf 136351858475188)) (node (lf 13503521126143666995246) (lf 101161378562104) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 981896874993221643)) (node (node (lf 8117414157133615939724) (lf 1080989262411497536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477220814650114056) (lf 972868784883023880) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1941693) (lf 1026906485403975708)) (node (node (lf 3288653833) (lf 8634058128869695373398) (lf 3288653833) (lf 3288653833)) (node (lf 14497276114) (lf 738678302235164694) (lf 14497276114) (lf 14497276114)) (lf 3522861) (lf 98960878862388)) (node (node (lf 16107577516) (lf 134702522892296) (lf 16107577516) (lf 16107577516)) (node (lf 15772459235) (lf 828752498772082724) (lf 15772459235) (lf 15772459235)) (lf 3408231) (lf 1080963973643763766)))) (node (node (node (node (lf 4630585349) (lf 8265123229802647207990) (lf 4630585349) (lf 4630585349)) (node (lf 11363446580124630417428) (lf 137998105133068) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1892455) (lf 7969786164642314584102) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 125351037042752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 16442441798) (lf 1564735) (lf 1564735)) (lf 2056419) (lf 126452293746699)) (node (node (lf 2617548835) (lf 1117010363385823304) (lf 2617548835) (lf 2617548835)) (node (lf 1974477) (lf 118753161953288) (lf 1974477) (lf 1974477)) (lf 3285391) (lf 9150422824656682041388)) (node (node (lf 128655344107691) (lf 1026940570264436826) (lf 128655344107691) (lf 128655344107691)) (node (lf 136904298930391) (lf 118753161953302) (lf 136904298930391) (lf 136904298930391)) (lf 3547567) (lf 8265096207105371308084))) (node (node (node (lf 106507) (lf 1053942376819408950) (lf 106507) (lf 106507)) (node (lf 31339772698647) (lf 1130494776270176282) (lf 31339772698647) (lf 31339772698647)) (node (lf 16644964580) (lf 7010555475006696325162) (lf 16644964580) (lf 16644964580)) (lf 1080958476085461003)) (node (node (lf 85232590957989897410068490) (lf 981901273039798336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 124258908405955) (lf 855765297221763080) (lf 124258908405955) (lf 124258908405955)) (lf 8523800679) (lf 837755296893321244)) (node (node (lf 6778363941) (lf 1008918475173527628) (lf 6778363941) (lf 6778363941)) (node (lf 14698569923) (lf 747674510265991180) (lf 14698569923) (lf 14698569923)) (lf 3162391) (lf 8855401020266358947884)) (node (node (lf 95119232770189) (lf 1117015861346893920) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305051) (lf 6789149504627947126816) (lf 15101305051) (lf 15101305051)) (lf 3490125) (lf 1026919679543509044))) (node (node (node (lf 918828892453707908) (lf 981886979388538938) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 66524279136309) (lf 137999715713060) (lf 66524279136309) (lf 66524279136309)) (node (lf 16175177933) (lf 96763332050992) (lf 16175177933) (lf 16175177933)) (lf 116553870213131)) (node (node (lf 88521223397517) (lf 1035947767908483136) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878448541828) (lf 855774093314916360) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712130777) (lf 9150503880653881835548)) (node (node (lf 1368103) (lf 8634085149367948017748) (lf 1368103) (lf 1368103)) (node (lf 9003002017000365523092) (lf 76972122783756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943) (lf 1080958477025542188)) (node (node (lf 4228243495) (lf 134700106678280) (lf 4228243495) (lf 4228243495)) (node (lf 12913288357382577635358) (lf 6789194542823244169252) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3539291) (lf 8855274924974350483510))) (node (node (node (lf 14161240211) (lf 9150593969139103825978) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 138000118562858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1974509) (lf 972881979022819390) (lf 1974509) (lf 1974509)) (lf 1080976068271767563)) (node (node (lf 6375612447) (lf 1080990361923141696) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 882802288551657480) (lf 58829979623499) (lf 58829979623499)) (lf 8523735103) (lf 9150666010240467468316)) (node (node (lf 3825508361) (lf 8634085150467459645526) (lf 3825508361) (lf 3825508361)) (node (lf 16510542034) (lf 828752495148040214) (lf 16510542034) (lf 16510542034)) (lf 3391797) (lf 981883680853590068)) (node (node (lf 3691421747) (lf 16442245128) (lf 3691421747) (lf 3691421747)) (node (lf 15504007363) (lf 882795691616272420) (lf 15504007363) (lf 15504007363)) (lf 3441003) (lf 1116992771199664182))))) (node (node (node (node (node (lf 1204357) (lf 918834387998048310) (lf 1204357) (lf 1204357)) (node (lf 12550840499) (lf 16845094920) (lf 12550840499) (lf 12550840499)) (node (lf 195719848542276) (lf 90166262284324) (lf 195719848542276) (lf 195719848542276)) (lf 3285391)) (node (node (lf 99516339626131) (lf 1035930177333149754) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 138000521347120) (lf 105015911211163) (lf 105015911211163)) (node (lf 679987) (lf 972885277960503364) (lf 679987) (lf 679987)) (lf 116556688949259)) (node (node (lf 6375596055) (lf 128651317035072) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 101159767834632) (lf 42336231399437) (lf 42336231399437)) (lf 1040481) (lf 810742495758942252)) (node (node (lf 1400875) (lf 9150611998930776129622) (lf 1400875) (lf 1400875)) (node (lf 53332287348809) (lf 828753594659684374) (lf 53332287348809) (lf 53332287348809)) (lf 3359031) (lf 1080962874132135988))) (node (node (node (lf 13221601413) (lf 8412724203990356328502) (lf 13221601413) (lf 13221601413)) (node (lf 103916265447589) (lf 137998642298900) (lf 103916265447589) (lf 103916265447589)) (node (lf 13208400242012120989734) (lf 828753597209968678) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847)) (node (node (lf 14564139157) (lf 8456306752) (lf 14564139157) (lf 14564139157)) (node (lf 69823216672799) (lf 134704670687320) (lf 69823216672799) (lf 69823216672799)) (lf 1728691) (lf 136347898544139)) (node (node (lf 11476967587) (lf 123153758814280) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 693631313395269644) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 981879282807078956)) (node (node (lf 26941055131661) (lf 8855491117547673960538) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885013) (lf 828747000140202010) (lf 16711885013) (lf 16711885013)) (lf 3260743) (lf 8855401024664405458996))) (node (node (node (lf 42334217805837) (lf 918836583665762362) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 1130511268944838682) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1630363545428901930) (lf 7231952435987167510576) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1053941275965161483)) (node (node (lf 981886983818403986) (lf 116556688949312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042086981) (lf 104457765568520) (lf 55531042086981) (lf 55531042086981)) (lf 7986667575) (lf 85766739329052)) (node (node (lf 125905692565667) (lf 9150639015030982262860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522515988) (lf 7010555458514021908492) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195163) (lf 8855446056262632734764)) (node (node (lf 130303739076749) (lf 1117018060370149476) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101305037) (lf 6789149506826970382372) (lf 15101305037) (lf 15101305037)) (lf 3473749) (lf 1116991672091082804))) (node (node (node (lf 2214731785) (lf 8265096210403906191418) (lf 2214731785) (lf 2214731785)) (node (lf 66524816023605) (lf 1103483074916057126) (lf 66524816023605) (lf 66524816023605)) (node (lf 8855504637150434525356) (lf 882806686732550200) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 131948912050187)) (node (node (lf 121506572230805) (lf 1035951066443415616) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664485213765386246) (lf 90166262005768) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056411) (lf 9150566931048665137180)) (node (node (lf 15436406946) (lf 8855473099850629562452) (lf 15436406946) (lf 15436406946)) (node (lf 52232775720983) (lf 6494001592850987663380) (lf 52232775720983) (lf 52232775720983)) (lf 3244331) (lf 8412535051706494795828)) (node (node (lf 4362477615) (lf 134700912082952) (lf 4362477615) (lf 4362477615)) (node (lf 15101272225) (lf 7969786163542802956324) (lf 15101272225) (lf 15101272225)) (lf 3375461) (lf 954863182198341686)))) (node (node (node (node (lf 1597587) (lf 9150539923744552026166) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 1130488178260787212) (lf 12282388643) (lf 12282388643)) (node (lf 195719848296484) (lf 972867685774458916) (lf 195719848296484) (lf 195719848296484)) (lf 3391859)) (node (node (lf 12147925125) (lf 1080966173606936634) (lf 12147925125) (lf 12147925125)) (node (lf 12685107381) (lf 138001460740158) (lf 12685107381) (lf 12685107381)) (lf 2007267) (lf 119855223881739)) (node (node (lf 53330676293661) (lf 112158642372680) (lf 53330676293661) (lf 53330676293661)) (node (lf 182524098150412) (lf 101162452189192) (lf 182524098150412) (lf 182524098150412)) (lf 991297) (lf 6863008545114027376684)) (node (node (lf 90068884532267569981440010) (lf 9150639020528540401750) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526963769429) (lf 972874282441244694) (lf 66526963769429) (lf 66526963769429)) (lf 3359035) (lf 981883680853655604))) (node (node (node (lf 73735) (lf 8634103147273783115830) (lf 73735) (lf 73735)) (node (lf 9002857885867424759972) (lf 138000118136854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16175128805) (lf 7969876236634862157862) (lf 16175128805) (lf 16175128805)) (lf 1080949679992307723)) (node (node (lf 14497022100) (lf 1008918473160097856) (lf 14497022100) (lf 14497022100)) (node (lf 35738356162593) (lf 765688905285599240) (lf 35738356162593) (lf 35738356162593)) (lf 2007253) (lf 8264952078723155656732)) (node (node (lf 12013854883) (lf 128651317035080) (lf 12013854883) (lf 12013854883)) (node (lf 14430150867) (lf 738667309400621068) (lf 14430150867) (lf 14430150867)) (lf 3178765) (lf 1053936877918748716)) (node (node (lf 1351106279510458404) (lf 1117012562812010586) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232909840411) (lf 6789140497428692369440) (lf 52232909840411) (lf 52232909840411)) (lf 3490121) (lf 981883683269722164))) (node (node (node (lf 81000834017453136398098442) (lf 1008908577555349562) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1107989974287311026) (lf 137999044821018) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 137454793089194) (lf 828759095841849392) (lf 137454793089194) (lf 137454793089194)) (lf 954863182198259723)) (node (node (lf 18143888236557) (lf 1035945568885194816) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 747685501624123400) (lf 125908377182403) (lf 125908377182403)) (lf 16577781975) (lf 1026906483658850332)) (node (node (lf 125905692565637) (lf 8855401042256591503444) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330785941) (lf 7231952416195958210572) (lf 121510330785941) (lf 121510330785941)) (lf 3473693) (lf 9150611975841031946284)) (node (node (lf 3288719403) (lf 1080990362862747750) (lf 3288719403) (lf 3288719403)) (node (lf 14832738461) (lf 747687705479266340) (lf 14832738461) (lf 14832738461)) (lf 3178841) (lf 7822257256844736544822))) (node (node (node (lf 1543675923) (lf 963872583295090746) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 137999849963558) (lf 136901614297269) (lf 136901614297269)) (node (lf 69826438324327) (lf 882806689416904760) (lf 69826438324327) (lf 69826438324327)) (lf 128649974579211)) (node (node (lf 121506840682637) (lf 123153758814272) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 855775192826560520) (lf 48933166964745) (lf 48933166964745)) (lf 2056381) (lf 9150593952646429409308)) (node (node (lf 3825524773) (lf 1053958869493825620) (lf 3825524773) (lf 3825524773)) (node (lf 65426780905495) (lf 855765297758978068) (lf 65426780905495) (lf 65426780905495)) (lf 3440941) (lf 837768491032854580)) (node (node (lf 7583834161) (lf 138000118136840) (lf 7583834161) (lf 7583834161)) (node (lf 7181475939) (lf 828752496087728164) (lf 7181475939) (lf 7181475939)) (lf 3506533) (lf 1026920777310011446)))) (node (node (node (node (lf 872488965) (lf 8634040096878999814198) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1130496974353940492) (lf 1482805) (lf 1482805)) (node (lf 15906676901) (lf 7010555472807673069606) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 117110136348821) (lf 117653516124224) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 134703328510020) (lf 12685058205) (lf 12685058205)) (lf 2023651) (lf 1053967664244621323)) (node (node (lf 15100813469) (lf 1117009263874179144) (lf 15100813469) (lf 15100813469)) (node (lf 15906480269) (lf 104459913379848) (lf 15906480269) (lf 15906480269)) (lf 3195139) (lf 9150404810258172526636)) (node (node (lf 129205167022243) (lf 9150593986731289870426) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709622509781) (lf 972881979022753814) (lf 123709622509781) (lf 123709622509781)) (lf 3506491) (lf 98964502806580))) (node (node (node (lf 4899020805) (lf 1035927978309894198) (lf 4899020805) (lf 4899020805)) (node (lf 9002857885867424645268) (lf 16845226006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16108011748) (lf 972868785286086694) (lf 16108011748) (lf 16108011748)) (lf 918828887084204043)) (node (node (lf 50029725442067) (lf 1117004865827602496) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 747678904554258440) (lf 5033746499) (lf 5033746499)) (lf 8121147495) (lf 8264961085922410414108)) (node (node (lf 1351717) (lf 9150548943038434689100) (lf 1351717) (lf 1351717)) (node (lf 14698602707) (lf 7010510422517748121612) (lf 14698602707) (lf 14698602707)) (lf 3244303) (lf 94566456295468)) (node (node (lf 97318390292645) (lf 1053965466563592288) (lf 97318390292645) (lf 97318390292645)) (node (lf 137453719216338) (lf 7969732118148251156512) (lf 137453719216338) (lf 137453719216338)) (lf 3391821) (lf 8855446060660679245876))) (node (node (node (lf 112160656171140) (lf 1080966172667019322) (lf 112160656171140) (lf 112160656171140)) (node (lf 1515577) (lf 1130496975964553252) (lf 1515577) (lf 1515577)) (node (lf 15906726093) (lf 7969876242132420296752) (lf 15906726093) (lf 15906726093)) (lf 102258876825611)) (node (node (lf 1279039888305635340) (lf 117656200593472) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182341) (lf 765702099425329160) (lf 125908377182341) (lf 125908377182341)) (lf 2039929) (lf 1116978477548437532)) (node (node (lf 1026915284114751620) (lf 9150566961834990714964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834406084) (lf 7231979437793722482700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211553) (lf 9150638997438796218412)) (node (node (lf 3154468903) (lf 1117021358905032810) (lf 3154468903) (lf 3154468903)) (node (lf 69825364451415) (lf 765702101304426532) (lf 69825364451415) (lf 69825364451415)) (lf 3440987) (lf 8412553067204515938358))) (node (node (node (lf 10403094675) (lf 9150566947541339553850) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1130507971483648042) (lf 1531963) (lf 1531963)) (node (lf 13503584177088541540398) (lf 101162452303928) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 1008918473160097803)) (node (node (lf 8117414157133615890572) (lf 1117018059967332416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101460469257547055112) (lf 792726996127137800) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1810621) (lf 9150620974244193681436)) (node (node (lf 3825524745) (lf 9150566962934502342742) (lf 3825524745) (lf 3825524745)) (node (lf 135254427492562) (lf 747687700647411734) (lf 135254427492562) (lf 135254427492562)) (lf 3178801) (lf 918833285130879028)) (node (node (lf 1966257) (lf 138001057775624) (lf 1966257) (lf 1966257)) (node (lf 15369789635) (lf 7231979450987862016036) (lf 15369789635) (lf 15369789635)) (lf 3457383) (lf 1116992771199598646)))) (node (node (node (node (lf 1409392645) (lf 8486484158687564480566) (lf 1409392645) (lf 1409392645)) (node (lf 1387137825643986964) (lf 137998105296908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 61029808136231) (lf 7231952430489609371686) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 10256777031044682629126) (lf 126450682888256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 16845094982) (lf 35738356244535) (lf 35738356244535)) (lf 2056403) (lf 1080992560946429963)) (node (node (lf 2885984291) (lf 117656200593480) (lf 2885984291) (lf 2885984291)) (node (lf 1974497) (lf 118753564753928) (lf 1974497) (lf 1974497)) (lf 3318163) (lf 837764097147093036)) (node (node (lf 1053944578930204834) (lf 8634112174264247173210) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15101272279) (lf 6789140494130157486106) (lf 15101272279) (lf 15101272279)) (lf 3195205) (lf 9150539922645040398388))) (node (node (node (lf 221195) (lf 9150666024534118629430) (lf 221195) (lf 221195)) (node (lf 30239992635415) (lf 1130496975293464602) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925227) (lf 792726997603581994) (lf 1925227) (lf 1925227)) (lf 94566456066059)) (node (node (lf 120409073885339) (lf 1008922871206674496) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 90162369576968) (lf 1613893) (lf 1613893)) (lf 8523800663) (lf 8264979100320919928860)) (node (node (lf 3557072901) (lf 9150611993433217990732) (lf 3557072901) (lf 3557072901)) (node (lf 14698569875) (lf 7231889365801174908940) (lf 14698569875) (lf 14698569875)) (lf 3211543) (lf 963864886713696300)) (node (node (lf 130303739125925) (lf 1035953267077333092) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832853205) (lf 7231952427191074488352) (lf 14832853205) (lf 14832853205)) (lf 3539277) (lf 1035926878798266420))) (node (node (node (lf 9961448981879765155846) (lf 1053944574500208698) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 4362543159) (lf 137999715745828) (lf 4362543159) (lf 4362543159)) (node (lf 16175177901) (lf 972874282844225584) (lf 16175177901) (lf 16175177901)) (lf 117653516058631)) (node (node (lf 103914654638235) (lf 1080983764853276736) (lf 103914654638235) (lf 103914654638235)) (node (lf 1026937276495052932) (lf 882795691481792520) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130745) (lf 8265096193911231774748)) (node (node (lf 6912663591) (lf 9150593983432754987092) (lf 6912663591) (lf 6912663591)) (node (lf 9003002018649834291348) (lf 882786895388655636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408169) (lf 1116987274044571692)) (node (node (lf 7449468967) (lf 137998641561608) (lf 7449468967) (lf 7449468967)) (node (lf 1843297) (lf 7010555471708161441828) (lf 1843297) (lf 1843297)) (lf 3162463) (lf 9150422830154240180278))) (node (node (node (lf 1220629) (lf 1008908579568877626) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 138000118693930) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16175177905) (lf 104459913445438) (lf 16175177905) (lf 16175177905)) (lf 1117004865827602443)) (node (node (lf 2080595991) (lf 1117019159478976576) (lf 2080595991) (lf 2080595991)) (node (lf 12175256454401242972170) (lf 96761721257992) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 8523604031) (lf 1080949680932519964)) (node (node (lf 3825606665) (lf 8855446079352376918102) (lf 3825606665) (lf 3825606665)) (node (lf 1777753) (lf 882795691481792534) (lf 1777753) (lf 1777753)) (lf 3424565) (lf 1008905279020466228)) (node (node (lf 3959857203) (lf 16844931080) (lf 3959857203) (lf 3959857203)) (node (lf 15504007331) (lf 882795691884707876) (lf 15504007331) (lf 15504007331)) (lf 3457387) (lf 100064014434358))))))
set_option maxRecDepth 524288 in
private def p20951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c2508495136e03342a1858e819b03342c784ef091a139c25084e509d214f406280db053a1f0c118826f1a250a76066853d19c21394274888b09da163c2508495042e15dc3ac89b703fe13bc250849509d6095c6818219053a160412a860b02ba33942b081c903c606022bbccd1000e003467081a302b6054c50981f314b113b606684ef091a139c25084e509d204dc276853d018a334467080db001a08d435887c302761d62276c503026e0334277848d09ce128427284e909da03146688ce101b6003411a857702761ac43ac85090e5d1ac627784eb09ca13a42c8c1a1039515de27285698f8614243c244ed8a7a163c06684ed0a8709c42728509120914f62c780cd09da09c42728d1289db283405541d78c521642066c1f11482033451181d7014633ba0ebc9e50b1e033451181f103ae28e452084e502fe05d45218a3d014e09245148a4509da0abc46841d7948208e41b08a29145600c4050853d0c4a149c4f2817f02f605d45218a3b147a029c1368029024a29340ac81d70832007452344ed949a0d9c52740cd8b1e08e403f89c3019a02a451489e5149a00c400c8cdd148a041452b853d0c4a149c0eb8a4103e312040fb41d780d200ec1778a48819b28ac0f88a4109de13b403f80f31386163c1388577019a296c51d823903ae29146908a2919ca07cc0188a57147e33ac0d1854303b2047c303856883af07c452084ef09da01fc07989c30b1e09c42bb80cd14b628ec11c8249147a28a40f98033023a295c0d181b90a8628fc675860703ae15a62b4818c8aef1394369850f0df507c627784ed00fe03cc51c858f138609b412b84e509d207c435886d30d820abc6818a4502da092451e41f180fe033451c806b0b1e270c136823909ca28a451589e50062295c0bd81750a7a28ec51e8625004a09240928577148a054c0e982af034607c4544c505120d270e4e1858e94b7070467f49c3894212544dbccdd049d215651e81751481208651a8501146d205e2c087b58c1615822c7c58f1a32348a290c5210b91163e27284e90b1e329428488548b1f13942c787f30b1e13942748203102e208409b82a90f6a095c4db8d0b0f0926de3da84e504e634523daca4509de123427384a109d22a243da89b704612086277848d0942208411a84e709d20aa452289b78106022c0634821902e163c27284e90f6a0aa43c28a8914b609d40a088f3086a141448147b5891a1254272825704c6096c3e084e30752141c3da45d58c52175240bc58f09ca241a2c7c4e509d20aa440b8a891042080c13e858f0c5615ec28789b704e614243e182190282270c21a8d1a936f139428489d6907b14544db482189ca347240bc4e905521234273849509ca095c135825f107620f441084e30742205c1eb8a8e8a7714ec02f45c38c52170a692c1ff0435347e0ff827c9a3313942748d1f1a323292691c4e509d2347c42a4d21947a2914250849509ca13a4514825504821f6c68fc4e51a3e0a7c15289069a3f139441e82a10fe53476284883c9a37144c4ea4d1985461f6a68bc1ff0431345628189049a27241c52ac50f13ad289610182a504f9284651f84411495283e0bd8a54941b01dc66840cd9422289450680cd141d289606980cf144528465128a3901a22842681c1ff1a1528ae6818a2901f228aa52bc09d00e601bc5114a178a72017a509ca571426285a688c09d145d343e034806513b5295e0d581a714ad14ae30b852a9a1b032c0884d0b843232f413e4d098c56163a683c06b00d227a2682c9050a06241a681c0fb01fe28e2509c1a5142515f62be82188a63189c2984d018812336e2448cdb0bcd33fe012805499fb14cc312852e99f714dc02f45a58c2e169267cc11b034133de15b836d05d133d600681a094a73384529451d8062147228fc51f00bd33ce2bc805e8a3b147402f4cf18c2e15022bcc5410c2e14da28ec51d0a71147e29d81f10a3e15e2677ca4302fe2792676c0ff020628d2675c03f008228fa674c6250a79339e124816499cb13a4272812d0341338e27482490551147628e85430139338606e8cde8b4318942d04cdf89d2139c06241f5890207d266ec4e90555336e315860c82b713a4272819c82ab0554004815a99b304940b24cd7824a059a66ac75f19a714243994cd189d2139c064458d89d20aa2291c5230b1932f665e858e999f12bc1cc84e2825f04bc09884a88a4314843104ccd81720352665c07f01593326314857c998f12c41028230998b04a4009474d83de1d32661c293011633022c3c62b0b0d3306255820704e608c265fc4af065e0e6c1e6808d06b132f6315857a99770ca41a34cb983fa057c12146118c2212222e2c61d0b89174e2e9862b0a9532de3a885090e55149629285d30761176e2ed85e50b2d32d62e085cd8c56174a1b8c3710b8218ac2e6454d8a9a15fe30e857e99671304151824299630e0c657c327068932b6003800f05b50a36274828c9957169c654c6070a8504ae1478207045d04a6094812b0951177e31285de994f1ccc1488858994b1394274888a994710f421b84c909c53286041814500250dee1bd849906e905260a881490025327e1e7829909f132761e784f8993704b40cc4c998c3617a631485e8992f0f1c27c4c9585fa0ed2649c333066a004a648c203053e09ea647c15f04be0602646c2e505e5) (ReplayFast.packedGroup 6 0xc40218cdf019604442ad8607142d017e00089f9000227fc03881f100860484066800109ce13a44f689f31a0e278c4f48241020a0abc02f85330a6e189430b85550a8202744ef80771a1a031a04ec06f013903360188033145901c603880cc8343266428488d8817704940ab4071800227e400089ff00e233940008a0b09fa27ba038c0cd00e202ea0c5c85712160a943fa4071800227fc0008071140d058628386d880e30ebc0384103873e0fa2066c00113c902ee00089f8816f142c4d6406d8d660a8c35e400199ba01b4546800100da033405b8a6b19ca29dc2208a12816f07c450c806d80da2a6405b806d000203346728aa1088229e2036c1f10002033405b8ce5020609540c581d90206139c27480c900da0004066802f0176010c02f85370c2e15040b081a1088225d404f41a1805e1f4c53e416182c228da05dc02f14f628cc551804106da16a205bc0b703e21b040ed84e709d20324036800d04aa139427481a101750956033806914a628320edc00110a9063e2cd86d314e9040e000875881770004066802f0176010402f85370c2e15040c7844114de040c519418f805e28dc0818a72817700bc05d8a63145e010c120805f0af234420c5c105146e28cc0b0c441145d040e120809c8203168429340bb8002139c27284e9149629ec67a80c8816f04140848a348003337405b80010176208454540bb81760006000806902022a0454381031509040605b800100c21f0c0808ce5136e1572080c00100c2150c08085168207140400080b709ce00e44904101816e139c24e849509ca10b414e841f133e2694235848103b502ee13c8001016e139c274803910b901c6250849504aa14e2000ccdd016e063c672855d05f6040c01f802f020205840c78ce50da6017c29a86270b6602dc1ec82fb020600fc017810102c2063c67286d300be14d431385b30aca151c05b8279017a02ec001800100e2032c0c581a3034e069427484e7016e09e443c803f07ba163c2808055144e00a453042fb831e339405b82fb0ab914e62be86b085f7063c6728a77020600fc017810102c21b4c02f85390c0e178429a86270a8e02dc05a8576831f040417d887304f2063a439c495093a10b40b080b709ce1394274887510f221cc2378a1085f704044d082fb14c526860ba8100831f05d4535410199ba058454181611502040401f802f150e078402f85350c4e16cc05b89a119ca29d40c783dc934f183c2fa49a1892a127421684e7150229945438a850a02107c4d241db89ce13944d689a708de26820c7ca8103b62a1a0b0cced09d20aac0c7816119ca02dc2aeca7915422a2c54f81db89ce13a413c850110f1063e66e816119ca00fc017818f03b6017c29a86270b66058467283dc831f058467280b7007e00bc0ed805f0a6a189c2d9818f14ee0f6650983031519063e01f802f00be02dc27384e9141e14e430385e1016e139c1ec818e87bb02dc01f8aab14fa2a8c181c2b70605040e0808103151d058627482ab02c229ac05b84e7093a12542728a8b085a284c20f899f134a11ac24089a082c31b0414e8101007e00bc02f85390c0e178405b84e7093a1254216816114e229cc28083dd134a0b944904161820200fc017805f0a6e185c2ae80b709ce13942748a15083e21cc4d28279054a140453e8cf902c1285605b84e709d22aac0c78a0f84f213fc43c485f8c4e16ca1eec50107b90a7605b84e709d22a7c5368aa10a0221e413c8a79053a05c452e454394c6150c50a47c39436150c53b45a980be15e404f451794fe150c51042fb89ca13a40d08127141d063e53f8ce514e605c42d4412183a6077453240b78f862aac55180b700d201845428a1f19ba2a3c2a18a7d088209e427284e90072217a05bc7c3154602dc66e8a8e816f1f0c55580b719ca13f453e40b78f862aac01f8101005e078402f85350c4e159453880b714fa110413c8121031d02de3e18a71155600fc080802f03c2017c05b8175150902de29a86270a2e14cc312852f0f8600fc01784e509d2150c0ce81a1143e068c08d80171386012417d80b7000928660ba8a80942733745484a1194e605d454349c3802e01323e1c3af142229ec27489c3153209e43e14a11875e13942748ce5034229bc093817114bd283603480611431270e1558a8c92eb2aac1b68a369043127c24a837d09ce13945478a3115220db44108974936f127c24a837d09ce29dc5178a7d14fe0db428089788f872a9455185010f850f6628083d91117145447144fd84f2139427484fc83b707640ed482188822a320edca7703b62a423e9c36d013d15de67584e709d215dc43c80bd00e620822bbc57704f228bc53e850106da0f723e1c49f092a0df427384e910f221bc1d7836d14651d660668a1114a1163e50e8a21075e0c0e220830283b307642c744fd888213f4445472f8a66017a369c59b03a629da360c6c103be078453546c194e60774548460f8c52183c244457d89ce13a42be829f054621e2358c4e709d21fac47182a5109916a653f829d14c1166e0ec81cf1501163e0f08a7e8afb139c274882505421f4a2a4ccf10a9115ae2f1856a8aef15dc528429d824e0a722bbc27914fd15862cd85a88a87139427481b9033914f667e805e853b139427481b7033d03360668503053913b6314857c891b334403b80f6853b)) (q (ReplayFast.packedGroup 6 0x15261e4829919c902f62a480bc9a3b009c02a4d198922122c1be4d1586520d12689c37d075534461f284f89a1f03ec03585a89a1b0d042544d0b820e0db404f4d0789460f62290c52109b5340e06980630095332e1bf8cca9a03128c17d4b6182ea05ec5b04b6382e22d8a67ec189192133e608580aa99eb33d458382f118cd33d617782eb16091486290834484ab095427c4cf3828633be1108ced948e103a675c17117c5339622f84f899c305b457f4cdd89b6113430c4cd18b021ed40c143f3887a10ec1f9835e848309040b8817b09023072120cbcb02ea12045f341dd87962152050c24103ba028250dc0ff1435333e0a08d169983050c2074a9985262a62652c3ed080d328623184f8993b1334637c27105112f7e1b48b76968f2f240bd8c1a955705b40b88b00954b1a744f74aa383fa05041f689ef098a336a550c32f06f12a7e266828893ef0a644fb4a99878602fc0794a91851e13e2547c1b703e52a360ba817117b92a2e231814d10f208ba543c17518912a1615a82eb05cd2a0e1e68356950304bc0b245ed852632721e0c3c10bd929fe07289a094fb14e42ec4a7b8a3215ea311c55b0c46136a2e9c5d301ad29e619982dc94ef0b1453ac3ef080d27fe13689fe94e70b0c2034a71858a21ca537c5430bdd29b61058089046929ae1d2887494cb009c02e4a6398de2c3c1768c7694c32bb460f82ed1841297e6098c23088230a252ec3ef08121a7634e85f094b70e9c1444a59857e0d6a52bc13d081d294e1ce8a2694a30ea41444a4f858e113e2278a4d8a8e0d12514ca290b0529262048a478a361602522c1fd0435290e1e2839710a9290623b84fd0a7528fe0d481a5168d28f659581a717bd28ee1f7840894730fbc0c482fd089128de1a38a35843628ce2ad85ca946314e42ca4a2f8a36101a516c13d13dd28ae0eb85889453151c1a34a2789960a22511c4cb07420a22510c12d02cd287e0138058943b016414c8056943701cc2d44a0f8a16283a50cc50b0a0624c250aca11142a14142848908942b2764289890c942725cc28488c49423142c2818a0f8a1e242a506c3370d61282e1f7840c8b6f00b42db42ff875e0bfa2d4c0310b51281e016801294070ff426884a8823f073c08f81a50319028607d8cf3014127fe1028297046127e6266826f051127de1e7805301ed27ce139823093df0fb420449ed864e0e041a349eb8a2e179a4f4c3ed1a0127961d489e387920fa24efc27313b7022c11849c3878a13e24dbc3c506ad269e19b83ba934301dc060499f86620d5a4bac3a310e90b8e22984f885b30b6400582e28d3b156c10c46638d3a14243314879894a0d7a43ac3bf06620d62439c5c30bd2101c241834484ff0a8413f485d829a08d242ac32f06b1208610282328fa714642b647c385a20d7a3acc4d3049d1cbe23584468da70fd414e46c187861ac2359c4d307360dda358c0bf077518ae1fc83f7002518a619883b68c4f0a4427c4625811a0d6230ec08101b1185e2aa81b28c2b06541ec461383fe0a02308c043007a0c2a306c04300821822305c03f007a043c06b460987de1122303c329076917fe4d384228bf7009c02b422b845600a40ac45f787f60a722f9c3c901ed17b619b83b68bd7119418c45e5866e178e1de83b68b6705540ab82090461031622a85b280fb0304062807d076d178600b80cf0095063e201818e862f0a5c11741c383860c5a2e8c5d707611726102822e8b7b345c09081ae8b770ad417345578a62155a2dbc1c705bd16ce1fa83d88b63114c1ec45af83fe09ea111c22302b1001604f8ca9000916b623e84f88b3f004416e459d895613e22cdc44d0af50c5e18b80588b3310640aa458f862a01622c6c0ed01de13e20e3c2bb057212a20e2c1c70389094e2c3857a849b093424d82528b0b023c650430380860c0a2bec03d138500ee017803a809b00f4026418d8082063205ec03f0179012601e80488603010c18042e7806a0b9a174c03505d1027e018809e814300c405042ff80860bfa025c03d0095013e01e804e8af3187430845778c3a17aa2bac6290b6d106e30b841a8ae3185c2e845658c4a1cba2b1c6250b6115762ce85988ab716742c245558b3a15d22a9c59d0ac515462ce85528a8f17942e445438bca16f22a0c5e50b5d14f62f285508a73182c2ff45378c1617da29ac60b0b7514ce30585ac8a37182c2f6444d8c56113228cc62b0bf5145e31585f289fb178c30444e38c0e156a244c6270b3d114630a8488889f184c244444d8c1a1222002c51b0009106e28c80048803132c66743dd851e3302119c4b1046508d62588234851713a41454359895e0d621ecc4e508a10ee627383b88777139c1dd43b789ce0eda1afc4ad08350d76257835e86b712bc1ad4357895e0d5a17dc4af06b90abe272844e853b13942264231896208c211bc4b1046d08be258822e851312ac271427989d20a22095c4b1025509560008a0283b700044fb41d9800227b20e9c00113d507160e284f8831f1004009415b836604862c080cd8c1615c204ec58d00bd01c666e805f83e201c4000805f13fe27e40218cdf01b6032c670800113e6278c68789db13be074c0188105003e027429e8048813b00040d181a702b627ba02fc00113f200044ff81f100be33940c78071000227cc68389e313d20414157800113c6) (q (ReplayFast.packedGroup 6 0x136a6bdc07f01b11bbe28a86ee9af304ec3a54d779172011c39a4d75899e12a26a8cd51141535ce1d28a3c9ae300b401482fa9a5f34bc0c04d6f895613a410684cd095129365268a749adb0b1453b8a4d949a17ba6b5c32712ed35a628783851195222e44589989acf05942164d6584b608622f6c4e90bd9358e4998507124935864e3850911ed21ce16388729abf01fc1104d5d8a1e22e2068c0d1061918260c38608946b28d41a54d5b8a1222726acc327089928a61938a289aaf07f4262844c9aab057c1728c1a9aa707f410c4d51948e08826a7c4d104a105866a781610d99353e28485150de13536283889a9a97135c5464d039a061e2a6a4c1fd04b208626a3c1fd04b2050c10c4d45861a29bc53a4d43804a01726a0c4d70cdd1a7612e869d1a4534fe1de859c9a7b135c52a47498ebe141c3a44d3b8f0214243de4d39808e0c3269bc55b043d34d63de85070f61346e16d835e84a7090c1298a449a0b020465eccbd13bf143c4ef4cf78bde17c42ad854719ee087a681c46f0f0533de2438348997b1c0428486d6996b22dc284894897b305044f74b5d858e32ba5adc5150a0e19aa313c4e90c4d2cc659385090a062382593c8e30a1e26ba2edc5db05012a361908a3c8cdf2a34284866e951b231c28789729513141c28887c493732a24289850f0a2a26e2544ca890a1a142c4754a89921214444764a559a0a142452a4a3d947a292e286850f0a0623ba51eca3d0a1228fe28a89bc947b243428388ec941b283450fc50f0c2d28363e385090f1127fe005815892db32f42d74967869225962a385ee922325b42368964871311ac237896686770e241c989108427004c109833b095127961948607196a0d124efc5030db1276e2558a149377258428485151365258647c850711c92536284850f1121247642d8507109d18ce31986470a121eea474c8e9118e141446148e98a12144c4b8483d88d225aa3e9c7b70a1214544b047b7917e141c46345fd91ae144c4c8444b87e211bc22544498af217f422446758f6e144c28a86748f6f1edc283850511d51ede485851111dd1cbe46b86d38a0e232a351c67906421a8632387bb0a121dfa34fc2c519611a5e28985150f6d1a463bf85110f0d1a3634685091a351a3654489028d031a04284883c8d031a04474468b86fe0a22342c25914891a0e1c6838112351a0628389068cff0b5433ec14f06bd19e633c867b8a0a144c3c546798f8a14243c3467790fe14244274675937614244754673821e0352338c387129919be28188c48cdb140c47c46478a2a141c3c5463d8a22141c28a890a8c7701dc04d4639871a0e3c1c0891c8c6f0e341c787948c671e2430bc5030f15184e51f8a3c8c23019c089460382ee2a322ecc11713c916fe01a8cf6817f0f0c05f457f852e276a00fc01f1a0515f614b89de8aef0f0c506451980c215f227fc03f0086292a23dc2071a69111e22a86d28617022c4ff4287850e114c18584550d3218cc28c803d0086010422c84470c790a1e1858633007e010c01e804108f615fc5ae8b43164e17642bb863d0b7e16543008659050e2d6c27f86a48aef00f4021851908c615da2ecc57f007a010c22f845b0c6617640aa8b308bb3116c22f86028aff18cc185847b0afe146418284f3007e010c50f805b00b2008c308863d0b7e16542ec86010cb202fc34683b50c0e0c9417d86848c23146422d830500b2009402180410c22180c5ec4611860a0164004819a817f02fc1dc4603828204ec31c457f8afe146223dc519008600f4020847a8c0300fc020861288f71a7c23d845b0d2e050c0d985730a860c34161866e8b7f00f402080cd027606ca2bfc043007a118c22f85778d3218343008543061a0b0c338447b8d3e117c31d430b8c6611ec18585050d4511ee22a84590c6615dc2df85550a0a11ea2bbc6330c2214622b7c5050a2619aa23dc03d008218fc34d81430365111e0a1856f03650c2e28c830b00860104223860d0e5e18fc231869a888f146418585fd0aee141431f84630d360fbc2bf430b808600f4020847b088e0c2c300447b807a0104301847b0361180e021803d0adf15cc185c5430615146602180410a321154231845b08c219ec33e86370ade1cbc340456f807a010430185550c2d14662b7803d008219e4232845d08ae18e434c86970a32185e0f581b08a33010c020856d0a321cbc34d456f807a01042b786470cda117422b869f0c7a18340a186170c0519b6323803d008219f431b8453028619ec0d987d30c19191e22f84650cf915be2b7867308b2191a2b7c56f007a01040a181b30ada1464306866d08ae19ba339c63708ae19ca2b7c56f0cea116422b86368ceb15bc339864788ca191c33d46738c76191e30683ef0bfa15dc2bfc141081115be01f8043007a01040a181b30ade15b42bf85770b9a1464204840f0c1a120c24282c5076a087c285851100fe191c22b86a10d061a2c4ba86908c8f19d4339867712ea19fa322c3a3051118ce3198d370c9118ce22f863308b6191422986470c1a17f42bb83ef027a102269bc5050c9534d614782789a6704f4698c18313de34be2f4855e9a5b003400381589a5704940b44d29894e0942693c0290135348e1638a0a9a430f141ac44bf898612e425f89d099d7049c0ab4ce587fe004a5a3cb4702ea33aa545c2951515) (ReplayFast.packedGroup 6 0x99448646378c6e09941c74df189f237be1e48a3c8f3f1e7c4624ded914e22e416088c69bd7134c12847d1811608da3c6c2a105461f421c7c38f114a23141c688ec871f1e341c8838f113537a648688a70722231a301cc150c062bea6f3c849054a1f9a3cfc2650f3d379615182a10fbd378e408886b1922231a03dc3c90b3901e603c807b095136666cc87c69bc30f3c2f5496d9a2e0a844b64ddb83fe07f43ea4dd982be32ca447c841053e223a6eac26504d223b23dcc7b904d61dfa6e2c4b7131936de3b082a50edd18e63ca86389a930fd430ac4590c2933766258b0b02ea3092606c4590532139452746398c721dac12f8788949f0f2427c479584d21e52509c3c9022e022c11a80f7004a0162456c8a70716235a451c895071622ea3c7c78f0a121e4e28287308f1f1d7428987348d6333b410c469d87de29ca05fc309017e045c4f183088c130c6c1844577897a262a249c509108502fe18483a5017d119e56d8bc702ea2f72106c61b09b502fe23384d714aa02fc1068207092607ec23383ef0f26143c5088be50d6215dc30483290f1e1c443f2814319b9182639387eb115a050c34e45778efa1d843bb83290976293a05fc46709ae2954233850f0aee119c3c980bf06120a4c19084d70a062cc430488b88f273504233478f87de3032360c1fd1b6d15de50884679baa119c2bb849317ca083410386b1142628343608b3119aa050c6a48757858e32d2360c757128e26a441d8905058e1e3a2bbcdd5142a119e2bb830905260f24274859d08ce124c2d646b1894e1b022bbc49317ca1ac434683090aee124c5f28207093607ec47486790f260ca44514d478a121cda358c6b109262f94346478f9a8e1d8e5198d148d63124c1848be5041a081c24d81fb1bc21ac43b183290f1e228e4518ddb1bb214243ae48a38652050c6a482c51bb21e8e498850911451d8e3b187938f26374c6ed479382861e4c16285d104ae29423c9c9210a122262358c3c9094e1ac23c7c32907de1e3c3d387930ed2131c6e2478f8a2635b43ba476387de1e8c3b1878f064e131c66d8a769bc3124c5f288e89bbf24cc6eec509114935266a48d149bb71c9c39083291ad9375e1e4811707d137566ea8dd7052619bc05f8b3114aa182465a4dd78bb20c226eacdd51bad36e66dc81b49baf0c241908a149bab13a41498309079236fc3468dd509d20a4c18483c91b7e375c1948dd91bb614246b688a29bb735b44984dd98a2614146b688a69baf13a41498309079236fc4744dd589d20a4c18483c91b7e02fc6e7cdcf1ba714246e8c5131359373e4718dcd8a0a237a6e5c2c514ad371e2638dc71a8d2546194832b12a129f653e8c948ba3174410c4ce587fa3392606c4bb1819360e6c180129b1b0afc6c64dc385960bea6d1c02d05ba35e600881569aeb09944704d599ab2179a184c3091479354619c83fd1ae933761638d2312ca3452661c5cd1b2d158e2b1852e98df368c2f34c0d83fa097466e4be588ba17b23a5c4c1098e260a340ca330691166e0a18d8a88ff259469143099b5626ec6d583091b86330c23f85770d02068435081410b360f346a8459b9b521a043e982d9058e0bf40aa8bfe88ff330c6e18309095636ac14984e90b360f3427c8467017e1a046d481a10d420bf40aa8be50a121d2c6bc847e97cb232c477814107ae30322e8ca47141511fe0f4847f17c9166e6618dc306120a4c05f86810fa636a40d0832905fa166c10684cd0c120dfc637459b87de1a840d0859b0a12232c3f683d70ba1166e2cd88ee9a93259450543099b56141c28a8309079a352405f88e311721a0439a82fd19861e2c0a18dcb1aa3100412b8d509b97141c28a87350f16050c471872f07a205546064d4986120f3414984e91a910c2628a85071b861f4c05f83088a4b14942f34dc985fa2ffa6e1c29309d20f3c6a4cdbf0ce917466e185d08b3726643a583ef105a260c3dd814303fa0cac263859b1a91371e0fe859a9b8b0b142274dc383fa131c2bc4d8b82821c326a8c3991b16215415f807f1aa1370604683a706b136fe22e859c9b7b050c6608dbb836636e62aa85f09b6f050c52e45c5858a17126dac3f1098a11a46d9c15f084536c653e84429b5f0d244b28a748b8b17146cb49e58286354a304c2fd058e34544f285c7016a14e4304828c9b5b25942074a4d858e29326d5ca37147936a64578509127928de21a8674911707f41948a3686131a0444588b90612229a6d3c327089d36962e683b29b4717344c04da1812a054411a45c58bae171468a4d6583fa04ec6b24d9f855a0a2a6cec1eb03de1ca26cdc2c119610c2619482fd071a0b041a283090a6a171a6cbc329076535a617e89e493030ca464a494b8012004416d4925859a0d7a3cac26304d61d823c6c925117d18de31b87950f720e343cf4637929618dc1c9878c92971e441c8879c924b0e4c44a491384d218e612d8d968677244c31c833b1b35244e4898d691249244e4a5895f0716244a492c925070626026cdc951070e245a3d5cd9b0f5e0f443d54d9b87aa0f4c3d14d9984d61e2a6cbc2650fed365628987ec9b270bf41844d9188b616726c7c13b0431363619283569b170cbc1cc83569b13117c3134d87948e27ba6c2c2651209360e26883ff095136061eb83d3130135fe1eb897a9afb129413c4c999932)))) (q (q (ReplayFast.packedGroup 6 0x2b5c0d58af699a3334410e4d0188be16723e1c3cb05a234043e1467d88c60b5c33e41cb80ae072a665c3f9028e1f0a3d8c2c714e909a61348d8482471ec42558a3c823b047409182188f631ec425584af0cdd1ec63d88ccb022e12ac68247b1896212ac50647098f6204f43844745828204ec3a24a6f861e29bc2074e27890a0862276c4ed0b11389629185f89c4700b40ac8e2180220b7a70fc32105b1040608081989c3b336c2034e1b862a17ea70cc50f096d385e28489929b6713146d94e15902e37e2709c1fd098a057c12d8d8f0846384628b857a9c1f050412d81fd14b9092e2168a81049612a22cfc0090b3d3836011805c849309245404d81841208ba50bc3cb05a20d5a121c15f0406090a3c9c7930e69073e0178069039e285a0e4c4f309ee0722359c32f0d65149619483ef058e101c17e852490a700ac1ab4371995e0c9c1b84767854a080c13d471387f616c2381c90110a60a943f84557898a057c6c04115822a1d9c09d8712822b050409e8702803f018c069801f0aae045200dc01b0075382e039809e9c130eb406142bb85760b72703c017007538160038e0484fb080c13e4e05801e0b72701c011001e08540e3476384be096c3bf412d825a0592196ccf108360cb43b14e01810229126ffc093046d37c61058013010608c26f7c28f046915de13682050aee37ba108c4b1042137be1368e048b6b16d412d82650ff116d63c5825f0ed915ae2b585b49bd3041c1b3876283330adc1734133833a0664099829c8c230f8407e861093db291451989ec9bc30fec30a4dd5853e347a312c3cd0c4937166108dc186da309a6d3c9eb08493606101829f048535f630a81951af9055e0ac815719a70a54102826d046132360298de08fa30a5c3e84c41879a370233fc4650cfd1f0e23087c2934f0ef44d3448d851e12324cfc3bf133d0286266827114a100ce01980a0969703ec3b14a1b807e286a5a2c5c70a36295a53dc5e9081d293e0408d2494270a5427c497780560b6a3e3c3a51a4109861ec8c9b0859097613087f904ba1e2a133c843121a09643e3426184c2099c3b64255913e11bc450410392020fc448340c986520d2204bc331066a032202cc103079a025c14c805908b612b412a8a3c914736044bb89968f83380c4864103812e0a6402c845b095a37bc0818255822e03d2081c097053237bc081845b095a0eac19d8254820737bc51e8117020518de1fc8b44897f12fc6e24097812e37bc51e85f3822e15fe1d283e8812f10bc04b444f89a2058c1284097812e095c2278a3d052e116c2568a4f094215fa227c09704ae113c1bf8637022e02c2227ca3d064212b422d8a3d1b42025c6cc844711221e7c3e0850911fe17cc1f885e5089d22462818d988f3309943cc45f3914a23fc5a588d51962171c2998c8c8b7b09a43bb4577824a37aa04bc42f012d08461028a02812f2a3404b829708b612b451e8a4f0942284a04bc097095a116c51e8da10aee111c1084097812e140c2de850f197e22b22dec503012e143c6f441af831206ba25bc8a3070a0e4444b4097885e28f419084ad08b628f404b82971c01025e256845b147a36842238097096e0846486875f0f8e22446f981e9027616f204bca3d00b208442bb8297012e045c2f94577947a111c256845b1b42140c6698a55141a142447f885907e211bc0c48df714f61112108cc41042228f4223845b095a139c52782970bca3684281857714aa2834337850911fe216446a83f103fe369a108cc4108b628f42568da10a06084414b845b095a38026d0c4e90526293a68bc08d14d512de28789011baa12dc3114c418a0614245a5c8c5114a0b0445b4211941a142439988c510b22d2c10888e0827f04fc68b4bdb859e0ccc17d4b4b82761e225a2c45b1b412cce5998c41169606a45f34b33966606940d58b4496672ccc0d38bda8e1f0a8c150870e9913321c2808c889bdb0a7c3b64dd58f161cd409d8dfe81eb03d427c4b5597e22d540d58c4a9b93049c0cf448d840e08c207ac48d01e9368600480111a351d8e037809e84231d8c68b405980b2023451e8059079a0844074c3a506b901666f8845b095a375451e80e9052e293c2508da100b103a66ea8a3d01d2045c02c802306fe02b2074ca3d1baa0844217845b095a381c1af83eb093a0fe41fa8a4f033e03a47048dc90642140c284844f916e2384452878910b223fc46282c103fe12f4194844e9b930c846e4875f0f8e25cc49989491be604ec1608bd49b9329545988a0d0a1e1cd445c8ded027637222bbc4bf0aed382625183c90775381e51e8dd5004a016619080589c0b059c6f54df39be61d7a701c891053e210a700c071149d35ae4a88d6b12ad37d618f8a3c9be3116c25684e9052637c2107c4d1041e12a26f2cde51be91f2e15087ca9bff1e2c68b885a9bfb216c0c489068c07111c0cf44678c06119a3d4c7a91b0b099446a47c19b0a1f026fdc26b04d21dea6fcc13b030137de09d8d169be7275c0c48890842337542c74087810e004a105c2090416004a107c20f0421163e013858e8c0737cc30142118422004a6fac859054a1fda4bbc3d512ed375614c845b095a01c46f84d739ae60d62681ca6d046a082400947f38fe611bc3f847859a061e123dccdd50f7131366138c4d02ea2c326f9c17b02da2bb26cccd9904d2) (ReplayFast.packedGroup 6 0x22f404083e111b60fb40a0846a87c30e3c19b8e8511c210d4744438f937a0e3c1cc8e4f0fa50e3e2ae8e851c9e0a6414a829103460e3c0b084f7010232ec2e085cb0b9a15441f08691194d0f8605c8ccd07c6365a1c7c55d1c9e0a64148837f071a0e3c51382571cee211405c80d5149e0f84661857a871f0d0c727838e8d2338fc1d087d90d7a3a046d48a331975157672782950aba1a4414a855d1c9e1a5a319c0b904f915767278337052a0a64148855d0c661ab428a86ae8d5b0a5414c8291066e15743198e4f0d5a14543b846ad852a0a6414883370aba18cc72780b91d0d18ce3be86ad01721dba2aec6331d1e393c19b8295052215743bf8e911d161df2748c5150eff1dfc3b887b31c7e1d9469ac27d0b8b28ac2ab455d8c66393c19b8295052210d41cc8d350b8a1dfc3b8855d0f59171628a877d0eea1de41c685c48abb1e7419483b30bba157413e8e3f0ec93a3e74789bd9c9e28f24afce750ce626f242ac85512bd3a3e7278e8d886619d2745c3d30f153a2628888de9d0f14543d646ed8a261bb2311c6231a493a167278a4a9d071f2c43046339c9e0a543194e8180fe1af43b7808110aa212273fc5130dfd39f673e878a8a9b23e428288f481ab02e4527854d01a939f628287869c870e444534ded82821ac26d4c7c91c021dba036c06d06970d2c6d486d89bcb32b47154da9854a1ad248ec32f136d0cde2f2833714790a066f6877280c7075c140404d80c601321e0cde513b109f614f827c86970a8414f86ba866f0d2c2658337073a0dda1a5c291052a0a641e083990fa619d43508161123a02044938e431446095c69285810b06146c2a38e7d06960d241c68483086a36a471b89ba9cfb249c1608e790a0e22e2721c5090a2a24f47218e7b84ae288a721c0810cea34942c084350866146c4dd8e43136939e645782c1113539de363838d0d990e662658398923b2474284851510fd39262528e488fb3095c51347d78fae1f6273ac2a11a3d39ce06083ba9ce312ec25a881a9cdf228c4d74e6d810a02440094ad781f22b5a726c4bd1c99397e22b8e5e8aaf097c2ab41cf8082073a72bc453053902fe20280be82a30f1472b409981320542719c2951c65370e1e58dc29c0f01847034e6b86ca2a1225fc4d7097d18a61df86289cd303ac02b4e6781b6030a2fbc4530bed39961e280e89c17117c2c84d1b88b6346a2f9c3c90be5166e10b859a897f12d425f41c982aa056409381c8998b00a46624ad780c62b5a694c0ff1c15290601881050a75140624c8d28821304242808a40945f0fb41c28a2e9cc7024c42a439987322a8272fce5f0611398626382e507da057c2124e5f88ca17b2121c4c5048539761628370945f28bc6574e5b819a06d272cc2991a01395e1d18358816702340594625874a18921bac3a506e9395623286269ca70fb46d94375865e0dd2728c4fd08e9393e1cf837a938712bc4e14a2f945e171a4e9c3ed08410d2e040834a81ab020406a446b8812291c10f426784ce273423789d284cf11ac23689c884bb097413349d793a2276423489d6998f09b46f8808f198d39361f8846f08452de646380810db12c8e1e5835696432de45908b22843f07fc10f4e4b9b0e0882724ce3104a1351e6a3872084df09bc2e44e47845e126c144444385fa29f42214e45817209f2721c3ed1c6d115e22b85ec940f11545034e418406183a05dccc70b92023c05d41438286389e2f48cc91c4e102271fc2711445389607d811288a30fb426184508d6307fc3584b8b837a015203dc29700f52de60228b2116f206ac5c54d83853e0a944534a31858e36ba222c2431c4a36ca13dc445146209ea108c2050422360a71ec62b029a38d2061c0770185015e01180569a07053443cc4f309ee340c43c82349c771e343f44bbb914626f2568c14102c60882567ce3b159e2b440b88bba959f05ec0b68ace9c772eb45668175175536e66dc8408992f117464b42e389ca0b8a71cc295041608d271bc2c7080d054625384a302a20b5c11a84f506bd0ce6102826d011e08ca0b1ca470815055e1cf8deb02c61d640ab833906f11d66102826d0eb204ac155415784da055c01480ae82af004c04181569bd708141368dea94bb050452e485d852a2172650c4ad19410aee229844705760a7242ac39b10a9340e16782d706aa340a090c1ad02420862509c4b1142538d6231835e96bb0e145ae4e338296026411a4e2f80d638ba6f7c4570bed06de0db81f89107081c6f74223805a106411188829c6304bc0b34e2f83aa33ea503c3f506bd221e14a8cc69107071c50341c18382163a381c703110e0a7c41b47d9906623e414f88828faf1c7c3f782a510a11c7e15182a10fad1c4638182a305421f62387c70f0e221c6c15287348e1f1c3c38c829f0e3d1f066f287c0964b1fb4152884e96432c840d481a516492c8659081a716f538b646286d701021e221d8c32b07611476037851c9c5700ac04d4e2980060b9a710c2a105461f523e5c2a30f9521ae408886b053e231a437c86f10360a7c46b4df78f2e14243ba4db18a1223c2493cdb1114e14544934db18a1235326c2c0091c4134161368820993f0c9c1c2834687630bf46d883b095ef119464f430f808e0c3a558cdf7024206ba557caaf15ee2ab40d28ab095ef069c0d48ad895af033c0894aaf955e)) (q (ReplayFast.packedGroup 6 0x340c0a6845710ba2f6c16b820a8c4b380436440f787de17a43078a75064a2962028ca4b022e014412b80f7011602aa07bc79500a103ce166820a80a301440318a10817f170c193860f07e2227c6cd88b280c7135c02c4051949612ec0288343096e136c30d85e90b86018c1908a1914ee1baa031c343113a29dc439405194960f2408b84bb1ce203dc14b80f3016a014431288c1096e02fc26d88491b86186c10180628c4b045c72640f7949603dc2f984b681ef12ec738805109b6186c66485f31b49014608b89f700a212dc64c869c80a3045c1e4829901ee01444fb8625074a29e43a2469d8d3a2302738c08d0116230470787789c9b0e94056489d9182233444e8d9b11611a76454869d112926e602c89b88d83140c26b8a0d0cda1b0439a4e3d8ef61c9436088cc9b7307f46dc4e358282354a349c20b045d18be349860b0c5d1cf60f4873c9c6707ac392484d83ee21326ffc15f1c9a1b626fec2cf041537c63c183f11bb7057c17284249bb3057c3c147bb89ce0ef43dd4c4582ea31126eac141027a1c126e1c84903121c8a6dcc2030edd36a628188b89b4b230439189e50ef1115e14a8a6d1c7a38d42528e3281670e94059432d879e115a03ac0750659055e2678156888b1314222421389d2084a108c4b10421365e2818c5c9b17117c4e142e1838e00ac1704d87885e28526c1c4a9038e0d444bb495392a6247c1c2891892a70e2c1c88952993f233464f88c09977024c52147119976327c4bc47038e221c0a6bfc3f105fa112255cc329157135f6403886591720a7c4324d699bfa1cd2043c0870469358e13582630ff134d605c8d689a4f143c692c5030ff11126101844899b7143c4594ccf8126220a666c0b501b1330e5cb8874996715ec2c38cb29957142447a4ca185323282653c025005203da64ac33d076d31762878d7713bd31466498e6d0f8d30de1e889b48cdb143c33647ab89d21eaa5ccc3bd09f12e5e19883bf171f39cc03b83ba96e7214c0094b7189ae22425b3c1e103aa3142165c3cb05a60d641ab82cb1cd90b4e1e58333192639b4169835c87ff0ffc25183fd1cda0d62429c85306b102ce08b80b28b0b0a541028cd304da16141174b63852235f248ecb5f1bbd0e5e1cb891c96bf140c28788a69633024c53549bd878e26f23e5c7cb0fc61f2c6c188448f973a0c14f87cb0ffd29f610185db8312176a224c1890891176e17e832b0172176c1da45d38ba60ed251cca7d14712ae605c8c948297024c6824145852a37fc118814b028a129c6e18df08767011c1d94a73948e1572527c13d145a07a42f88553191d28ce5b88b7306da2d7a3d5c4b10f55275e6d285e6937b11945094609831e185222bce5508ae1822439c89316ba225a03ec07d07710836439820c932f05fc5784995817234d24afcd630a1e143444d426187f609824adc0a10fc506be516813d03d206bc2f84955840612ec2bc492980ba29940128a06922f245c3ab892891db0b1c44a487d823202c204ac2cb1645021e04a808690f72bc420f8b1885930ad41644871981e2c7c0b88c3690cf11641ec485596ce2d8c55c42e3877a0b8a427c17117091b7e36f8b98909b0a640298465039920761b68b8e8fab1f545f7480982e62b623fdc43d086e1f6626482888fab107c5fa47bb88be284a3dcc17b15e91eb636f8b968f570a3c64b47998586011c537477f97ba13845f3469187da1a423a2c3cd06b91c263a2870888d71eac23587ac835f15540d74771867e030a3adc75d03d2242a377c51708491bb60f481ef0eb512e625c8e708dd7142c47a42fb99260bea374c2a510ad1b961b4836718b91b7e36f836d06ce31f236fcc7f06d2320a365c6cb04be098c46a46cb903209ac3f446c589a2093e102826d049d1afe46b850511a50cfe27384a9067b0cfc19e80128d7b1af4418826b0fdd1af6131825f11ed1ade13286d68d5f1e6445b46ad9212141448646979a4e38ac1af4451828234dc22846918a3614cc29b840b05ee05c421245df84e2133452d440388b2100c0c983d886971fec41482e5102501b6036834b0d8915761f68141081511ae3dd83d70f49110e6bf89b287c704f46c543e1995634a2133c26713ad0f6e40b8184876707a409e8db8871f0d941b38b94866f05046c3804c860f0cac05c8442856704341f68cda821b0fb4539404d84ca333a010c2991c9e3a141c780210dde393c742833700420e3c2ae82950522013443e87b909ee0434159807f10a90ace4cb80b91a4a15ec2c18d090a7a347c1598ccc821b265c05c8081149e15ec2c18d090a7a257a026c515071d00861c78515066e393c14c82911d1e0e641c7855d034600844ca88710dca25541328a4f0af6161c2ab8e3f103900861cc80210d7e219c43d80811c7e376c3ea8e7b043615ec2c38dd910fd008601086df0dd60ca402640d58b0e155a026c1ff1c7e1adc26285570b12183c1f686e9086a1bb2010c0b90042256c71f88090b8a3752010c0b906c20ca40408e7b01aa293c086857b0b061734684853d0a8e181c1d98e750c3a0d241838021009a0f6c2ef852e871f15747428e4f066e0a6414884f709ea0e3c42788d90d9a23b405c8399117e0f8473d8a4e87c3020419485830a7a151c30e8349008a0afc18c8e78871f0cdc14c855d1d1e3a14148838f11c21b2c46e884d0732) (q (ReplayFast.packedGroup 6 0x262a2edc847140d112647b844911891716028883b120a171437d44498bb61cca02dc05b0891176e3fb88ff11aa216410184c507da356451645c58e3a2222224c6e70dba1b8436186f70d721bec4a882fd0986112202dc6ab101e016c3a082030e3a33f42e285da8e831ff44028819104620ec16083831a691c764d489951391016e44287df10ee218c444815f05fa011c02d8b388d571c5c3a9871d0d5626543a0480f92ae203c4b4899510d111261f884489303144c4e2493f85ca2352446c96f06bd1bf642c851311190f0637e888d078220fc72289aa922f0b8c51e46e38a121b8a440c3a30ce91d5e3ab866e906323b448b474f8932126c11784f7171d176e2ed88848c67221437b89a30c6620d2379c93f13822204379883113361d3c53e89868bb71bdc4c589a31286176c3a9497d8e661b5c3fb88b711aa21644708a7d120925c628988fe860f11a4183496f838e3432456c5030a1e22b24b3c4d70a06143c5988a5505fa22e21dac32b01720ed20c4c0510f821ccc47f89050fee24340c4885892c70e5c337486f90de3884592495d938628f2061c0c30519255615082a30fb924d616389671c6d09e61568278922312c4274828f1a2121fe28287cd8a26229a13dc87f0f9a09ea43fcc7916220bbc63d484785ae37f23e6c2f105d62c4a16ac2d5054a0a8c42342d58f9a0a843f240f385aa03ca439cad310e62efa41ecc4317ee06a45ab4389907a0e2448842bd8932125c15e486f90fe23bc14f882c8f1b21bc71d82a50f1a212a41ec971107a25ba498c8ff0a12274248ac5031bb923b6476891512c524963368d60924701446b0491b997a14243998047116d21ae3e083910f9f21ac6f382a105461f3a48ac2c1058a24fa476c2c3058a24d245dc5130a1224c2451c5050fe922762738b9890e70bb45e0427b962a0bb463e418984060624237827a90bb228c5dd8e6f07a2264a424c41908711f0e55a816d156d1ee600782de8e8b04b406246c7926e25241eb89388d8300b416e469d95e60bac578468399d60aba33fc67f15562b940ba8be68cff30743dc8bca8ce300ac16f461f8832187a312ccdd0c4a05cc0bb8b008c4b2bd40bf8c1c8c33186457a46239892311c1768afa8c3f35e416f4619985e0bb461945cd86220b622e0c17f02fa05dc5e245b985a20c8a226c44d18d5148628b85c0896f0c9c4c84381896e246c48a8381124512de25b8683070625f225bc67112b9113658582ed18e50e2e1628dad0d3d0dd62af818485f71f0c16883cb08c20c6401282fb19960152107ca0319ca083a12ec137036501460288d2681ef0a5407b814d151608bc04780f28207120c1a4405180a234f207bc14d08ca08d407b84a5124903de0a682351c72129433f405180a22842068c39b065e2c8a028cd4b0a1e014452580d10bca32ec25d84d70a0619bc59888b90652358c453839105821482068ca110a1e014452583750bca034425d84d7071603dc281866f04ba1e2c5988103197903de0288a4b01a20dd42f284d7072e29942818b3118ba22e412e82fd01ed0e2e26b850304ba1b021baca4b06ea0142068c50f01a108fe1f8846f1b65034626b8a1500a2292c1cf84d7047e03441c5814d0bca140c2178637120205a433788b916622d7c0af82fd072230d21c5c4d7142a0144525823f01a2140c25d84d700b217943ca866f0f16277c598810383fa3804194857b089a10bc08140d189ae0e2c50a83750f76140c26b866f11f2277c45c8b310f620b1c19482fd0bce17bc51885cd0a8603444c0449f872208321c5c5030f16383c47c4375873e375a169c2c311d908fe525837500a1082e6c482a900bd03de13a8b5280a3143c0288a10817f332c1698a1680a3140c6b1850300a2292c07b84b70976136c46b84bb09ae19bc2178b5f0642186c2e18d9b0c3e14dc05f88b3090a376a028c61901ee116c525805109760e9458c83c50126082c690835d064a127c15f82d113860a3c22b842f047e1c9446788c9115635fc425423f8b720e2c11f45b98d8e227c422869d07e225542dc423f84ae12ec26d861b0c3e15d429b86230d3a08fc3968cdb0c4a237211fc3f105ca183c5ce823f08491a7639088991126189617e8d388c33135c31c80f700a212ec26b8619149603dc28184d704ea115c03f88d70c4a12ec26d861b0c3e10bc6648537148a1a7230cc4b709b6186c30f8cc90a6e1d1430c88ba8e8b19bc21786231c021a766f88774870b0e146a0462587162d7a311cdff0da11866312877a81ef03dc285c5031ac503de33680f70a0612ec6a0850b0c36136c1c2c38511ad142e2f48a7716bd03de07b8a4b04c619b41d2809309760f141ae8503057e29d428d861f115a136a07bc4d70c7203dc02886190f021b3c460850b0102160c2a38c9e8c33135c50681fd14b9142e3c086cf1c02230207bc4d70c7203da22bc3a5015d03de52583a50976135c5af850b1c7a0e2c26d861b1992115c03f884901ee19b222bc4d708ad142e28583c5074a12ec34e861900fe34841ae8325057e1d1230cc69d078a12bc25d861910ba21cc466878111ea0e2c6c4862310a121ce1f784071b1a113242ec4bb0be2146c2ad861f10b9186625d857b0c32217652284db07161dea424c1fd14191d1633686eb87de387234ec3c5095e07f46dc8d890f0d115e5228a0c8417) (ReplayFast.packedGroup 6 0x142c2878da90a1e3494007814105c2160428d840f060f0b0c5af400f89ae140c36c8d2509761e2c50a8a3d114e014422984e50586003c14a89c3093e231a007c06309ae35dc00787351106333c09e8e0d05b22cb2171c3ed0a490b8612d8e3483c3096471a40958666025203ac4a70ee100c60188074821307840844145812605120c8c1910d5d0b6e1768a9485af07fc2768242833b291c660419395b60bb45f74133858e103a098c13107b1021e2cd879680c704cc26b8a1500c6021a0c8c26b0b79021e16d84d7142a06440ce80870d6622b20c8c4d7147a140c0c9819d03220b5c25f84db0c36175426b82e112ce143c59889df11ae0ed442d42e1972e29aa16bc19d0a060b8416b8d5c85c3116c1af84a3074a26da16bc191033a0f142568d89032612fc26d861b0aea0afc16b89671b2e0c3216bc19d0662178a0c9c19d0d66021a0c8c4d7147a06740c88a07059e0b5c6288193018906460ce807d05c2135c22a819085c3067450382cf05ae292c628819701890b6e03e8b7085772de43c5419d89ae28f403e84d71c9e12fc70c889109b6186c2e1850303390abe5a385ff15c109d6251849d1c91099e03c869684c302043408e008453396c2c0421397e22c2c0bd8c4a83970afc18741b38f1a1f2c1728702835f13dc0e6419f899e084a0c8c4e505362572043c07d09ae0144508863904ea1d14240846680fb021c102807c831306440e54087810e0a54117844704da0142044c26d0b91021e044830b00a2021c22a829c810f0a5c25283f707f2021a044c089026710bc508408980fa0224136812a8113135c03e826d1a0a0ce40c480890876352c03e85c909de04cc10284ad129629946c182bb0e9e180c28189670a1e365c6b48b42833b135c5af850f0cde22e46cd88d683130fe41fb85931a0904ce0a5807c81330e5c51e408986be116c21d407d888e014202dc3911a29003e007805b0a1e140c028866d1b2e285451e88b90e6a114c09e8cbb118e0b1c52b85f10aaa06cc0c382ae80b7143c281800f055201446938d97142a28f4494842f0e8a2404453815f166e016c1cf886b1675016e04988791cc5003e02d8089001e01f4133891b0a1204cc3ab88f6801f016c3e082a90112003c2528a1508b610bc1af8a651236142448a8931127e2d62044c05b001e129c38089490ebe011c04489c7045202644b982c702670aa43e08b2b14ca2fda04cc093121a1f1c51f408980b6003c10484a50e0225243af804710860aa43e0890d0a26276422d842f06be05a44e88a6502be2cda02dc05b00fa140c25c8d630cda19bc2878385033901f600784a7012601f202dc00f00b60144503850b057e140c25c895309b6186c2e18b5f0cde143c65888d680b7176c028400f80b6001c02e809905521f04130805b000e02640448a15001e00342178d1b07d60fd40cf81890f820aa402e82db0a1225243af897312660b0441e40998112016c04180510466095c04c81af0872026602d8051011232b4503408980b60224536833509ee35ca02dc05b0132383409982a90f82361c130c26104ce246c59542618e0225243af8229008e2caa099c26100b60144099850300a2358c0d7413388aa04cc06242618126026602d8233055202646c382610f82099c16c883117ed099e11485090bae1cca114c229138d098612b8051035f28543898187123a12e4281895309b6186c0eb8de314e219b20cec20d1171026602d8099163228f204cc23509ea02646c3807d064a126413086f312fa32f452a8b31196a14244a680b914721d7a04cc23509ea014403e849904c101f63e38a3c80b712c426a805b09ce01f45cb809905c20674154892300a206bc3e084490cde0b1c5fb8509045304f43af419d896201f426a805b172e139c04c82e1142a0674224822904be124a114c7c1055212c451e82e3045220c4630419d8a160aa4706819d04ce365c5a64267896208a448b409989aa016c03e8b9709620aa413380510f82026431b808f067d099e26a805b00fa139c25883f51b06281a0cec7d70f9e067428182c71af906763eb87030f1a28bc3e7407d80b608d427b807c813307e4263826718a5016e02d8099060e2854047819d031e395a183c0930131016e04c84d50962024c1e08051060e25f431b86ab02d2016a1e0c4e50c55026651e80990871067602889230cde35ac1e085c48133067411a84ef09aa12c421d80990c5618dc028816912fa016c3554099846a13bc26a84b10f8e128c04c816b0c65067621c823509de1354258843b033a18ac31b819e833b10ec3e384a31cae0672315c45507ea223219ec33d04210cfe315833e8c6712a409a8c92835f1ce44a18947116e06bc43145ff968e338457944c78dda242437684c68baf04f447b45938106023c0094579916e241417e88e08a4b13140af8da71459131e0f5873287830f043ef86b9100a208c05c8c6f0f610f061f784c70782149410185d70af223fc2c986328a4b0b1c1f7888510da21dc0af8ca5149a14942f383650ddd175e10183f11c8215e42c485d70aae238455c86d68783218c36e8943116e265449c430780a2131c6b585c50bfe0fc41e088190fbe1ae441f8805060e208a1e0c6fd04060f022ffc97113990f060af83f10bfe15e4234859307811b0e0b48d2b1b01131e2638819098620d2263c4c5098e))))) (q (q (q (ReplayFast.packedGroup 6 0x30941f083150a532cd46118aed170e122617783690203040470343e1984a307c4cf8e67184e2e845c3836707c239aa164c30506a6307c5768343014a2ef45308067003a00ec29484890592308233ec22d052a07cc1e0463b88320f0231bc0cf174113b62768b868c6734bc51640b389c2316a029c4ad0532014c05986370c6610d44264637822e26e2319c419191908a60f58d65027608a2081c547020518ae20c82d88c37081c13c456382da19fa1c7c38f0f590bfe00b806105fe158c0254617869a0b7a301c8bb0f46141445345ff899210da2f1c15f04b235940f48e148bb707ac0af8e151ac917261528242863707a418d44a3923e142444b431b82762ac2167c2cf0b9103a67468431078a03a424c80a10946359c18d859e8baf141428487f48bab210428987f88b9323d40f5872a8b8b2b645f182ef17cd17066228b028b7b113462d44ef806a010c67d44a19baa1e0409d872a88cf1284277823487830f0423345b196122c341d78aca8b37239c2c8c5071201161628487f6809b29cc02645799b6a3844522457587da1092292ce050b3e088a285c63b02562682276cce90b420db47148d0a89cf250440082a31161136662f844d8dca2e441b28b8c82db113426c84e702da17fc1b48ac089cf2b841b48abe89b32d1c0bd817517bd135626a81ef03d61c8a26ac73b03d2230a226c44d06d22dec4278ac2871f0e3c36f43f987f238cc46944c7825a09e2227c0070f7111362ff8be287f307bc39e43f599ea11321cbcb5115660bb45a74385805e00d4583433596da2aec1768b6a8327064c5f642cf83d21d32135c31f087509a66fd87a8841f0d5c1678e6c8353252c23183f9028e0d7a0c8c4a30cfa324a07ac3c5074a314464982cf06ad02361e4808d05a203a2044c08901420c7c50a4089811228f205dc1a9187d022651b8089137502ce1e7846101e902260c88405098e0e5c0c884c7011202cc12b82690176221c14a858500fe020c04780930b92004409b833d1ad613542fb83210cde295419a8cb4817709a42638191040a0224059840504ae083c13580bb1a9d09ae50a8405070a04dc18584f7051e08b46e483211a86368c074840510623354337826b197a295465a8a0b008e17bc59f85471be6366c48a43858bee2852107c089032202cc12b8405098e09a410284b10b9204ac410814b067213d42778083089e083c6728013067a0ae46a78c9b07b228541908831070a2ffc5ea85790a1237ca1c2c13d19a909a604483848323022450684c7032202246cc80b30be61e7c08b808904ae24540a0838b04d20e7c0584191811202cc6cc8509122a05042738089016636642848141122a0fd426a845f098e1adc25783c5074a189c42c832103221acc66182c304d235d420783d701720cac4eb43f589aa02cc04483f50282136435b44e78cde38b41628cf7081d13660448d99122a131c1908799032113560448a14898f022451e43f584ca1cca044c0a101110f560a0813d0e0d02261ea825707ea0a540448675097f133421983b1840a0ec223fc26511dd0fd626682570bbe19d421982891c7e0dfc23f83f5097e1e44132889a897f0b1425f87a50f660fde34f82e509860fda25fc2c504ca239c46584b98aba259434f447f924e12e43508e3f04ca11fc22d44b98bbe1f4a23fc14107150fd63ce8265117d0f561ea85df1c7e11fc1fa89270fa60e2c24fc5091305124e34f83f78d22171a1eac25707aa133409b812b049f0aac12743d587aa177c71f83f708ff249c28a87d30716116e28388d6889307bc0f4870a87ef0fd413287910f4a0e2c3ce43f5913622fc1c588ca87ab10146ea85150e110f061e085c110122b521e0c17902de05f457543b58bd227ba0abc2c502ad0cd623f833486e30c9c1c18d6c84d7385c46a4157871a12f417283d506e102ce26b840501662dc46f58a3d0eb2055c66b40b389ae02cc5468a148167135c0598b710616003c09b85030a1e19bc45c88d7058e36b45ae40b384d6101452583a5078a02cc0a580931b460d72059ca4b04d6101412b80b302aa003a19ec4e7067909ae525840504d62dc41cbc75902ae15da135ca11072e292c5b887bb052a022409b8257110e024c03f85f709b20ed4281826a876b135c2e3851b147629521d8ccd704a10e5e26b8385880a10e2135c71104d6231a199c2c5058622a2186cd4b09ae101421e42db832a3312113c2db1535065600889fe80a301445084063832a09e2028c4d7147a0c8420284d700a228f202dc2c500b5014619984d7142a014422984e500c6003c18689c3044e08b422b430d9a4e12ec2818d630a1e135c3378e430419018e199850f0f2a140c00781370c2e05540288d27061a07f46f08aa51201003e031800f0cd90cfe02b8590860f0f5c1d8400f860e003c1358da8801f140c183800f070a052c19f43858a1e140c1838257001e135c19f85c90eb219bc46b8295058e2d745a28734867f135c6cc4335858e0d22183c3070667143c6d44307860e003c287850304da022419c829500ba365c39a813d16510c1e19984d70a060cd42578a1f0a1e285451e89df078a362439a8c5d060e33cc6608dbd00fe17bc0c385430f8e29ac69c84a3166216c417e8a54866b140c26b8a1f0a1e19bc5bc82c7028233ba199c50f0a061e2c0a0830d8a06216c18386b0801f) (ReplayFast.packedGroup 6 0xbc41778c2c8a570bbc5f7449387060bee1628492813f1424467408d817e02341e582fb05a21184048809e8a5321545b087c28a4f149c0b981771585149e560817f1709146614a814d045d142e0af847089db07bc0f4874689c7057c24444cf899e2bf40bb8c18899f05cc4cb44a78bfe2942227c00d0596113a129c1fd04a5123e1f682e102822922244c1e9027a18ca238c6c3000511ae04081038282088456881030b0510fe044825b0fcd0f6e0a08a7a84f71e3413d84a2876b0f24650409b84b2026a1cfc25b0bb50c6e132831a87370ae430b4275892e09d21c4c0890d950df604485b486eb02246b143658112244a03ac49100e909d6247827486030ea405842ff8a121f8a17ecd5b12550b9e28287a2859b1fb4284882c80c70a44031423f945a27ac11f42c981121d8c3f682650ec90a4e09d83db1b1d08760a0840f148e0872142c4e115f508960a081ef030a389c2af4143828207a40a18374839f0b0c0a08ced05c1070e1398a5a838305041da41b989d20a4c2ce41998d3e25940864135878e395208dca55196a0bf45984113878a15fa071c4e901c5040657c8c3b02f62f42078cc4f17ea05ec58740258046009444140ef82e21f52076c4a10a1203ae1f1875102761ef204ac09516e5039626784cb0871038e2588a9081bb0114537408b81161f4414b81170792329c2d940db8112161442140cb8112141c3fc40c78a0a1e9a057c5090f89027e02a831880970ab400c804a80ef095c05740618032095c0f88624809730ac0bb8b148077114c30486828057144c42040279086097c486401d851e2a3c30d401984ae006431c801d19b2059400480110d260a540fa401d825a095c00c8639002e11ec00e8b0102f2336431c825717f6009c3e0807d0d79009e3e88bfb00a21f0200ec17f02fa33645f3401984ae1f640b540178552336409540058706124a001c01d002e2da4576801900062e1c0378c2318420adc01a80431852309c0838d0b000a14fc2a2811b10be158418082e9087e297c23885a900d2018460a8b350372066a00ecdc5170d000e00b8b69170e01bc6108003183e298400e8c2680072e1c1828c2100062cd45768c23004e1224612402780c2005c5b4806f184600ac5de804307ce0c8c6e28c27020e012c2d44003970e0c14610802b177a005c5b48a6714d2386c06e80ef01da2e8407f8027182a2bb400c8069000630941f385ad0645000e17783690076000c29340279c36009c0e1858c8097120404f402b8216005c055401d9a160db42a285610b75006e24d8a50802f308400b8c250036307c1758b8706d21a0200dc017184a006c6108e1b0a51005e610804b00360f9c1f28bbd184e007460f802b1c360d4c59a839f07522e1c1b6801705b232b46f2894b082a32543158911001e031c31b86e0803b012c1f38bbd184e2bb40338c2105da007401d84ed0a4d006e00d8c1f00ee2cd40758bbd01c62e8407c804b01960f7c576801d00ce044c2ac852b14c200ea00dc077166a03ac5de80e3174203e407880230196012c5768c2107be299c534806702261564271852b01b62f1c00d817b05de305461281c31a21036e2c781c1037a30540e78c1280ef04045d080e501b62ef45768077183e012c5338a69026a30941a98d110626105416c4135819630841778e070a5a309c27186108203036c5de804b07be2b5c2ac8cf1184e2e1c61080731a15036e08b804a813f30a40ea8c1480ef01dc0308aec80ef012c03b8c25170e0afc06583df15da0f9c5de8e25026a156203bcb8700ee0da4610407780ee169c5428c2080ef032c02583df1952138c6948e251742036c5de40038b4233a41738003013d012e03b804b02020e845c38c2114c2370425141358a562984703410192be012c530409b83fa32cc34240778096307c6128aed05e2257c6138a27184a012c60f8aed170e0bc41b384a2809730840258077184a309c1b2869080ef040404d82cd06260c44164804b07560dfc03b802b057e01fc5338a69184e1064218843509ba104427c8447002630a41c4819912de04d41dc828514fd066625381fb04120edc51a846a813730840808c23056e0c5459a831306220c14164804b15da0eac03b802b14ce29a43388c2709ba13e40e382250136032c07282ff17410406164804b075601e616c8059886a0c8a025c077059201e4025897705b20ae41d0832306fa016424d8e2b0cfa18ac117404b80f20d8461082c90742005c0528bbc802f0c5459a8c23056e005c174841d087610e4240863a802f2bb40308017060a00ac2d185310a32012c0d180cb019e187c2858ba080f30d846108c2515da01e418a8b350202308a03ccc2105de308c0808199166a169c73485fb09c62ef40658611184d01de61082c900ee32b45c38ba100f20d846948ca90bc23094576852d05de381c1cd45e1970e01dc5d0807906c234a429f8531059232b418280a5177a2bb403383150bc22cd203cc2c9089e2e1c6108a6714d21a5c61283ab09ba104403c469786d21a4625182ef15d90e6e18a8b3485930b2460f8c21184e1a44530839b09460db45c34691984e308461282eb06ca1a061bd84a285930b246108353184a0d540158a6714d20c8c6138c2306ca16b450e8b3502022bb2164c2c918410f8624083c082030bbc08042c987c20b2405843e18592)) (q (ReplayFast.packedGroup 6 0x20a425e8435104e288c1628813069600120a2c5090fd104c606586470591048606d850306ea036a088c3a70386024c24c849b06b213dc4f9410f811214446ca40cb86ca00ec12d8265019500ee255825b04ca085c044825705921fe41d48a5114a6126425984c90fd2043c08882650112096c3f887e305ca095c3f78ca30076124c21f403b84ca022412d87f10fde0fb40a083bd14d626dc429807f010a0afc2ae85e70be2145c2ad842513a6087c0bb87f30f9200ec570410f84ca022412d87f9021e044621a88a2821f0994044825b04ae085c1648a530fd2294426487f10fc60b943fc805d07ae0cac2598497093612641d487ef021e10fc4db845706020afc03f8e670aba11442f381ff0a2e1f244e98d9f0fe613d414e410f8706397206bc32b13d10336283883280bb022406687eb0a120172066c25f00ba373412f8899019a096c3be826311c2095c219810f01ae126c265822f086a232414a88db05ca0b8c39340cd84c6097c4708257019a2944068410f84c6097c470825714a2296c45e88d900ba10cc14480d7086a0e8446d81571191033612f825b0efa098c470808904ae126c26584c91a56035c08788db0a3210d444c88c911be07e40668d54821f098c12f88e11132132406b83ed0996126c09b8257021e097c12d88c90efa0b9473082e30bea1c9c2f48295081608c416280931179043e02e80890a121faa06bc08911ba097c40f40d180ba141c0d040cd83d607bc393405d92422c9c02e84330199017602e89a5021e26740688825011209c4511897905ca035c1d38c7281af0b94261805d05f62562068c10f133a269406b87af038217d406840d7934a057c087899d01ae238c3a1825f0911035e4d2815f047209cc14a88e304be11c2068ce6112f20e8406840b7850a2c0202ec0b7135e0e4c02e8998816f0dfc47180d7104a097c087899d016e25640688979022226b421989a51cc2057c2fa84890bd207043a1810d0f5e24ec13981448223144c47140d191c602dc4ac825f0996070c3d781cf03fa24ec0ee80d100fe0afc10e410f91c610d46e840d786fe327205bcb31021e04dc6e9813d01ae1d0c05b829504de2484088893b024225e42198199134904861398a52822302744de410f966224846e980d7058a043c6d6869f074225e2087c43313f22694412815f04be12243a180d9852a09cc23840d78f5e2cc449082c501ae20942198e3f134a12e44bc40d785c2160428d84330aba2692066cdd311c502de28a899880bb0c7c05b4049834e06ac5eb4043803603ec0378b4b0b5214fc67885310ab201240f28110808306fc675403f9362057c413403d944204c40b44025804a017200dc01b0a1e006c281866a803700fc06b864301b2193400d8635007a01046b2813b02b500fe06b80d90c9a006c31a85bb007e00f402082730cd6010c2a7854b019a3424512865704ba04aa021c04301ae00fc01e8b5b0cc235ec06b80d90c9a16ec1398a510992198c0af849b0cd6006c2d3803d07ba08cc15482a31a5633fc59b40d981ae19ac06b85bb014216da06bc01b0b1e00f402081e901b2035c0d840d98086043c2d185bb01b204ec08584590b4103660f48121008600fc01e8041035a15cc29e860b01ae042c13b861d01b21944089864e81af010c2b9853d007e00f406b427784ee14243254277808607a401e8041035a15cc29e860b024216ec289827304fa09dc2b68d090082324428486a50cb610cc147850b0cc509f612f82778ca20c7c32941218a2609dc2dd827d086a04f4090427d8a121a9213bc5bb0b4e00f4020827703d206b42b9853d014218ba13bc5bb007a010421a84330cc604841f68dbb08110486284869a81b309640fe803d008207a409d81208087169c31685090c61006e13b85bb0b4e00fc021803d16b609f434786310d2a09fc34386070bba154430e80d90c9601fc14a8273003627ca13fc5bb16b609f434a85a70c6209dc347803f008600f41cc86890656174c085811284fb2d6c13e85090cc109f618f85090ade199a13bc27f0b6609fc13b864b0f7615bc352427784fe16cc13b827f0cb60a4410b85bb0b4e13fc1438d3e84ef09fc2d3863104fe09dc2dd85a7089609f434a83a3198509f6225827f0b7600fc01e86950d0e09f42cb853d0c3a035c325810b08b309cc180427d8b7609fc335803f04fa028432a444b84fe1454335427f96b609fc22c85bb0956169c27f803f007a14243168661077a189c50986570c8618042cb853d0c3a19746bd897484ff09fc284866484ff16d42b7844b0a7209fc5ad859484ff00fc020865904fe199a2cac03f0082165413f86610f76190a2cac6410f7619da29cc44b0b6a18042848656889715bc02180410b2a14e4306844b0cc616ec2ed84330d31176e21885ba8b6b142414885bb0b4e13fc2b786671a020ef42da45a78b4e16ee33485090d4d169e2ec85a68b6f141c33045b596b61982151c2a3054a195a2d3cb5b0b4d16ce5ad86948b4f19842d1c5090d29168618f85130c91163e284863e89ff337c27f40f981f203f45d3420b840e131a04cc58f01320d5451e8a150d660084257820b1b15163e5218a3c8b1b0db45cd4585963630c40ba8c58833b06744f2457f883216da1bccd57064a0de2129c25b04a5158630a87dc8a8b0c4c191444f889e3812296c6190d3a) (q (ReplayFast.packedGroup 6 0xc22087c7cd021b0434284889308ba0b9a086c21701f224741ea80050a0a1e8c22989270a12228408685d103fa256a086c45311420fbc48e82bf05a60e641d184a30866267c12a8307113103e627a891d09d613cc68080f9021322ec4534107808e08a207cc4f5123a13ac2798d0105cd02d620980b481ef041c03a409f813e263206dc8e9063e1f4a067c0051971030e6ec87608173140c287850d11de0c7c50840b5895a099a00dc01b0a3902c600d81088127006c520407d803638ba018c01b006101de00d8d0e8067006c0194075803616a2031c01b19f5018600d853a80bb006c20d404f8036147a00bc75b03d607bc39a400f802e003c4fc83a9124d005e0078ddf16be003e136808900ba003c1858061009e005c669833519fe0e5c069811910e5005e02780610616017404483f503b6003c102822d0052024c04180a510e601f405883ab099a09441d88125002e084419e8075018601dc0678b8b072d013e030830b00ba02241fa81db001e0814031822d0052024c04180a510e601f405883ab099a12fc12883b103ee0c8c09280170422188c19e807500d6030c07c801b060a0e146f7819b14c6068c0de81d5072e1594297804e816308142588deb0aee049400b8d51033d01f6155824d0d8a335a031c05d01120fd42468cf910e60aac12686c500c501de5d28ba305da2b2a030c05d01120fd41f380ab00ba02241fa83e503b6003c258822d0b5a0284007822d00ba02241fa84b103b6344420b843c801f0174102822f09ea018400783f306be10bc13a406182561334127400f80ba0224102822f052a0c5c19c80550296064c27b84f5087a1204311831902f6003c4768b0480bb0814136805d099a1344030805d09a21334269830b052a07cc68e826d011210e421d884900fa0c7c0a5874907560cec5aa4063814a335c6824061909208ba02ec26d040a12c4128824f09d20a3c09581c7024a331a00cc191041e0d6200bc4a507fa164c1184005800a098c12f80b10112095c03b805d002e1b0c2648a5100c5005e03b808902ca017414a808900ee04b412b801708f601840028009024a006411d870f1642017414a829700a9006603b812500ba0a54004829704ae022400b8061016a006402a86128033017414a8019000a097c3c940b580c2022403b812d187a05e45e9406180ba01dc00c808904ae33640b2800900220184349407782ae001412f826300ee02c600c86ac80ef006412b8077094e19d203bc019019619e400c825700ee07e422380b080ef0014293823d047601da058c2950222053423180f702561f4411b81a9067d022e374890a80ef2bbc0bf8c1680c7006433a405d800a032c00c825f1cf9006600c80b100ba024c51e825708ad0176002826304be006445288c500ba00641c4804b000a098c12f88f701b60dc449885f712090176058801900960014131825f11ee229446280b5058a12c4044825700ee022c3dd805d065202e4103848d00c601fc6d789048173231419488f7114a0b1448684c110b2080c375890509ca325c45b82b30bee24c2045c019147901de058801900960014131825f11ee229446280b50e66372c2f385ef1a1214f451e800504be0064131873301622434025825701161b5c03b8859040e123409587ab00fe023c67588b7051a011c666407780ee001205ac00504c6097c4868297052a0a3c36b873310b204f46e5838b0bce235451e8d0900ef289405a80b9134e017200ec01d0551006612b80b102b6043426e808900ee043c00c8495022210cc09880b10962012c002825f0112095c3618c9706660b6424084ce82b702c4086849b09ba15f412b887c82af02241564145862218aa098c22d024305ac1f0410f924e0064219800504be227c1f6810d0996128c0588111112a0c9c26e807700fe24d419088928033012c17e80050096097c21988f102be043426588cd01620444460808905ca0e0c08783a9003230ca087c00504be012c4b0410d84ae012c52889bb04ae2944219800504be166c12b828907422944002825f0e5e001412b8a510162044412f87b7000a095c528892701b73984290869e81630014065804b04c6097c04482570f021e243ba878b095610cc51184c10f061dec0af83ed05ca398417185f50bf21c142f485c30a46117c08687770d3e1de41d383cb0c4e0aa43b78203054a3904123836318f9012e21a8df4807714244204005800a0224013c2ff0ffd0016044804b000a0f7c01380b1007614243b040b18096009c04483650a061daa025c0270096140c06d4061852a07e2025c00504ae294c0448a51075204442648061102a202c1c180b10e06012a030c257000a009c529808900c20b940a240b181120a3c15680b080c3095c002802714a6022403081448163095c528849b0462023c1d48e47096211ec14580b11cce227420b804080c3095c0028a51099202240b580050752095c030817f02fa05dc60d8bc90a5a120420c84a680c3001408883a901122c74579838302e605bc57f8ae1003a0aa43e78b12804f00140448257021e0dd40138a530752044440d881107060182087c08901961db2002c089019600143b680050242043c0448841086a02240908005105a0444408838d04ae043c4208433106e20cc51182c507ee206a002c121021e022412b81310222141c41587d30866) (ReplayFast.packedGroup 6 0x13c202830505b20d340ba8141004e0b0c20785f10ab6001401c8001044208640e781fb00a22f3c0ea800301522eac5bb80fb00350146214842b021d013e013804305de00e40a0830505860014202804f03e219fc5f8859f19ce30445b38bfb00a2107401382ef18162e0c08284ef0b4a16fc6074051880a0142021c02702820c14161840f0bde1504002840517fa2fbc179859f03e22f8c157804300a310e41388168808710742cf800517de009c01c802f03c60abc6738c0917f2010c21e84790162301a021c1d505b20d0c26b843306460f7c5c0810500c615c41ca8367180d00de0a080270586103c2f78541060a001420281bd004e05041618305080a00dc0e08021087a11f424080dd039900de0df83610282009c1618305042e10140aa8005038210f4240805117da2b7c0278be1006e00e405380a916ca2ecc5bf8a6f01a6010a028c4050282085c0aa8027060a0b0c0df81c105b2050401382c3081e17bc2a186b3197e01440e786b9061e1c5a0e0c1c108660c8a0e0c02707320e7416c804e837f050401382c3081e17bc2a08305042e10140aa8005037b06f456f82f915b60b641bf843909be2a820dec439086e009c0de82ef000a06fc20082d917d906fe01384e10482013c2cf8166837b132c0e98bfd05b210dc240832f03560aba0dcc52b15b506be0028ae915c2107c698404f809e2b7a0a8c70d0eda1e2c27187be80f731b463483af174501a60748150809f2ff41778c00808f13cc0d74025800a06f401287e9038a235c007877b037e1b4a012c1b911a607040128433013d0096027877b11ae00940dc88d3037a2334034872508b6071c46585890f56011a034c15f083a013c3bd823901b20702027c1b911a606f4466865f05c216042bd851b0f6a14dc2c388d70386027c51684c10282057c72980cf030606040ea82a700d2013a023c5c91095009639788ab038206e446981bd119a07743bd800f0866235c3f4809f02be079439281c7047e34cc2c485f511a200042e48e5308a601ec42584fb0d92081c14784c7004a011c59e41e58372234c0e081dd0ef6003c3f48433013e057c06c41dd8372234c0de81c3037d06f60de81c0838f17a4516809f038b1afc0e1c8d70866140c46a41bf837e070605c88d4837f027c4668141000a06fc06881c1000a01fc4ba80db01021b2408b80a115321fa43c682d7109506fe04f88cd037e036c1d181c300fe34841928aa30bbe1fa20e1c8cd028200140e0ce4b013d06fe04f8329154602843f441bd886a1afa0dcc50511ad01f603e8c0c836301f42bf41ad80fa14920d5c07d1c6106a603e82da834301f444e419f80fa15220cdc07d1ca9066603e8c96832701f4111419180fa092a0bfc07d1c0505f603e824882f301f457b417780fa36820b9c07d1b1105be03e85ec825f01f4097415b80fa2a020abc07d0389052e03e81c6825301f4094413580fa13e2087c07d095103d603e8e5e80b7004407a40518a0601440258a0e80a3143c3368a4b00a2016c68b810f004e19b406d8391026a0c341068da8826b12d425d87f880b7009c33680d1026a036c1c8805b0a8e188428183750ff212ec26d41358cda292c2f98050826337d450a412b80fa0cb2092c2c3004d048e03e8be481a3034418f8dce821b04d403ec9db09e212b424584af092201f40138123024a0dcc09582d906420edc086412b844e0bc41778a92824b276c18f84ab095e12442458d12824701f44ed8027095a122c25584af09220494553837705e2048c19d4125953a346425684ab095e009c1d582ed02470c8416c8a9681fb0bbc013408785e2009a03ec4f1091612ac25784b1092228144f0807d14020ddc1b3812313ba0cec1f480a304d227d203eca051a32278425584af075627f41b689fd006a021c4f889db095a12ac257832107ce0b644f389fb01fa0ad4504807d0b4a0ba420e8438821f140c1ba410d8956292c42e40f9858a009a043c48113b5009e07c8087004e0492084c3c90371021e013892d123a10cc0844027923a009c21a8602804f107401382fd07da04ac0078927000a04341e380e30f9604c428487e3010e11142e482550b12043c2f48a2d0e4104c6095800f05fa001420e81311239043617e812b000a003c20e891d021a04c645387ff09c6057c06c8736821b0bf40958005124e003c20e850911261f8c0af813113de179c2f885870a2e154c2e48e530302211404384fb03c60a3c08683c505b20b4c2c24131800a003c48e813d01b21c82095c2fd123a249c6fb812b0a12123c4ad412b9bee249c17e891d091e02843ff410f89ca26f46a64087804e038c422402790fe1e8c22f812b004e043c6a34027810e003c013412b81f224b4092c509113d043e002891d10fe1e8c21a82fd08a6138c450808710fe1e8c48e800f01f210d417e88a70fc608fc44f410d801e082a07cc91d10fe10cc3d140879bee03e445384f309ea2474275808705fa364417340f989e613d448e84eb010e0bf46c888ba810f04344538087011209643ff4087821a229c45d80f9021a1cdc08787ff13ca160428d81fd042e021c45384f509e613ac48e8dbf08a6243c4978d2307de174448c82bf0732128c6e3832506ae0e8c493410f81f2043445384f509e613ac48e810f0f4636fc229890f0e6e24bc48e831b10c20fbc1d986db0142)))) (q (q (ReplayFast.packedGroup 6 0x5d40198c47003a318202bc003034a2a1a023c131021205bc191404182620a3c103827313e6020c11780410292106409882bd051101060988273051204c4147820713e609cc117800f04f2049c2c9808f008204440718145057900a60148ad2807f0d4c0d840298262069403b4007878a00fc1e680290232001a014c3cd078a0d3c014403f826204442ef83cd078a0f2c023803f0126239421a8056812704c4010802502fa0f141e583d103320c8c219843511e20264645403f8a2a00fa02ccc07181e03f4573403f826200840be83c50222177c0dc8433086a05ac01f81550e12110c5e640578e521a8447586cd115e041c3f64047878a011c33a813102220f342ef817d078a0f2c010843302c20df40a88057091e0fb438c87f90766201a02bc37d07c610140aa81c10126301c07e8c0e808f04c408885df078a06e421980238d42141c28488e7091e1fb2003c00706aa02b2003c357136e2c8c1ad8a83000e04c4011805709ee13cc0e781cd02220722011c0590261001e42983c50012001c04a804700460d6a023c853079a0f141aa8029823202b2011c0290046011c0e7c4810645071e5858c6b034a31ca0c1c17d0305013e031804e830703040c141c58992296c02fc49d0992017c671842c838731d45d283af18e1070604f83d7186d06fe0b68172837b31840d28c6280430e64010804b07322852022cb33155e03f402241b9878a19d2010ca150042249200ac155002906be28486f8809f05f402741ad80c605f41ac41a9939e142447e41a7968e03f433f402785ee009a0d2c2ed004d0686175802683330e1c0134191871a009a0c2c3ad068103461dc80d083070eec0684181878603420bec3bf01a105b61de80d0829710640d64143800a297209fc005052504060028100823b00146fc411b886a167a067c4c5019d02361d2808c820b001424440fb800a37b207bc005048503c60028d3280b700140c1402f857200ba005c00b00b503be002813e81cb00140ed40df800a03ba06ec0050af1034e1488d9e819734b40d440bb81962b4205cc00519a102c600285c0812b0f2c04a40a9800a03c2053c005042501261d282ca808b01140248b41034a2d22024c049017502661728026812705443aa8143120101de5e084e1178501d628a802480a304a4028404597ae2cbc0d38be28043008403a804514aa282c2f7854300ee0344546809280ef179451e4075947a009c15f82c512c501be67b80c9081a172c2428d36808b10142fb8438804328f42028021027a01d42018141141a003c072826b07f6359a010ca15026e04f403a802102822832010c45f147a00840d080d1013219bc1948027058a29546d7807f08ce08d44418199041201bc03b8e0b008a3512049cd9300dd01de05c811a80eb02e466a406f817232d2032c0b90729018e19880d080c307a43fa405d8ac62622028cd7102b1013e1db80d0808708e416a8864807314244df40378582009a01ac383004d00be1a886708037009c15f83db0b56157c0a081d3000a1014017801b006a0dfc1f384e1074e0bcc17c8bf516fa0b6401c8311062604d401b804306da2fca021ca1b173e037c08c4037800a07540ef8180806b00140a08027005e006c2028037037210140a08027057e0f6c2d5802f000a006c01b844f0abe028c13884df03e2171401a859f02ca0abc2b1852905de009455f8ae703da079c03780f6806b009c2e281d3057e0c441898315026a00d4157856305de00940f38005030a0bd455a8abf155a0da4037806500ea286c0828ac915ba037c14180c0806f074c0028bf1014609c426f81f10cfe00d60b5815b02ca0ae400480e905bd00be0138141080a10f40178acd176a0bbc5db8035074a387a01ac02f028200145d78027159a2ed41778bb716ea101421e8481175a2ee40ea8439159e10ac01c8479083a074c1d5834d00a205f40fd8043176100be202843d090211e421c841d004e0afc1ed80b90b56157c0a081d3002a001401782f9007200d401b80a907562fd45ee83c116fa0d340ea842b085201440c881fb17d6010e52e8e51012500de21e8035000a2fc4051803710ea0c7416c403790ba303a01ac3e7064200dc607402f804e001401782ef17de028c01a8321180e00de16c86290d8d00d61bf833b10ea2174603402f86fe00140c1815d0ac60c7449b401b959a2ebc5da84e105de2eda00ac005004e0504161840f0be2154c00d8185030605742f7854105f20dfc0f18305006e156c2a18405002a10e421e8adf05b200d40b6802e806b357c43a402f81a2364c2fb88ad131d005601381410586006c56f802702820b0c20785ef0a82006c17c80050be2154c0c2818303a2057417a803503c60c1401b855b080a074c56d84df02da00941128219023a07ec100814b05ba2b8c00a8509056e017430281af08ee2ba200dc141004e0c141618005080a010c177804f005e006c270877f17da120405882d8803710140a080270586103c2f88005009e00bc2a9818102ba00e421e848117d22f740ef80a7015214a45678b7b01f6073c00d402f809e050401382c3000a010c01c802f080a018c5f684e1087210f420e8479014e02a46018b6517662dfc0ea80fb00de01dc030801b06d60dbc27e81fd0dd611d2031c1e3009e0c14202859f00c610e42708167078102c61d1832280c7) (q (ReplayFast.packedGroup 6 0x9d400e81110252059c155824c803b000c66b8500801f035433a4003803a000c06a8041020e019c00780610645003e00782c903f20554384802f17ba13b44754061879e0a6423280e5026900be00782c903f205543848d9d17b9007628a809f003a029406d401d8006007404f8103004a03541bf80670a2223d407c8141005d00760b78003820e010400280030646012c072800f00c205540ca81450302012c360801d01c2039c0554061820e000c09083228007000c02083cf020e03940a280f50552003c0258155000a039404f806102ba05a400480eb03560e6c05f80290e061c3c3eb810509410186007804b02aa0f82001c041020e03d4020816b000a03940bc80030552027c1bf81f901620f04381870f086e10640af8061016e31240d28c468083027c05281070082012c0338147013a07dc191846102d6027c00783c101d602d2020c005020e027c1bf810302c205f40c180db019a209c020897a819b03344f68074830700fc06d417d801e1a820b7c00f01aa2a220b0c07f028f041c08c80aa820f024c04f40bf837a2c0a04fc005020e02fc240831f013d02fe0fb8161017e10dc20c83c1028e05840b540bf82de071a053c3370fc1027e053800f013e012c06a80bf0932038c0b7817d02d600cc2cf800710a605641e0417d863a027e0b080a7064605bc2a28183029605f404f843708220a741c0846918ee03f4587418382de0b4421b417d8296253c0c8897e814f058433a8481017e038c3128d2b014d05c6282890082df05bc583808718cd05be0d080fd1609053604782810f15052e01a87d28167095c0a5814d016602da0b2c00d0012063c0cb83d881670694059404380860b54403416180ce03543fd412d855e19fc07e81a115bd01160968cd9008905360d0808715fd052e57e8c5501fa315a041c3d107ae020a065c419019504c63e780f90fad046e08d813082930714098405f80be04c205bc0b7026102ce059813081d303a40984147953e04c20a2ce59026104be3bf81308247310409841119ade04c2084c5d90261041e513813082070e8409840f389be04c2075c4dd0261038e266813081bf132409840d5886604c2069c4e1026102fe1448130817b0e8c098409184e204c2042c98907a625ea03dc4191c4501ce0988431059d006607f8d2900e602f2009c131074e001c23180bf003200240a380d4801704c40348437001617cc1d183c509d2013c06f845700f602440428499093638241ab80d303ee005c00940df82620f141d18021022610dc27484df01460d74168814b03ee05ac2b185fc80d301a4440813080d319d40988007099201ec03483e881b302140c140d585220622009c01302620e9c010800501aa04c421a80d916022bfc56183690bf9036609880d901fa106426f812f0cfd0366098841909be04bc5a340d595f6312c07e8c48818f2b6407e8be2814b0e9c09840a18262114c2ce409582aa03ac00b81f917cd024e1d48130810704c433a8435136601ac350808301260afc092893d07960e9c2ef843306ae20b44da83251545024e09880830042260c03586a10cea10d44d985df086620b44da83db0e9602640af85f50ae9020e098806b0d4211fc33a843513661f4c07c8083028211ac3788123127a04cc2f785f10a8e156c6a98219105a121c26682710d160d12041c1310cea10d44d987d301f201ac3508677026210d44d988ef009a10cc4da40778cf201dc3508131086a1ef41e2843306421e6c09281310f7e10d43de878b01421db41be8151194a05cc2f380d50ee501de35186a100ee020a047c5091b6d020e09880a100420f141d183e9011e0d5c42987c70146024c21a84810b3e05640414093886e07dc20c816b0781023e0988021013a126414480a306ba052c04781f7018e05ac2b1408f8262120408d808382d214242b1802480ef04c42188131086601da03dc645026101de098807709920e9c00386a114a201e42cf83ff1acd01e609883a7000e399405183e880d3028c034407782620284191406b826209cc00740419452291201fc00501f2040a017cdad195d00a65f78bed034a2b6a013c1ff03fa1f8200ec02900f5003e00780050262009c00e81db16060104264803f19b205940ad8431041208cc01781bc808305ac01fc003003a009c0f880b0803b00741544027801e04c40138431026200fc0138435003a0014381804103f2053406f80d8808304c4020801d10de04443e78191007e05ac0988005000618940ba83a103663122033c431026100fe013803f151614640798066807f04c40138435003a00140fc870f007e2bea033c131004e10d40208322804f04c400e8041004e3a3438140278262288c098801d0fae0104088878d098621bc0cc841d03660fb43e780f9064e0d142e3851b0a6614dc205802702e215d2030c1eb00c101060988041001e00740028a530f1a04441d48a510f9e132401a81b318e5015e02b80671626021c63e40678342069458a405798f62c4407e8c78808304c41d4800f003a0aa40028b0318ca03f4631403f83d607a40c5403380f204c2014c5b1034a070a00ec131008213a4103828f09c208bc24684dd007e0014052800f0416000c1bf801d0052019c23d8a8f189a015c5628285160e2c0c1b6806b0065019e00782ac803b003c5c98b05177e31b4633836d00ce) (ReplayFast.packedGroup 6 0x18c02b878d03320f4458f8c87034a322a018c03110de0f1405e83e9002e00c4437803d001602f401081b3078a0d7421b816b083207dc157403d804200c4437800b0e06012c3eb83ed00d605340d9878d09860c840218125080e179c2f885170ab61084000802702820102018c2a9003a00f40188343017a005c0d68d21012e01346408c83075e2ea2026c0650b9e33a402680fd18fe2e546f48b6e809b2c5c5638de9157900f608980318042007424f8024803b007401482a9005a018c0d6812301b100b60418b17190603f463f401d855202f41c7400381aa00046d8801d00d6000c000850900461e0c04981fd05c205042c081430a3623ec207840301f2049406d82cb11650076000800300d614243c1872d05c2160428d802314ae049419088b28007175c00080d50a121fc2000c01d001a00a4018846f08da1074000804b10721d14035806103ee069a000c031001a1074016841d001a007421b800100aa00a4229806b007a000c00380a100be055402881bb1a0d000e006801d00d6107421b802900da388c02681750902000a036c41d001a007421b8453007a017e0148481034d0136695815501460aa402b8131185a03f4617402d8a121fca00ec01d001a00c4237846d005a012c3fa88390e8a01ac3b4813b0e2a352415487dd05420262016c01d001a00c4237802d105e05040358568805b00740068031083a00b43f7806b022a100c051816905521c7c04c402d803a00340188141005a01ac08a402d883a100c0518169055201ac0a68098803b023c035841d08da11bc018800d1a5600a4030804b02aa00743f9882f0ad200b402f82bf00f6046c026800703361f6a02fc87b024a03e4401880d000e02740ab85ea805b20bc20e8d2b02b200b443d812501f2200c165880c803b012c6968155083a34ac02a802909ca100c051805f00da0aa402b887b003a04c2030c0290fea10dc41c8413083203140c381b7024e0184001814f03d21c52047c00d083a05ac04740999626107c577408f95aa107c5704061826e1da40a980610ac1016e00687f4806301ac284803108da1e1c23785690093012c3c08239097a107406180490e0a100c05181690552023c3b780f70052162c61585370aea03f45774049809608e420e81a301e20b8c09e81550132069407e8025005200845e58c011b0a05a2018c50900622a8c014803103fa0c9402d80db000e0d641ab807f057e32942f8855b0091016e02a802900620fb4193802506f2179c02d8ca4810f058c043405b804203e406d403188de11b40188509015223d44798453034607f410b8239083a00a40aa84a10082057c2c0857b0f6a161c02d811d019e078c3eb816502d2069a054c50908de11b40258447120500c6237846d08e61424018804b12061cc40628d49030e022c42b85af1456033a018c23902be07f425e841d11e61cac2018169014621443eb80f704a6162466481d7010e03bc05487671a3e04e40c3818d01fe219c2b383eb0062183a054c72b11e608e405182a90fae2e22051c2ad16c5000e0598002800b00140ce409f800a054204ac00513d90246002888a811b00142354089800a0982043c0051aa501e60028e0080e70014097406f800a1ac2036c19300050186002896c80bf08ac001405581e6000a024c0050435011600282208083001410c4033800a0912014c0d30005005e05180028017035400581490052002400b8179023100a606a8323002f000c00580a30051002e001806701a6002c0f882d901660244156805701b6005c01b80f909cd005e1bd804105620092005c00301a60dec00180d500ce034c085806b002e01ec00581f50066011403984d5009200d42508c05181e0db45c1404980d6006c22440458b7a1364226881c806701ac0128513130a006c3d3400b8006005c1888033062604d40338d8501a6113c06a82bf012201ac06f8299033605fc060821501a20aa40c2810f07d601141c780db004a002c371404580da05343e787d7010202ea00bc00301460244035806701a6005c08c83c7008a066c154805704f604c4036814d0f9e020451940458006035406981f5016601cc26a83f901f2010601a8c850b1a321a00bc003012200cc06a806701a6045c0bc81f701ea0ab4059805704f6005c098814b191100ce02f8002805f012c33c402981d21f1a00ec00706b900360488002801701ac33c800d001e020407c806e8013000c0fc80a50012002c01480b28017000c00480a5000e0244035801d082a00bc2f9809d026a0a6c282800a805f16e400ec06b01da01ac2cc8009003a00a62828016803b02940fc80c717cd002600485f30ce9002631e8009000601ac03b878f012200743fa8d650b0214d447586d5116a072c03c40098006001403580770f1e024400e87f511d6242c09d80a503f201240048055011a0554655819d057e0114096401d8006024401d878f00d601dc0528011800a35942c087b503d204ec28481fd00d604fc64789cf00ce02544e280870339003e2848980801b19e4284851302822712001c09f0126003c04f81031b56000c04f8437090202240ed801d014a038c1bf831d006600a41e080a91442059c0d58101001a00440c2802f00822c1c58480b708820c0c2b5811e8083000c04481a502f63122017c00301122c140bd8c46803b000c071808903b6))) (q (ReplayFast.packedGroup 6 0xa002c00700360024000800d001626fc41b80f903fa07840a081430b0200144e5851b0eaa139409981791289002e2848008800f006c0048013000e002c00a8001035d000e001896a8017004c004801701aa002a00bc01b002b020401f4013801e002400080d50071002e28980128013006c00480150016005c001814101b6035407c808d0daa04ac0378856802f002c00a800111fa000448085070642239a005c0030012036c07c801b0012005423c8141081e17c42ad84370016005c001814101b60b84022807f010227dc00c4017800611e421b800b0012006c0a0840f0be2156c2aa80fb002a0c1406d81f902aa011404080170e3604ac35440178006036c0f581b500e62eb40c8801e802b000c004801501b603e400d8141081e17c42ad850505c200c200ac0030012036c000801b01f2005400b88fd0052002c04689e30da9005e004800301b603e4000801b01aa003403880170fe2067c002872c802f000c06d80f90002006c04686d0802b0c8c000801501aa239a00ac0d500021642004c00111e203540074001801a005c0008009002a00743f7815f083a10dc0b581d9033e26ea00ec0170002002420e804b00a60074006816b00561fd200ec00d002e000400e809d194100760048017000200741e4802c803b012c029841d0472057c0b580268003008400b801d0036002401180030002012c02a802902be08e406d841d006605ac6a48c39006a0094282800301b61b54481807907e20de42bd40338006012c0af84c501b6141436a808b0102094a011c0030042012c00e800900360aec48580dd088e241a010c003002a002400d801d01b61b3c04080790b0214dc2c185470006036c47c800102be1314011401d8012005401080090096003402d85050ff1006600686b48013007400480190a12012c73f401d802e003400c804b083a014c0b5801d0057057c013c1d9076a0c8a00ec51300320034284804b1081006628480190012005408486f4803300544dd40098032006c00b800d003a144c01d800300aa00a406d8081098a057c03c809b04a615ec0048d4913aa0fc46ab8379096d008e211842709060d1c0d08348803b006400a800e8033000c06d801b0102005c00a804b0a12003441981fd098a057c03c82530af6160c14f87d70b0e151c0198019136604340df8941006e032200cc00301b601e42c1853d0102025433980190322024200bc01d0036008c013800d002e00ac35a839f0da900ae013801b0bc6005c00e800d0a121aea00bc0030036009c09d80db010201142c087b5001a008c00b81e9191e142401540178006006c01380db001a008c01e80170ff100f609d8081008a160429b84bd000214143fa81fd02be384c05c84270906069404440278f1e008e00a804b196e000c00e800d002a012c06d801b004612f4000802703d21fbc367815f1aca384c04085810b06120c29b854701120d1c0d08426804f003402580150036009c3f7815f1aca205c08e40278036005400685090047012c011401d801a009c3c7801d0036009c2ea8017883a0e7c00b4027803a005400d804b0ea2008e47c85e310650076284801d0046012c00688a28047005400e8021801a1fba00ec001083a08e40af8509003a0554250816b179d007600d8015003a0004284823900960084709839f07e200244818455008d0086025878e803b142428280cf0b1233246b2872b00961cc200ac007001a006c01380810042005435d85090d690056010801b003a1fe400a812b014d0056010801d0ff200f400d8405100e0cdc3f0851509d20b340cf8014803b00f400d81410042107400e82c70a1201bc01187c908fa05da00ec04100420072020c03d083a0c84011403d804200f402d8509005d00f601085050ba900c600687f8805f0034420402780362f6400d81410be2156c0224021803603e41f68141010d007628487e48037006c33d801d009602ba00ecd3b0cf200340018027004200743d080f901aa1efc202801b0eda057c01785e70b0e155c3b9817302d61734578402f8006007406a87bf07da1e8407c8406804f000c06a801d0f7e0fb43d080f9080e000c06a801d0f7e00343b684c502be00841f687a101f2006c2f385ef0b0e145c2a38557084a1dcc07e81731a2a05b43504021803a0354006809e803b142400dc02f0f16006c33c80d50f0600340248760803719e42b480d50f061e14001878101b603e453a85e70a2e0fbc6d9800d0ec1005e48589cf0bc61d72009c5090dfd00260c58955111d001e06d80038052001c004801d0042004c0b98003009e01ac0aa802901aa03b402c8083038200940428509004a003440d8a4f0e7d000e0098321002600a406a801d000e05cc004800d00d60084089810b002e39942cf816903e601dc0aa800300360172001c0030a12128401340138052001c0048069086d002600e84e9009600246508012805b14443f6400f801e153200ec00d0039009e5748c0901fa304200ec027003a00c41ef82a90042029400b81ad005a01d2013c0270a0e00c2013c03107be009c6d587d6804f01ac0a68027003a01ac0a680210f1a002c38184c3014a005c0d6814101ad00760528031007a008400e8074807b013c01880210f1a0f4401e80ad006200843c681991552015403583510196056c438403d800e00c4154802106ae) (q (ReplayFast.packedGroup 1 0xc03380010a2605c2001c00301aa003c003801b0012001401485090a2619d403e878f002200ba002c5090a261a34707802e8007002400080050a12) (ReplayFast.packedGroup 0 0x6b0002000c02580670352))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20951 : (runProg 6 (evenMask 217) (s20951,get4 s20951 0) p20951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h64 h68 h75 h76 h84 h96 h100 h103 h104 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s20951 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1245 57),(R Z6014 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2550 121),Z7542,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩,⟨⟨Z459,Z5575,Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),Z6500,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7783 u101 101),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R Z4551 u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5646 u96 96) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1894 u39 39),(R Z6835 u68 68),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3231,(R Z5056 u127 127)⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5800,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z2243,(R (R Z7208 u75 75) u99 99),Z2243,Z2243⟩,Z3568,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6100 u119 119),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2634 u52 52),(R Z7590 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨(R Z518 u12 12),(R (R Z5594 u96 96) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1557,(R (R Z6652 u99 99) u119 119),Z1557,Z1557⟩,(R u121 Z2960 121),Z4715⟩,⟨⟨(R u1 Z823 1),(R (R Z5686 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2070 104),(R Z6903 u75 75),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3337,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5829,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u76 Z2278 76),Z7322,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5507 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z6252,Z1358,Z1358⟩,⟨Z2735,Z7639,Z2735,Z2735⟩,Z4259⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5611 u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1723,(R (R Z6751 u68 68) u75 75),Z1723,Z1723⟩,(R u57 Z3031 57),Z4975⟩,⟨⟨(R u20 Z879 20),(R Z5742 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2131,(R Z6975 u99 99),Z2131,Z2131⟩,Z3425,Z5290⟩,⟨⟨Z1114,Z5858,Z1114,Z1114⟩,⟨(R u126 Z2382 126),(R Z7446 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707,Z5413⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5531 u100 100) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1401,(R Z6400 u119 119),Z1401,Z1401⟩,⟨(R u126 Z2815 126),Z7733,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4443 u96 96)⟩,⟨⟨Z682,(R Z5630 u96 96),Z682,Z682⟩,⟨Z1763,(R (R Z6799 u68 68) u99 99),Z1763,Z1763⟩,(R u116 Z3117 116),Z5027⟩,⟨⟨Z943,(R Z5773 u127 127),Z943,Z943⟩,⟨Z2189,Z7082,Z2189,Z2189⟩,Z3512,(R Z5314 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5962 u68 68) u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2461,Z7514,Z2461,Z2461⟩,Z3754,(R Z5430 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1270 121),(R (R Z6026 u68 68) u119 119),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7551 u99 99) u119 119),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z476,Z5582,Z476,Z476⟩,⟨Z1495,Z6536,Z1495,Z1495⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7814 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4619 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5650 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z6842 u68 68) u101 101),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3268 62) 64),Z5201⟩,⟨⟨Z1032,(R Z5806 u127 127),Z1032,Z1032⟩,⟨Z2248,(R Z7218 u75 75),Z2248,Z2248⟩,Z3574,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1326,(R Z6172 u75 75),Z1326,Z1326⟩,⟨(R u116 Z2643 116),(R Z7596 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3875⟩,⟨⟨(R u76 Z591 76),(R Z5598 u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z6692 u111 111),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u121 Z2964 121),(R Z4924 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5696 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z6949,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,(R Z5240 u96 96)⟩,⟨⟨Z1082,Z5833,Z1082,Z1082⟩,⟨(R u76 Z2287 76),Z7366,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3651,Z5388⟩⟩,⟨⟨⟨Z268,(R Z5511 u96 96),Z268,Z268⟩,⟨Z1372,(R Z6268 u99 99),Z1372,Z1372⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7690 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4303⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5617 u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1734,(R Z6765 u68 68),Z1734,Z1734⟩,(R u121 Z3046 121),(R Z4982 u96 96)⟩,⟨⟨Z899,(R Z5752 u127 127),Z899,Z899⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6985 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3445,Z5296⟩,⟨⟨Z1126,Z5864,Z1126,Z1126⟩,⟨(R u126 Z2390 126),(R Z7494 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713,(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5549,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1409 20),Z6412,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2826,(R Z7742 u101 101),Z2826,Z2826⟩,(R Z4463 u96 96)⟩,⟨⟨Z686,(R Z5634 u96 96),Z686,Z686⟩,⟨(R Z1791 u39 39),(R (R Z6805 u68 68) u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u126 (R u121 Z3157 121) 126),Z5036⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5781,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2198,Z7097,Z2198,Z2198⟩,Z3522,Z5324⟩,⟨⟨(R u20 Z1193 20),(R Z5972 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7521 u119 119),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3776,(R Z5434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5472 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z6044,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2589 116),(R Z7563 u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3837⟩,⟨⟨(R u76 Z481 76),(R Z5586 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1535 126),(R Z6600 u119 119),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2952 121),Z4659⟩,⟨⟨(R Z779 u12 12),(R Z5663 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1961 104),(R Z6848 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5209 u96 96)⟩,⟨⟨Z1054,(R Z5815 u127 127),Z1054,Z1054⟩,⟨Z2256,(R (R Z7245 u75 75) u111 111),Z2256,Z2256⟩,Z3591,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5497,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1337,(R Z6200 u75 75),Z1337,Z1337⟩,⟨(R u116 Z2694 116),(R Z7609 u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),(R Z5602 u96 96),(R u76 (R (R Z597 u68 68) u75 75) 76),(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨(R u64 Z1615 64),(R Z6720 u68 68),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u126 (R u121 Z2998 121) 126),Z4948⟩,⟨⟨(R u65 Z853 65),(R (R Z5706 u100 100) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2115 121),(R Z6953 u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373,(R Z5244 u96 96)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5838,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7402,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661,Z5397⟩⟩,⟨⟨⟨Z290,(R Z5515 u96 96),Z290,Z290⟩,⟨(R Z1391 u75 75),(R Z6292 u119 119),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2770 u101 101),Z7701,(R Z2770 u101 101),(R Z2770 u101 101)⟩,Z4343⟩,⟨⟨Z657,(R Z5621 u96 96),Z657,Z657⟩,⟨Z1755,(R Z6782 u68 68),Z1755,Z1755⟩,(R u121 Z3059 121),(R Z4986 u96 96)⟩,⟨⟨Z910,Z5759,Z910,Z910⟩,⟨Z2171,(R Z6994 u99 99),Z2171,Z2171⟩,Z3456,(R Z5302 u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z5868 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2402,Z7502,Z2402,Z2402⟩,Z3727,Z5422⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5559,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z6440 u111 111),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2838,(R (R Z7748 u99 99) u101 101),Z2838,Z2838⟩,(R Z4503 u100 100)⟩,⟨⟨Z695,(R Z5638 u96 96),Z695,Z695⟩,⟨Z1833,(R Z6810 u68 68),Z1833,Z1833⟩,(R u126 Z3205 126),(R Z5041 u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z5787 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2210,(R Z7145 u99 99),Z2210,Z2210⟩,Z3531,Z5333⟩,⟨⟨Z1206,(R Z5986 u68 68),Z1206,Z1206⟩,⟨(R u57 Z2518 57),Z7527,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783,(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5479,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6060,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u116 Z2602 116),Z7580,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3858⟩,⟨⟨Z486,(R (R Z5590 u96 96) u100 100),Z486,Z486⟩,⟨(R u126 Z1546 126),(R (R Z6632 u99 99) u101 101),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2956 121),Z4683⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5671 u100 100) u127 127),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R Z1975 u101 101),(R (R Z6856 u68 68) u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3321,(R Z5221 u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5822 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2271,(R (R Z7262 u75 75) u111 111),Z2271,Z2271⟩,Z3596,Z5371⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5503,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1341,Z6236,Z1341,Z1341⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7629 u119 119),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z4231⟩,⟨⟨Z609,(R (R Z5607 u96 96) u127 127),Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z6737 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3021 57),Z4964⟩,⟨⟨(R u20 Z866 20),Z5730,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u121 Z2123 121),(R Z6965 u101 101),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,Z5266⟩,⟨⟨Z1105,Z5850,Z1105,Z1105⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z7410 u119 119),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3674,Z5401⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5519 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1395,Z6360,Z1395,Z1395⟩,⟨(R u126 Z2807 126),(R Z7709 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4411⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5625 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1759 u100 100),(R Z6795 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u64 Z3090 64),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R Z914 u84 84),(R Z5767 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2185,(R Z7002 u99 99),Z2185,Z2185⟩,Z3471,(R Z5309 u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z5872 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2425 u39 39),(R Z7506 u101 101),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3738,Z5426⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5565 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z6468 u99 99),Z1461,Z1461⟩,⟨Z2878,(R Z7769 u99 99),Z2878,Z2878⟩,Z4531⟩,⟨⟨(R u7 Z707 7),(R (R Z5642 u96 96) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6819 u68 68),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R u126 Z3210 126) u128 128),(R Z5050 u127 127)⟩,⟨⟨(R u20 Z981 20),(R Z5795 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z7203 u75 75),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3550,(R Z5342 u96 96)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5996 u68 68),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2542 121),(R Z7532 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3792,(R (R Z5442 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5460,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),(R Z6016 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2551 121),(R Z7545 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3809⟩,⟨⟨(R u76 Z469 76),(R Z5576 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1476,(R Z6508 u99 99),Z1476,Z1476⟩,⟨(R u57 Z2945 57),(R Z7791 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4575⟩,⟨⟨(R u7 Z720 7),(R Z5647 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1897 u39 39),(R Z6839 u68 68),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u64 (R u62 Z3265 62) 64),Z5193⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z5801 u127 127),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z2244,(R Z7211 u75 75),Z2244,Z2244⟩,Z3569,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5486,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1316,Z6108,Z1316,Z1316⟩,⟨(R Z2635 u52 52),(R Z7591 u101 101),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨(R u76 Z584 76),(R (R Z5595 u96 96) u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1560,(R (R Z6664 u101 101) u111 111),Z1560,Z1560⟩,(R u121 Z2961 121),(R Z4719 u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5689 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z6905 u75 75),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3339,(R Z5237 u96 96)⟩,⟨⟨Z1076,Z5830,Z1076,Z1076⟩,⟨Z2280,Z7354,Z2280,Z2280⟩,Z3644,Z5382⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5508 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1363,Z6256,Z1363,Z1363⟩,⟨(R (R Z2740 u54 54) u61 61),Z7652,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4263 u96 96)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5614 u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1724,(R (R Z6753 u68 68) u75 75),Z1724,Z1724⟩,(R u57 Z3032 57),Z4977⟩,⟨⟨Z882,Z5745,Z882,Z882⟩,⟨Z2136,(R Z6976 u101 101),Z2136,Z2136⟩,Z3427,(R Z5291 u127 127)⟩,⟨⟨Z1118,(R Z5859 u127 127),Z1118,Z1118⟩,⟨(R u126 Z2384 126),(R Z7470 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5540,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1403 20),Z6404,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2816 126),(R Z7734 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4451 u96 96)⟩,⟨⟨Z683,(R (R Z5631 u96 96) u127 127),Z683,Z683⟩,⟨(R Z1764 u100 100),(R (R Z6800 u68 68) u101 101),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z3120 u128 128),(R Z5028 u127 127)⟩,⟨⟨Z958,Z5777,Z958,Z958⟩,⟨Z2193,Z7084,Z2193,Z2193⟩,Z3515,Z5319⟩,⟨⟨Z1182,(R (R Z5964 u68 68) u75 75),Z1182,Z1182⟩,⟨(R u64 Z2464 64),(R Z7515 u99 99),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3756,(R (R Z5431 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5468,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1271 121),(R (R Z6028 u68 68) u119 119),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7553 u101 101),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩,⟨⟨(R u76 Z478 76),(R Z5583 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1496,(R Z6576 u99 99),Z1496,Z1496⟩,⟨(R u121 Z2949 121),(R (R Z7827 u99 99) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4635⟩,⟨⟨Z758,(R (R Z5651 u96 96) u127 127),Z758,Z758⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6844 u68 68),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3275 62) 64),Z5205⟩,⟨⟨Z1044,Z5809,Z1044,Z1044⟩,⟨Z2250,(R Z7227 u75 75),Z2250,Z2250⟩,Z3577,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R Z6176 u75 75),Z1328,Z1328⟩,⟨(R u116 Z2648 116),Z7601,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3881⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),(R Z5599 u96 96),(R u76 (R (R Z593 u68 68) u75 75) 76),(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R Z6708 u111 111) u119 119),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u126 (R u121 Z2992 121) 126),Z4935⟩,⟨⟨(R u65 Z847 65),(R (R Z5697 u100 100) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z6950,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,(R Z5241 u96 96)⟩,⟨⟨Z1088,Z5835,Z1088,Z1088⟩,⟨(R Z2289 u100 100),Z7398,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3653,(R Z5389 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5512 u96 96),Z269,Z269⟩,⟨Z1378,(R Z6272 u101 101),Z1378,Z1378⟩,⟨(R Z2745 u61 61),Z7693,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4311 u127 127)⟩,⟨⟨Z652,(R Z5618 u96 96),Z652,Z652⟩,⟨Z1743,(R Z6769 u68 68),Z1743,Z1743⟩,(R u121 Z3047 121),(R Z4983 u96 96)⟩,⟨⟨Z907,Z5754,Z907,Z907⟩,⟨(R (R Z2162 u46 46) u58 58),Z6988,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3451,(R Z5297 u127 127)⟩,⟨⟨Z1127,(R Z5865 u127 127),Z1127,Z1127⟩,⟨(R u126 Z2391 126),Z7497,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3715,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5550 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1412 20),Z6416,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2827,Z7744,Z2827,Z2827⟩,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨Z689,(R Z5635 u96 96),Z689,Z689⟩,⟨Z1820,(R Z6807 u68 68),Z1820,Z1820⟩,(R u126 Z3197 126),Z5037⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5782 u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2204,Z7129,Z2204,Z2204⟩,Z3524,Z5325⟩,⟨⟨(R u20 Z1195 20),(R Z5976 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2507,Z7522,Z2507,Z2507⟩,Z3778,(R Z5435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5474,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1280 121),Z6048,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2590 116),Z7568,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3840⟩,⟨⟨(R u76 Z482 76),(R (R Z5587 u96 96) u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1536 126),(R Z6602 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2953 121),Z4663⟩,⟨⟨(R Z780 u12 12),(R Z5665 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1962 104),(R (R Z6849 u68 68) u99 99),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 (R u62 Z3279 62) 64),Z5216⟩,⟨⟨Z1056,(R Z5816 u127 127),Z1056,Z1056⟩,⟨Z2259,(R Z7249 u75 75),Z2259,Z2259⟩,Z3593,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5498 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1338,(R (R Z6212 u75 75) u101 101),Z1338,Z1338⟩,⟨(R u116 Z2697 116),(R Z7614 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4191⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5603 u96 96),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u64 Z1616 64),(R Z6721 u68 68),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z3018,Z4952⟩,⟨⟨(R u65 Z856 65),(R (R Z5707 u100 100) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),Z6955,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R Z5245 u96 96)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5842 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7403,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663,Z5398⟩⟩,⟨⟨⟨Z293,(R Z5516 u96 96),Z293,Z293⟩,⟨(R Z1392 u75 75),Z6308,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2800 126),(R Z7704 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4359⟩,⟨⟨Z663,(R Z5622 u96 96),Z663,Z663⟩,⟨Z1756,(R Z6783 u68 68),Z1756,Z1756⟩,(R u121 Z3060 121),(R Z4987 u96 96)⟩,⟨⟨(R Z911 u84 84),(R Z5760 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2177,(R Z6995 u101 101),Z2177,Z2177⟩,Z3458,Z5305⟩,⟨⟨(R u7 Z1137 7),Z5869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2404,Z7503,Z2404,Z2404⟩,Z3733,Z5423⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5561,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1436 76),(R Z6448 u119 119),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2843,(R Z7750 u99 99),Z2843,Z2843⟩,Z4515⟩,⟨⟨Z701,(R Z5639 u96 96),Z701,Z701⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6811 u68 68) u99 99),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u126 Z3207 126),Z5045⟩,⟨⟨(R u20 Z975 20),(R Z5788 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z7149 u111 111),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3533,(R Z5339 u127 127)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5988 u68 68),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7528 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784,(R Z5439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5480 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6068,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2611,(R Z7581 u99 99),Z2611,Z2611⟩,Z3859⟩,⟨⟨Z491,(R (R Z5591 u96 96) u100 100),Z491,Z491⟩,⟨(R Z1547 u96 96),(R Z6638 u99 99),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2957 121),(R Z4691 u127 127)⟩,⟨⟨Z811,(R Z5676 u100 100),Z811,Z811⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6860 u68 68) u111 111),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3323,(R Z5222 u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5826,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u76 Z2272 76),(R Z7268 u75 75),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3613,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5504,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1347,Z6240,Z1347,Z1347⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7633,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z4239⟩,⟨⟨Z623,(R Z5608 u96 96),Z623,Z623⟩,⟨(R u65 Z1695 65),(R Z6738 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),(R Z4965 u127 127)⟩,⟨⟨(R u20 Z875 20),(R Z5731 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u121 Z2125 121),Z6967,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388,Z5274⟩,⟨⟨Z1107,(R Z5851 u127 127),Z1107,Z1107⟩,⟨(R Z2346 u101 101),Z7412,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3675,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5520 u96 96) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u20 Z1396 20),Z6368,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2809 126),(R Z7714 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4419 u127 127)⟩,⟨⟨Z679,(R Z5626 u96 96),Z679,Z679⟩,⟨(R Z1760 u100 100),(R Z6796 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R Z916 u84 84),Z5769,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2186,(R Z7003 u101 101),Z2186,Z2186⟩,Z3472,Z5310⟩,⟨⟨(R u7 Z1145 7),(R Z5956 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2426 u39 39),Z7508,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3739,Z5427⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5567,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6472 u101 101),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2887 64),Z7772,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4539⟩,⟨⟨(R u7 Z710 7),(R Z5643 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1876,(R Z6829 u68 68),Z1876,Z1876⟩,(R u64 Z3219 64),Z5052⟩,⟨⟨(R u20 Z982 20),Z5796,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u111 111),(R Z7204 u75 75),(R (R (R Z2240 u75 75) u99 99) u111 111),(R (R (R Z2240 u75 75) u99 99) u111 111)⟩,Z3563,(R Z5343 u96 96)⟩,⟨⟨Z1235,(R Z5998 u68 68),Z1235,Z1235⟩,⟨(R u121 Z2544 121),Z7535,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801,(R Z5447 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1265 121),(R (R Z6018 u68 68) u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2560,(R Z7548 u99 99),Z2560,Z2560⟩,Z3821⟩,⟨⟨(R u76 Z470 76),Z5579,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1481,(R Z6524 u111 111),Z1481,Z1481⟩,⟨(R u57 Z2946 57),(R Z7799 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4579⟩,⟨⟨(R u7 Z722 7),(R Z5648 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z6840 u68 68),Z1924,Z1924⟩,(R u64 (R u62 Z3266 62) 64),(R Z5195 u96 96)⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5804,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z2245,(R Z7216 u75 75),Z2245,Z2245⟩,Z3570,(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5487 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1320,Z6112,Z1320,Z1320⟩,⟨(R Z2637 u52 52),Z7593,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩,⟨⟨(R u76 Z585 76),(R (R Z5596 u96 96) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1566,(R (R Z6672 u101 101) u119 119),Z1566,Z1566⟩,(R u121 Z2962 121),(R Z4727 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5691 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R Z6906 u75 75),Z2083,Z2083⟩,Z3341,(R Z5238 u96 96)⟩,⟨⟨Z1077,(R Z5831 u127 127),Z1077,Z1077⟩,⟨(R u76 Z2281 76),(R Z7355 u99 99),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645,Z5383⟩⟩,⟨⟨⟨Z247,(R (R Z5509 u96 96) u100 100),Z247,Z247⟩,⟨Z1365,Z6260,Z1365,Z1365⟩,⟨(R (R Z2741 u54 54) u61 61),Z7688,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4291⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5615 u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1726,(R (R Z6754 u68 68) u75 75),Z1726,Z1726⟩,(R u57 Z3033 57),(R Z4978 u127 127)⟩,⟨⟨Z895,(R Z5746 u127 127),Z895,Z895⟩,⟨(R (R Z2157 u46 46) u58 58),Z6978,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3430,Z5292⟩,⟨⟨Z1119,(R Z5861 u127 127),Z1119,Z1119⟩,⟨(R u126 Z2386 126),Z7490,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5541 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1405 20),Z6408,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2818 126),Z7737,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4455 u96 96)⟩,⟨⟨Z684,(R Z5632 u96 96),Z684,Z684⟩,⟨Z1773,(R Z6802 u68 68),Z1773,Z1773⟩,(R u126 (R u121 Z3155 121) 126),Z5029⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5779,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2194,Z7087,Z2194,Z2194⟩,Z3519,Z5320⟩,⟨⟨Z1184,(R Z5968 u68 68),Z1184,Z1184⟩,⟨(R u104 Z2491 104),(R Z7516 u101 101),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3763,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),Z6032,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7554 u101 101) u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u76 Z479 76),Z5584,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1498,(R Z6580 u101 101),Z1498,Z1498⟩,(R u121 Z2950 121),Z4639⟩,⟨⟨Z761,(R (R Z5652 u96 96) u127 127),Z761,Z761⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6845 u68 68) u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5207 u127 127)⟩,⟨⟨Z1046,(R Z5810 u127 127),Z1046,Z1046⟩,⟨Z2253,(R (R Z7241 u75 75) u99 99),Z2253,Z2253⟩,Z3579,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5493 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1331,(R Z6184 u75 75),Z1331,Z1331⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z7605 u99 99),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R Z5600 u96 96),(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z6717 u68 68),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4939 u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5701 u100 100) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2097 57),Z6951,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355,(R Z5242 u96 96)⟩,⟨⟨(R Z1097 u30 30),(R Z5836 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2295,Z7400,Z2295,Z2295⟩,Z3656,Z5390⟩⟩,⟨⟨⟨Z270,(R Z5513 u96 96),Z270,Z270⟩,⟨(R Z1388 u75 75),Z6280,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z7694 u111 111),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,(R Z4319 u96 96)⟩,⟨⟨Z653,(R Z5619 u96 96),Z653,Z653⟩,⟨Z1744,(R Z6779 u68 68),Z1744,Z1744⟩,(R u121 Z3048 121),(R Z4984 u96 96)⟩,⟨⟨Z908,Z5757,Z908,Z908⟩,⟨Z2164,Z6992,Z2164,Z2164⟩,Z3454,Z5300⟩,⟨⟨Z1128,Z5866,Z1128,Z1128⟩,⟨(R u126 Z2393 126),(R Z7498 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716,Z5420⟩⟩,⟨⟨⟨Z387,Z5557,Z387,Z387⟩,⟨(R u76 Z1423 76),(R Z6424 u99 99),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2830,(R Z7745 u111 111),Z2830,Z2830⟩,(R Z4471 u100 100)⟩,⟨⟨Z692,(R Z5636 u96 96),Z692,Z692⟩,⟨Z1822,(R Z6808 u68 68),Z1822,Z1822⟩,(R u126 Z3198 126),Z5039⟩,⟨⟨(R u20 Z971 20),Z5783,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2207,(R Z7130 u99 99),Z2207,Z2207⟩,Z3527,(R Z5326 u127 127)⟩,⟨⟨(R u20 Z1199 20),(R Z5980 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2509 57),Z7523,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780,(R Z5436 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5476,Z35,Z35⟩,⟨Z1282,Z6052,Z1282,Z1282⟩,⟨(R u116 Z2598 116),Z7578,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3841⟩,⟨⟨Z483,(R (R Z5588 u96 96) u100 100),Z483,Z483⟩,⟨(R u126 Z1544 126),Z6614,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2954 121),(R Z4671 u127 127)⟩,⟨⟨(R Z784 u12 12),(R Z5668 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 Z1963 104),(R Z6852 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 (R u62 Z3280 62) 64),Z5219⟩,⟨⟨Z1058,Z5818,Z1058,Z1058⟩,⟨(R Z2265 u12 12),(R (R Z7258 u75 75) u99 99),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3594,(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1339,(R (R Z6224 u75 75) u111 111),Z1339,Z1339⟩,⟨(R u116 Z2703 116),(R Z7619 u101 101),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4203 u96 96)⟩,⟨⟨Z599,(R Z5605 u96 96),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6734 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3019 57),(R Z4953 u96 96)⟩,⟨⟨Z859,Z5715,Z859,Z859⟩,⟨(R u121 Z2119 121),Z6961,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5846 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7404 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3668,Z5399⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5517 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1393 u75 75),Z6352,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2803 126),(R Z7705 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4367 u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5623 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,(R Z6793 u68 68),Z1757,Z1757⟩,(R Z3069 u127 127),(R Z4988 u96 96)⟩,⟨⟨(R Z912 u84 84),Z5761,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2180,Z6997,Z2180,Z2180⟩,Z3469,(R Z5306 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z5870 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2407,Z7504,Z2407,Z2407⟩,Z3735,Z5424⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5562,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6452,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2848 u39 39),(R (R Z7751 u99 99) u111 111),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4523⟩,⟨⟨Z702,(R Z5640 u96 96),Z702,Z702⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6814 u68 68),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,(R u126 Z3208 126),(R Z5046 u127 127)⟩,⟨⟨(R u20 Z976 20),Z5792,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u111 111),(R Z7188 u75 75),(R (R (R Z2237 u75 75) u99 99) u111 111),(R (R (R Z2237 u75 75) u99 99) u111 111)⟩,Z3534,(R (R Z5340 u96 96) u100 100)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5990 u68 68),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u121 Z2538 121),(R Z7530 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3786,(R Z5440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5481,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1312 u58 58),(R Z6080 u101 101),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2613,Z7584,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R Z514 u12 12),(R (R Z5592 u96 96) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,(R (R Z6642 u99 99) u111 111),Z1553,Z1553⟩,(R u121 Z2958 121),(R Z4707 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5678 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6865 u68 68) u99 99),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3324,Z5233⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5827 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2274,(R (R Z7274 u75 75) u99 99),Z2274,Z2274⟩,Z3620,Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5505 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1349,Z6244,Z1349,Z1349⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7634,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4243⟩,⟨⟨Z625,(R Z5609 u96 96),Z625,Z625⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z6739 u68 68),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u57 Z3029 57),(R Z4966 u96 96)⟩,⟨⟨(R u20 Z877 20),(R Z5737 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 Z2126 121),(R Z6968 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422,Z5282⟩,⟨⟨Z1108,(R Z5852 u127 127),Z1108,Z1108⟩,⟨(R u126 Z2377 126),Z7413,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3677,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5524 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1398,(R Z6376 u99 99),Z1398,Z1398⟩,⟨(R u126 Z2812 126),(R (R Z7715 u99 99) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4431 u96 96)⟩,⟨⟨Z680,(R Z5627 u96 96),Z680,Z680⟩,⟨(R Z1761 u100 100),(R Z6797 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z3105 116),Z5010⟩,⟨⟨Z917,Z5770,Z917,Z917⟩,⟨Z2187,(R (R Z7024 u101 101) u111 111),Z2187,Z2187⟩,Z3501,(R Z5311 u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z5958 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2427 u39 39),Z7512,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3741,Z5428⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5570,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6484 u111 111),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7778 u99 99),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4543⟩,⟨⟨(R u7 Z714 7),(R Z5644 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R Z6831 u68 68),Z1879,Z1879⟩,(R u64 Z3220 64),Z5054⟩,⟨⟨(R u20 Z984 20),Z5798,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),(R Z7205 u75 75),(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,Z3564,(R Z5344 u96 96)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6002 u68 68) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2547 121),(R Z7539 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805,(R Z5452 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5463 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1268 121),(R (R Z6020 u68 68) u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7549 u99 99) u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z472,(R Z5580 u127 127),Z472,Z472⟩,⟨Z1487,(R Z6532 u119 119),Z1487,Z1487⟩,⟨(R u57 Z2947 57),(R Z7812 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5649 u96 96) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R (R Z6841 u68 68) u99 99),Z1931,Z1931⟩,(R u64 (R u62 Z3267 62) 64),(R Z5196 u100 100)⟩,⟨⟨Z1023,Z5805,Z1023,Z1023⟩,⟨Z2247,(R Z7217 u75 75),Z2247,Z2247⟩,Z3572,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1325,(R Z6168 u119 119),Z1325,Z1325⟩,⟨(R Z2638 u52 52),(R Z7594 u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1572,(R Z6690 u111 111),Z1572,Z1572⟩,(R u121 Z2963 121),(R Z4731 u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5692 u100 100) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),(R Z6926 u101 101),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,(R Z5239 u96 96)⟩,⟨⟨Z1079,Z5832,Z1079,Z1079⟩,⟨(R u76 Z2284 76),(R Z7359 u111 111),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647,Z5387⟩⟩,⟨⟨⟨Z267,(R Z5510 u96 96),Z267,Z267⟩,⟨Z1367,Z6264,Z1367,Z1367⟩,⟨(R (R Z2743 u54 54) u61 61),Z7689,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4299⟩,⟨⟨(R Z650 u69 69),(R (R Z5616 u96 96) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1729,(R (R Z6755 u68 68) u75 75),Z1729,Z1729⟩,(R u57 Z3034 57),(R (R Z4979 u96 96) u100 100)⟩,⟨⟨Z897,Z5748,Z897,Z897⟩,⟨(R (R Z2159 u46 46) u58 58),Z6983,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3443,Z5295⟩,⟨⟨Z1121,(R Z5862 u127 127),Z1121,Z1121⟩,⟨(R u126 Z2388 126),Z7491,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5544,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1407,Z6410,Z1407,Z1407⟩,⟨Z2821,(R Z7741 u99 99),Z2821,Z2821⟩,(R Z4459 u96 96)⟩,⟨⟨Z685,(R Z5633 u96 96),Z685,Z685⟩,⟨(R Z1787 u39 39),(R (R Z6803 u68 68) u111 111),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 (R u121 Z3156 121) 126),Z5034⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5780,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2196,Z7096,Z2196,Z2196⟩,Z3521,Z5321⟩,⟨⟨(R u20 Z1187 20),(R Z5970 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u104 Z2498 104),Z7518,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3775,(R Z5433 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z6040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7561 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u76 Z480 76),(R Z5585 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1533 126),(R Z6592 u111 111),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2951 121),(R Z4647 u127 127)⟩,⟨⟨Z774,(R (R Z5662 u100 100) u127 127),Z774,Z774⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6847 u68 68) u119 119),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3277 62) 64),Z5208⟩,⟨⟨Z1049,Z5812,Z1049,Z1049⟩,⟨Z2254,(R Z7244 u75 75),Z2254,Z2254⟩,Z3589,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1336,(R Z6188 u75 75),Z1336,Z1336⟩,⟨(R u116 Z2693 116),Z7608,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4111⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R Z5601 u96 96),(R u76 (R (R Z596 u68 68) u75 75) 76),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨Z1614,(R Z6719 u68 68),Z1614,Z1614⟩,(R u126 (R u121 Z2997 121) 126),Z4945⟩,⟨⟨(R u65 Z851 65),(R (R Z5704 u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2112 121),(R Z6952 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3372,(R Z5243 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5837 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2310,Z7401,Z2310,Z2310⟩,Z3658,(R Z5396 u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5514 u96 96),Z271,Z271⟩,⟨(R Z1390 u75 75),(R Z6284 u111 111),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2769 u101 101) u119 119),(R Z7696 u119 119),(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,Z4331⟩,⟨⟨Z654,(R Z5620 u96 96),Z654,Z654⟩,⟨Z1746,(R Z6780 u68 68),Z1746,Z1746⟩,(R u121 Z3058 121),(R Z4985 u96 96)⟩,⟨⟨Z909,Z5758,Z909,Z909⟩,⟨Z2169,Z6993,Z2169,Z2169⟩,Z3455,Z5301⟩,⟨⟨(R u7 Z1132 7),(R Z5867 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2394 126),(R Z7500 u119 119),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3725,Z5421⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5558 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1424,(R Z6428 u101 101),Z1424,Z1424⟩,⟨Z2836,(R Z7747 u119 119),Z2836,Z2836⟩,(R Z4499 u100 100)⟩,⟨⟨Z693,(R (R Z5637 u96 96) u127 127),Z693,Z693⟩,⟨Z1827,(R Z6809 u68 68),Z1827,Z1827⟩,(R u126 Z3199 126),Z5040⟩,⟨⟨(R u20 Z972 20),(R Z5785 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2209,(R Z7138 u99 99),Z2209,Z2209⟩,Z3530,(R Z5327 u96 96)⟩,⟨⟨(R u20 Z1200 20),(R Z5984 u68 68),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2512 57),(R Z7524 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782,(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5477,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,Z6056,Z1288,Z1288⟩,⟨(R u116 Z2599 116),Z7579,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3854⟩,⟨⟨Z485,(R (R Z5589 u96 96) u100 100),Z485,Z485⟩,⟨(R u126 Z1545 126),(R Z6618 u111 111),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2955 121),Z4679⟩,⟨⟨(R u76 Z797 76),(R Z5670 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1966 104),(R (R Z6853 u68 68) u111 111),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3319,Z5220⟩,⟨⟨Z1067,Z5821,Z1067,Z1067⟩,⟨Z2269,(R Z7261 u75 75),Z2269,Z2269⟩,Z3595,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5502 u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1340,(R (R Z6232 u75 75) u119 119),Z1340,Z1340⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7627 u111 111),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z4211⟩,⟨⟨Z606,(R Z5606 u96 96),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z6735 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3020 57),Z4959⟩,⟨⟨Z864,Z5723,Z864,Z864⟩,⟨(R u121 Z2121 121),Z6962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨Z1103,(R Z5849 u127 127),Z1103,Z1103⟩,⟨(R (R Z2342 u101 101) u111 111),Z7407,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3672,Z5400⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5518 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1394,Z6356,Z1394,Z1394⟩,⟨(R u126 Z2806 126),Z7708,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4371 u96 96)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5624 u96 96) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1758,(R Z6794 u68 68),Z1758,Z1758⟩,Z3071,(R Z4989 u96 96)⟩,⟨⟨(R Z913 u84 84),Z5766,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2183,Z7001,Z2183,Z2183⟩,Z3470,Z5308⟩,⟨⟨(R u7 Z1141 7),(R Z5871 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2413,(R Z7505 u99 99),Z2413,Z2413⟩,Z3737,Z5425⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5564,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6460,Z1447,Z1447⟩,⟨(R Z2850 u39 39),(R (R Z7753 u99 99) u119 119),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4527⟩,⟨⟨Z704,(R Z5641 u96 96),Z704,Z704⟩,⟨(R Z1842 u52 52),(R Z6818 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u126 Z3209 126),Z5049⟩,⟨⟨(R u20 Z978 20),Z5794,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z7202 u75 75),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,Z3545,(R Z5341 u96 96)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5992 u68 68),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2541 121),Z7531,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789,(R Z5441 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6092 u111 111),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2632,Z7589,Z2632,Z2632⟩,Z3862⟩,⟨⟨(R Z515 u12 12),(R (R Z5593 u96 96) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,(R (R Z6644 u99 99) u111 111),Z1554,Z1554⟩,(R u121 Z2959 121),Z4711⟩,⟨⟨(R u1 Z817 1),(R (R Z5679 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6878 u68 68) u111 111),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3326,(R Z5234 u127 127)⟩,⟨⟨(R Z1074 u69 69),Z5828,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u76 Z2275 76),Z7310,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3633,Z5380⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1355,Z6248,Z1355,Z1355⟩,⟨Z2719,(R Z7636 u99 99),Z2719,Z2719⟩,(R Z4251 u127 127)⟩,⟨⟨Z635,(R Z5610 u96 96),Z635,Z635⟩,⟨Z1712,(R (R Z6750 u68 68) u75 75),Z1712,Z1712⟩,(R u57 Z3030 57),Z4972⟩,⟨⟨(R u20 Z878 20),Z5741,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u121 Z2128 121),Z6974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424,(R Z5284 u127 127)⟩,⟨⟨Z1109,(R Z5856 u127 127),Z1109,Z1109⟩,⟨(R u126 Z2380 126),Z7445,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3679,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5528 u100 100),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u20 Z1399 20),(R Z6380 u101 101),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2813 126),(R Z7727 u111 111),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4433 u96 96)⟩,⟨⟨Z681,(R Z5629 u96 96),Z681,Z681⟩,⟨(R Z1762 u100 100),(R Z6798 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z3106 116),Z5014⟩,⟨⟨(R u20 Z926 20),Z5772,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2188,(R Z7045 u75 75),Z2188,Z2188⟩,Z3509,(R Z5312 u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z5960 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2454,Z7513,Z2454,Z2454⟩,Z3750,Z5429⟩⟩,⟨⟨⟨Z440,(R Z5571 u127 127),Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6492 u119 119),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2917 116),(R (R Z7779 u99 99) u111 111),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4547⟩,⟨⟨(R u7 Z716 7),(R Z5645 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1893 u39 39),(R (R Z6832 u68 68) u99 99),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u64 Z3221 64),(R Z5055 u127 127)⟩,⟨⟨(R u20 Z987 20),Z5799,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2242,(R Z7207 u75 75),Z2242,Z2242⟩,Z3566,(R Z5345 u96 96)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6008 u68 68) u101 101),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2548 121),(R Z7540 u101 101),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806,(R (R Z5453 u100 100) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20951 ok20951)
