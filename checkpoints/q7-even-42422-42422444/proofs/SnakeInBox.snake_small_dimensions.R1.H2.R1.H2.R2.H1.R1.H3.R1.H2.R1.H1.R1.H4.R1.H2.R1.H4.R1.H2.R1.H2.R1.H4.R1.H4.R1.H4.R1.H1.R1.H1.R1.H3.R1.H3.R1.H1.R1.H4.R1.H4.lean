import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s17115 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8634112140179386712092) (lf 286725) (lf 286725)) (node (lf 1351104630041640972) (lf 1080983764853276748) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53332287348821) (lf 3227975)) (node (node (lf 1433735) (lf 900818887158333492) (lf 1433735) (lf 1433735)) (node (lf 12416639157) (lf 6124985639985762959368) (lf 12416639157) (lf 12416639157)) (lf 12986944728738332016672) (lf 1035913685262712860)) (node (node (lf 5972959255) (lf 9150548930943806783542) (lf 5972959255) (lf 5972959255)) (node (lf 46734143692867) (lf 7674512144379207122956) (lf 46734143692867) (lf 46734143692867)) (lf 61030076833871) (lf 1035937874518523976)) (node (node (lf 2885984291) (lf 1026926274868314176) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 6494019608349008805910) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 8633850931400998748188))) (node (node (node (lf 1409359877) (lf 8855256905078282829868) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1117010363385823316) (lf 1450033) (lf 1450033)) (lf 66526963769417) (lf 3162463)) (node (node (lf 14026940557) (lf 1053941275965423668) (lf 14026940557) (lf 14026940557)) (node (lf 855786745484361882) (lf 6051252706886319079432) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 98965106819124)) (node (node (lf 8043618172539877081226) (lf 864793388674187322) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026930679425286276) (lf 5903633724897170210836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 202317723713616) (lf 128649974611979)) (node (node (lf 10773132750418740527108) (lf 8486511185782886891584) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 53331750395977) (lf 882793493800976416) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 8486322014807327686684))) (node (node (node (lf 581639) (lf 1008900880974053420) (lf 581639) (lf 581639)) (node (lf 3557187619) (lf 1080992560946430036) (lf 3557187619) (lf 3557187619)) (lf 745557) (lf 3408241)) (node (node (lf 12013756563) (lf 864791189650931766) (lf 12013756563) (lf 12013756563)) (node (lf 11732412989545260630046) (lf 8191102041038283653128) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16040911047) (lf 1026920777309929483)) (node (node (lf 2214846487) (lf 963872580610719802) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 7674566191972782178324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1728691) (lf 131950724382804)) (node (node (lf 12282290339) (lf 981894675970031688) (lf 12282290339) (lf 12282290339)) (node (lf 5839167571) (lf 891803991590617126) (lf 5839167571) (lf 5839167571)) (lf 3244331) (lf 8855301932278463594524))) (node (node (node (lf 1663115) (lf 8855419034664868462636) (lf 1663115) (lf 1663115)) (node (lf 12148056213) (lf 8486529214475047567450) (lf 12148056213) (lf 12148056213)) (lf 15101321431) (lf 3416479)) (node (node (lf 3691175955) (lf 1035927976699068470) (lf 3691175955) (lf 3691175955)) (node (lf 12953460897) (lf 855758701897170952) (lf 12953460897) (lf 12953460897)) (lf 1630363545429098570) (lf 105562176585792)) (node (node (lf 4362346527) (lf 8634112156672061128762) (lf 4362346527) (lf 4362346527)) (node (lf 14027399365) (lf 7305793440084505690132) (lf 14027399365) (lf 14027399365)) (lf 16577781943) (lf 1035951068658057312)) (node (node (lf 58827831877675) (lf 123151745450060) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544182333624451366932) (lf 108863999901766) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3359031) (lf 1026906483659014172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742496564248620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 1053965465221333068) (lf 4228259887) (lf 4228259887)) (lf 53332287348809) (lf 3490121)) (node (node (lf 1695919) (lf 98961684267060) (lf 1695919) (lf 1695919)) (node (lf 12953526453) (lf 7674512142180183867400) (lf 12953526453) (lf 12953526453)) (lf 15101313184) (lf 819749693805658123)) (node (node (lf 5972860937) (lf 8634058111277509328950) (lf 5972860937) (lf 5972860937)) (node (lf 46734412161093) (lf 6272568601973985820684) (lf 46734412161093) (lf 46734412161093)) (lf 132507192090799) (lf 5637767175)) (node (node (lf 11476967587) (lf 1116998268757901376) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 7305793441184017317910) (lf 14027448523) (lf 14027448523)) (lf 3449251) (lf 810733700471226396))) (node (node (node (lf 2483200005) (lf 8043618180232095678508) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672337) (lf 1053962166686400596) (lf 62125695672337) (lf 62125695672337)) (lf 1794139) (lf 3514795)) (node (node (lf 14027071633) (lf 8855401024664405458996) (lf 14027071633) (lf 14027071633)) (node (lf 1532061) (lf 7305631303900850290696) (lf 1532061) (lf 1532061)) (lf 1876069) (lf 1026919677798285323)) (node (node (lf 1946378261) (lf 900822185156345914) (lf 1946378261) (lf 1946378261)) (node (lf 56629748359235) (lf 7305586274501646270484) (lf 56629748359235) (lf 56629748359235)) (lf 16174948529) (lf 117653516222471)) (node (node (lf 15369281699) (lf 8634103152771341254720) (lf 15369281699) (lf 15369281699)) (node (lf 101553310987325458780586000) (lf 765702102512386084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195163) (lf 837755297698627612))) (node (node (node (lf 1630343) (lf 1008900880974118956) (lf 1630343) (lf 1630343)) (node (lf 3691405331) (lf 8634058128869695373398) (lf 3691405331) (lf 3691405331)) (lf 794701) (lf 3359091)) (node (node (lf 3556941843) (lf 8486367065097252634678) (lf 3556941843) (lf 3556941843)) (node (lf 12819325111) (lf 765686709349597192) (lf 12819325111) (lf 12819325111)) (lf 1974503) (lf 1116992772206690358)) (node (node (lf 4228112407) (lf 1035930175722389562) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 7674584206371291693076) (lf 44535120453701) (lf 44535120453701)) (lf 8121147479) (lf 1026938369496236043)) (node (node (lf 1368229) (lf 1117002666804412488) (lf 1368229) (lf 1368229)) (node (lf 5839151123) (lf 7305793452179133595690) (lf 5839151123) (lf 5839151123)) (lf 3440941) (lf 85767544733724))) (node (node (node (lf 702640716170477700) (lf 8486529189186280128556) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 34638307581975) (lf 9150639022727563657306) (lf 34638307581975) (lf 34638307581975)) (lf 122610245099679) (lf 819740903148535836)) (node (node (lf 5838921751) (lf 981884780365381686) (lf 5838921751) (lf 5838921751)) (node (lf 5570601027) (lf 882780299661443080) (lf 5570601027) (lf 5570601027)) (lf 13355938164155175485482) (lf 105558753935371)) (node (node (lf 87046201075363972919820304) (lf 8486403099391829803072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 891794095985967124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25233924214) (lf 1080989262411497483)) (node (node (lf 129204361732267) (lf 131948912214092) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106488855) (lf 130854232637528) (lf 48934106488855) (lf 48934106488855)) (lf 3440955) (lf 1116978477548601372)))) (node (node (node (node (lf 1597573) (lf 8855247897879028072492) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 1117019159478976588) (lf 7449600047) (lf 7449600047)) (lf 5973401673) (lf 3244369)) (node (node (lf 2214731785) (lf 1035926877187440692) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 6051207670890045292552) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 94563100622859)) (node (node (lf 1261056276323024904) (lf 8486511180285328752694) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 55531042086981) (lf 738667310608580620) (lf 55531042086981) (lf 55531042086981)) (lf 16040943847) (lf 117656804573260)) (node (node (lf 1351717) (lf 8634040102376557953088) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 936831191771381782) (lf 13893198023) (lf 13893198023)) (lf 3178761) (lf 8633886960198017777692))) (node (node (node (lf 13221568645) (lf 900814489111822380) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 1035951066443415636) (lf 16174686383) (lf 16174686383)) (lf 122610245066955) (lf 3539301)) (node (node (lf 5570256915) (lf 8855464075059188760628) (lf 5570256915) (lf 5570256915)) (node (lf 1482925) (lf 6493992579054663139336) (lf 1482925) (lf 1482925)) (lf 195719848296484) (lf 100064618446902)) (node (node (lf 88521223397525) (lf 8855337977568157040698) (lf 88521223397525) (lf 88521223397525)) (node (lf 98530627489893313900199942) (lf 7231817312605183361044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 123154362794068)) (node (node (lf 15369281669) (lf 963880277192048712) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353681) (lf 882795692824231972) (lf 132506252353681) (lf 132506252353681)) (lf 3227941) (lf 8855274910680699322396))) (node (node (node (lf 1138699) (lf 1116987273641623596) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 8855464093750886432854) (lf 12282388643) (lf 12282388643)) (lf 630813) (lf 3408249)) (node (node (lf 5704425477) (lf 8043681236124437119030) (lf 5704425477) (lf 5704425477)) (node (lf 7084410014100092207262) (lf 882806691161735176) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1974501) (lf 102263910203450)) (node (node (lf 12819112095) (lf 8265123232001670463546) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 828755799856988180) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 1026940571136852058)) (node (node (lf 1450149) (lf 9150548940839411433544) (lf 1450149) (lf 1450149)) (node (lf 14698602707) (lf 7305793455477668479024) (lf 14698602707) (lf 14698602707)) (lf 3244337) (lf 1026906483658948636))) (node (node (node (lf 1187979) (lf 8412535051706494795828) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 6272523563778688778248) (lf 105015777091735) (lf 105015777091735)) (lf 14967038111) (lf 85771235721244)) (node (node (lf 963857191810515078) (lf 1053942375477051446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161584323) (lf 8191246156226359771144) (lf 14161584323) (lf 14161584323)) (lf 130857655943338) (lf 981890277923356679)) (node (node (lf 123708011454621) (lf 1008911876090331200) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058124478159274122) (lf 828750302432985110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577847519) (lf 1080992560946429963)) (node (node (lf 8633913991695816810634) (lf 1026938369496236108) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 103367511405016791359471638) (lf 7674737355146901635140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408193) (lf 8412697168098940895260)))) (node (node (node (node (lf 1335443) (lf 7896026213243641315372) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 1026938369496236116) (lf 12819226795) (lf 12819226795)) (lf 6510288981) (lf 3490133)) (node (node (lf 5436088337) (lf 981883680853753908) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 7231799291609604079624) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7181492323) (lf 1026915279751708683)) (node (node (lf 120409073885339) (lf 8855464076158700388406) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571875973) (lf 7305793435686459179020) (lf 125907571875973) (lf 125907571875973)) (lf 16040911023) (lf 125353386082380)) (node (node (lf 29140078338053) (lf 8486484164185122619456) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040714439) (lf 747685504979615776) (lf 16040714439) (lf 16040714439)) (lf 3195149) (lf 819740899725983772))) (node (node (node (lf 1105927) (lf 8855337969871575646252) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 1035953265466703956) (lf 16174686353) (lf 16174686353)) (lf 122060489179290) (lf 3441003)) (node (node (lf 14161191059) (lf 8043618185729653817398) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 828753600028393480) (lf 35738356244535) (lf 35738356244535)) (lf 61029808136231) (lf 100064886947894)) (node (node (lf 10805813397) (lf 1026922976333365306) (lf 10805813397) (lf 10805813397)) (node (lf 118211393167559) (lf 6125039689778361270292) (lf 118211393167559) (lf 118211393167559)) (lf 2023635) (lf 126450682986507)) (node (node (lf 56628540203047) (lf 1035937872303718472) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898670224) (lf 101166210547750) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227943) (lf 8043645193033766928412))) (node (node (node (lf 614411) (lf 9150548925446248644652) (lf 614411) (lf 614411)) (node (lf 169328347856932) (lf 8412724223781565628506) (lf 169328347856932) (lf 169328347856932)) (lf 123710025195735) (lf 3506553)) (node (node (lf 98966516703378) (lf 963870381587398710) (lf 98966516703378) (lf 98966516703378)) (node (lf 175926223028256) (lf 999900281473581064) (lf 175926223028256) (lf 175926223028256)) (lf 1974473) (lf 1035930177937129530)) (node (node (lf 14966579355) (lf 8412724206189379584058) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 855785094202769428) (lf 48933166948361) (lf 48933166948361)) (lf 2023655) (lf 1053962168901124186)) (node (node (lf 1450121) (lf 9150593976835685220424) (lf 1450121) (lf 1450121)) (node (lf 14698569875) (lf 891820490707484740) (lf 14698569875) (lf 14698569875)) (lf 3391797) (lf 1116978477548535836))) (node (node (node (lf 1695889) (lf 837768492375031860) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 630578720528236552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 85771235786780)) (node (node (lf 2214780949) (lf 8265105215404137693238) (lf 2214780949) (lf 2214780949)) (node (lf 15235342531) (lf 1071931485487562760) (lf 15235342531) (lf 15235342531)) (lf 62129856929871) (lf 963880280480464968)) (node (node (lf 1008911880453079196) (lf 1080969471202000960) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436448837) (lf 6272631657866327261206) (lf 5436448837) (lf 5436448837)) (lf 16510599358) (lf 774704902915325980)) (node (node (lf 24741897609229) (lf 1008926169741606988) (lf 24741897609229) (lf 24741897609229)) (node (lf 999917328870719638) (lf 1071964470836396100) (lf 999917328870719638) (lf 999917328870719638)) (lf 3547567) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 548869) (lf 8855491083462813499420) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 1117012562409111628) (lf 792728653582860428) (lf 792728653582860428)) (lf 48934106603593) (lf 3293511)) (node (node (lf 1695879) (lf 7896107282434980642868) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 828743704423596040) (lf 12953526455) (lf 12953526455)) (lf 123710025113761) (lf 1080949681536499740)) (node (node (lf 5972877321) (lf 8265123229802647207990) (lf 5972877321) (lf 5972877321)) (node (lf 55530236715075) (lf 666609716570521612) (lf 55530236715075) (lf 55530236715075)) (lf 61030076833839) (lf 1053952273028038728)) (node (node (lf 3422855203) (lf 1035933474257272896) (lf 3422855203) (lf 3422855203)) (node (lf 7449731147) (lf 792716003695263766) (lf 7449731147) (lf 7449731147)) (lf 3293443) (lf 8855211860285916020764))) (node (node (node (lf 2483101701) (lf 837764093791649836) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 1008926169741606996) (lf 62126769446959) (lf 62126769446959)) (lf 6510288969) (lf 3318163)) (node (node (lf 10805715081) (lf 1080962874132299828) (lf 10805715081) (lf 10805715081)) (node (lf 1581243) (lf 6493974564656153624584) (lf 1581243) (lf 1581243)) (lf 15772475619) (lf 98961147199499)) (node (node (lf 1286173) (lf 8043645209526441345082) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 6051207677487115059220) (lf 125357547602052) (lf 125357547602052)) (lf 202317723713584) (lf 131950455947340)) (node (node (lf 10773348927599370608674) (lf 8634085138372831739968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 62127843418185) (lf 891800693055733792) (lf 62127843418185) (lf 62127843418185)) (lf 3326223) (lf 8633895967397272535068))) (node (node (node (lf 1122439) (lf 1035922479140929580) (lf 1122439) (lf 1122439)) (node (lf 3557187603) (lf 1117024657037197396) (lf 3557187603) (lf 3557187603)) (lf 745549) (lf 3457393)) (node (node (lf 14161240211) (lf 7896071254737473241142) (lf 14161240211) (lf 14161240211)) (node (lf 12953575607) (lf 6494019600652427411464) (lf 12953575607) (lf 12953575607)) (lf 9076870067985174806694) (lf 1035927976698888199)) (node (node (lf 4228128799) (lf 981886979388637242) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489772093574) (lf 720657310145576980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 135255098540210) (lf 136348502523988)) (node (node (lf 12282355879) (lf 1008916274136907848) (lf 12282355879) (lf 12282355879)) (node (lf 6107603027) (lf 936839987864404006) (lf 6107603027) (lf 6107603027)) (lf 3260715) (lf 900805692481929244))) (node (node (node (lf 1155085) (lf 9150566939844758159404) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 8855464095949909688410) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101321423) (lf 3383707)) (node (node (lf 5838659603) (lf 1053942375476985910) (lf 5838659603) (lf 5838659603)) (node (lf 106115288670369) (lf 8191210127429340741640) (lf 106115288670369) (lf 106115288670369)) (lf 1630363545429098538) (lf 105558217064459)) (node (node (lf 4362346525) (lf 900825484228100160) (lf 4362346525) (lf 4362346525)) (node (lf 14027399305) (lf 7674728321559367811092) (lf 14027399305) (lf 14027399305)) (lf 16577650871) (lf 1117015861950873696)) (node (node (lf 90067113590792198824411146) (lf 125351037141068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 999907981276201030) (lf 1761367) (lf 1761367)) (lf 3522871) (lf 1035913683047972892)))) (node (node (node (node (lf 1106053) (lf 7896017206044386557996) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 1080987063388209228) (lf 3154468903) (lf 3154468903)) (lf 66526963769431) (lf 3195211)) (node (node (lf 7600842271574581133446) (lf 963869282075770932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622837) (lf 666607517547266056) (lf 16711622837) (lf 16711622837)) (lf 123709957996704) (lf 837764092583575563)) (node (node (lf 5972959241) (lf 8855419040162426601526) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 6493929530858903093260) (lf 55530505183301) (lf 55530505183301)) (lf 16175194343) (lf 9060384844)) (node (node (lf 11476983971) (lf 8043744292016778559552) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 882787996242837526) (lf 14027448519) (lf 14027448519)) (lf 3482023) (lf 8043591149838238384156))) (node (node (node (lf 4630814725) (lf 8633913990591875072044) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 1080983764853276756) (lf 62126769446929) (lf 62126769446929)) (lf 6376087635) (lf 3391845)) (node (node (lf 14027202705) (lf 8412697181293080428596) (lf 14027202705) (lf 14027202705)) (node (lf 1581237) (lf 720650713075810312) (lf 1581237) (lf 1581237)) (lf 195719848542276) (lf 1116991672695062580)) (node (node (lf 18143888187405) (lf 900822185693216826) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 675621313871790100) (lf 56630687899719) (lf 56630687899719)) (lf 132507124760752) (lf 117656804573268)) (node (node (lf 15369347237) (lf 8855464081656258527296) (lf 15369347237) (lf 15369347237)) (node (lf 123709085573321) (lf 792723700276658212) (lf 123709085573321) (lf 123709085573321)) (lf 3277083) (lf 837755298235498524))) (node (node (node (lf 4899020805) (lf 1026915279752036396) (lf 4899020805) (lf 4899020805)) (node (lf 12282405043) (lf 8634085150467459645526) (lf 12282405043) (lf 12282405043)) (lf 794653) (lf 3391859)) (node (node (lf 3557007381) (lf 8855301946572114755638) (lf 3557007381) (lf 3557007381)) (node (lf 12819325087) (lf 7231916385199915925512) (lf 12819325087) (lf 12819325087)) (lf 2040039) (lf 900822189115768890)) (node (node (lf 6375596055) (lf 1053944574500307002) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 738671708655091732) (lf 48933166964805) (lf 48933166964805)) (lf 8121147447) (lf 1035945571099918422)) (node (node (lf 1450151) (lf 8043744296414825070664) (lf 1450151) (lf 1450151)) (node (lf 6107586627) (lf 882798991359115306) (lf 6107586627) (lf 6107586627)) (lf 3522861) (lf 963856087936237596))) (node (node (node (lf 774698310208405636) (lf 8855473077860397006892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578662) (lf 8855491120846208843872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070927) (lf 837755301658050588)) (node (node (lf 47832447049751) (lf 1008906378532257846) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 8781532959386884407304) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 105562445086784)) (node (node (lf 123705863954589) (lf 105558754033728) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314768067) (lf 936830092259754004) (lf 129207314768067) (lf 129207314768067)) (lf 206716307161176) (lf 1053968765702455398)) (node (node (lf 129205167038635) (lf 136347495596108) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834326425623) (lf 7305793463174249873470) (lf 47834326425623) (lf 47834326425623)) (lf 3277119) (lf 8043744272225569259548)))) (node (node (node (node (lf 1204359) (lf 7379517379178834346028) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 1117024657037197388) (lf 11879702699) (lf 11879702699)) (lf 8120901719) (lf 3342673)) (node (node (lf 3288473609) (lf 1053941275965358132) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 6124994647185017716744) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 94563637493771)) (node (node (lf 1261056276323008520) (lf 8634085132875273601078) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55531042021381) (lf 765688908372852748) (lf 55531042021381) (lf 55531042021381)) (lf 16040943823) (lf 119852807847947)) (node (node (lf 29140078338083) (lf 8855401031261475225664) (lf 29140078338083) (lf 29140078338083)) (node (lf 14966972619) (lf 828755800259641370) (lf 14966972619) (lf 14966972619)) (lf 3211529) (lf 8855247889082935050268))) (node (node (node (lf 10000375941) (lf 7896107278036934131756) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 1053965465221333076) (lf 16174686381) (lf 16174686381)) (lf 122610245001371) (lf 3359079)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 1482909) (lf 7231862342004387381256) (lf 1482909) (lf 1482909)) (lf 15369543845) (lf 100060658843659)) (node (node (lf 10805813403) (lf 102260219150394) (lf 10805813403) (lf 10805813403)) (node (lf 98531217785703672605851654) (lf 7305604288900155785236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 125353386082388)) (node (node (lf 8412526040113556504708) (lf 981894675969966152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080987069898670280) (lf 7674737337554715590692) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3309861) (lf 864776895462899740))) (node (node (node (lf 106507) (lf 8043744281021662281772) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 8634112172065223917654) (lf 12282388627) (lf 12282388627)) (lf 12839366270349736509468) (lf 3424633)) (node (node (lf 5704687637) (lf 8486403093894271664182) (lf 5704687637) (lf 5704687637)) (node (lf 1581121) (lf 891813890416492552) (lf 1581121) (lf 1581121)) (lf 2040037) (lf 981886982408585274)) (node (node (lf 14966595743) (lf 8412697184591615311930) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 828759098391920660) (lf 48933166964745) (lf 48933166964745)) (lf 2040055) (lf 1035947770123173978)) (node (node (lf 1515685) (lf 8486484168583169130568) (lf 1515685) (lf 1515685)) (node (lf 14430134467) (lf 882802289893998640) (lf 14430134467) (lf 14430134467)) (lf 3260721) (lf 1035913683047907356))) (node (node (node (lf 1187975) (lf 8486322028001467220020) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 6493884492663606050824) (lf 105015642742935) (lf 105015642742935)) (lf 8265145767599913156766) (lf 85767544340487)) (node (node (lf 963870385950048390) (lf 1080963973643927606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235326147) (lf 8781541966586139164680) (lf 15235326147) (lf 15235326147)) (lf 129207784521898) (lf 109960223096904)) (node (node (lf 123708011454609) (lf 1026926274868248640) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921925) (lf 7231844335302459260950) (lf 44535388921925) (lf 44535388921925)) (lf 16040845503) (lf 1117024658043895920)) (node (node (lf 1417261) (lf 1035945568885194828) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 891820484265033796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440961) (lf 8486484144393913319452)))) (node (node (node (node (lf 1597587) (lf 8043600165833586163756) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 1035945568885194836) (lf 16040452267) (lf 16040452267)) (lf 66526426865737) (lf 3359063)) (node (node (lf 5436219409) (lf 1008905279020630068) (lf 5436219409) (lf 5436219409)) (node (lf 12819325083) (lf 7305586267904576503816) (lf 12819325083) (lf 12819325083)) (lf 7181459523) (lf 1035922481355735084)) (node (node (lf 120409073901723) (lf 8855473083357955145782) (lf 120409073901723) (lf 120409073901723)) (node (lf 125357748953282) (lf 882782498684698636) (lf 125357748953282) (lf 125357748953282)) (lf 8855513644349823500462) (lf 125351037075467)) (node (node (lf 55528894341157) (lf 8634058116775067467840) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 792721501253402656) (lf 16040845519) (lf 16040845519)) (lf 3162383) (lf 7896026204447548293148))) (node (node (node (lf 73735) (lf 94563637755948) (lf 73735) (lf 73735)) (node (lf 8855301943827497320592) (lf 1053967664244621396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410617757850) (lf 3457387)) (node (node (lf 10403111059) (lf 8412553067204515938358) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211759) (lf 7231871349203642138632) (lf 35738356211759) (lf 35738356211759)) (lf 13208400242012121219142) (lf 963870384875814966)) (node (node (lf 10805813389) (lf 1035930175722324026) (lf 10805813389) (lf 10805813389)) (node (lf 127008023060679) (lf 828750302298767380) (lf 127008023060679) (lf 127008023060679)) (lf 2023603) (lf 128649974677515)) (node (node (lf 10846928735012479320070) (lf 1080973869248512072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8855446076609906933904) (lf 7305793449980110340134) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3309863) (lf 8265006121918684200988))) (node (node (node (lf 1155211) (lf 8265123224305089069100) (lf 1155211) (lf 1155211)) (node (lf 169328347856916) (lf 8486511200076538052698) (lf 169328347856916) (lf 169328347856916)) (lf 123710025195727) (lf 3539321)) (node (node (lf 98966046916740) (lf 981884780365316150) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926222913568) (lf 1071957875511640072) (lf 175926222913568) (lf 175926222913568)) (lf 2040009) (lf 1053944574500093963)) (node (node (lf 12819095703) (lf 8634085135074296856634) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 891813891221798932) (lf 48933703852041) (lf 48933703852041)) (lf 2023639) (lf 1080983766665396314)) (node (node (lf 1515657) (lf 9150666034429723279432) (lf 1515657) (lf 1515657)) (node (lf 981902380672499858) (lf 936856486981271620) (lf 981902380672499858) (lf 981902380672499858)) (lf 3424565) (lf 963856087936303132))) (node (node (node (lf 1302667) (lf 864790090139303988) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 5534689829625983565832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288977) (lf 981870486713761803)) (node (node (lf 1543675913) (lf 8412679167994082541622) (lf 1543675913) (lf 1543675913)) (node (lf 14161633475) (lf 6124985642184786214924) (lf 14161633475) (lf 14161633475)) (lf 62129856929839) (lf 981894678989979720)) (node (node (lf 1008911880453079184) (lf 963875879145603136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 6493992586751244533782) (lf 5436465227) (lf 5436465227)) (lf 15973728446) (lf 774704903452196892)) (node (node (lf 26941055082509) (lf 1026940568519524428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 936857580050448454) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178821) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 286731) (lf 7379508371979579588652) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 1026943867054456908) (lf 3288719403) (lf 3288719403)) (lf 66526426882133) (lf 3342663)) (node (node (lf 1433759) (lf 8486403092794760036404) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 7231790284410349322248) (lf 136902151184567) (lf 136902151184567)) (lf 15101313232) (lf 1116978478555529244)) (node (node (lf 2214764553) (lf 8412697182392592056374) (lf 2214764553) (lf 2214764553)) (node (lf 55530505150531) (lf 8781316788803793485836) (lf 55530505150531) (lf 55530505150531)) (lf 13503521126143398363182) (lf 1080973870792310856)) (node (node (lf 2886000675) (lf 1053947873035190336) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 891813891356016662) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 7379508363183486566428))) (node (node (node (lf 4630585349) (lf 837764094328520748) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605713) (lf 1026940568519524436) (lf 35737416605713) (lf 35737416605713)) (lf 8120967257) (lf 3342687)) (node (node (lf 14026940553) (lf 1116991671688134708) (lf 14026940553) (lf 14026940553)) (node (lf 1532085) (lf 828750301493461000) (lf 1532085) (lf 1532085)) (lf 15772442819) (lf 98965106884660)) (node (node (lf 18143888236557) (lf 8412580091001303466042) (lf 18143888236557) (lf 18143888236557)) (node (lf 125357748953220) (lf 6124994653782087483412) (lf 125357748953220) (lf 125357748953220)) (lf 202317723467824) (lf 136348502523980)) (node (node (lf 10773348923200854310916) (lf 8855446067257749012544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192781) (lf 909815091565248544) (lf 62128917192781) (lf 62128917192781)) (lf 3490073) (lf 8855256896282189807644))) (node (node (node (lf 1237127) (lf 963864884029325356) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 8412697199984778100822) (lf 3959873587) (lf 3959873587)) (lf 745501) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 8043645207327418089526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 7231889363602151653384) (lf 12953575599) (lf 12953575599)) (lf 16175128805) (lf 1035927978913873974)) (node (node (lf 2080595991) (lf 1008908577555513402) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 8781370836397368541204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023543) (lf 136347495596043)) (node (node (lf 15503646887) (lf 1035937872303784008) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 999890383050309670) (lf 6107619411) (lf 6107619411)) (lf 3309867) (lf 900805693018800156))) (node (node (node (lf 80999653353768227677749252) (lf 8412724198492798189612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 117656804573195)) (node (node (lf 3691241495) (lf 1080963973643862070) (lf 3691241495) (lf 3691241495)) (node (lf 869299194036617376) (lf 7305793433487435923464) (lf 869299194036617376) (lf 869299194036617376)) (lf 1630363545428901930) (lf 105558753935367)) (node (node (lf 4362346513) (lf 7896107289032050409536) (lf 4362346513) (lf 4362346513)) (node (lf 936859236700815496) (lf 882786896731209748) (lf 936859236700815496) (lf 936859236700815496)) (lf 2039929) (lf 1035953267681312868)) (node (node (lf 90068884478223274941366282) (lf 126450682986572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721031) (lf 114361558040656) (lf 52232775721031) (lf 52232775721031)) (lf 3359035) (lf 1053928081825890332)))) (node (node (node (node (lf 1204357) (lf 8043591158634331406380) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 1117015860944044108) (lf 4228243495) (lf 4228243495)) (lf 6510288983) (lf 3244363)) (node (node (lf 2214731789) (lf 981883680853688372) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 8781316786604770230280) (lf 16711688377) (lf 16711688377)) (lf 15101198496) (lf 900814492534374444)) (node (node (lf 1261056276323024916) (lf 9150566945342316298294) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 55531042054213) (lf 675616915825278988) (lf 55531042054213) (lf 55531042054213)) (lf 16175194319) (lf 5637767179)) (node (node (lf 12013887651) (lf 8412679173491640680512) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 7674737329858134196246) (lf 14966989007) (lf 14966989007)) (lf 3514795) (lf 8412526031313100505116))) (node (node (node (lf 9463472261) (lf 864785691555921964) (lf 9463472261) (lf 9463472261)) (node (lf 11215908654132681342992) (lf 1117012562409111636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376087579) (lf 3457381)) (node (node (lf 5570207763) (lf 8855419039062914973748) (lf 5570207763) (lf 5570207763)) (node (lf 1581229) (lf 8191075019440519381000) (lf 1581229) (lf 1581229)) (lf 195719848542244) (lf 900819990092513334)) (node (node (lf 2214830101) (lf 8043681238323460374586) (lf 2214830101) (lf 2214830101)) (node (lf 56630687883331) (lf 6125012668180596998164) (lf 56630687883331) (lf 56630687883331)) (lf 974947) (lf 117653516222475)) (node (node (lf 12148056197) (lf 8634112159970596012096) (lf 12148056197) (lf 12148056197)) (node (lf 132506252353737) (lf 101166076330020) (lf 132506252353737) (lf 132506252353737)) (lf 3277089) (lf 8043618171436002656284))) (node (node (node (lf 9740205138888510980100) (lf 1035922479140995116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170915) (lf 9150593984532266614870) (lf 12148170915) (lf 12148170915)) (lf 696397) (lf 3252619)) (node (node (lf 5704491029) (lf 900819986133090358) (lf 5704491029) (lf 5704491029)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (lf 1892553) (lf 102259682131979)) (node (node (lf 10805829787) (lf 1080966172667183162) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 7674593213570546450452) (lf 40136939708425) (lf 40136939708425)) (lf 7986798679) (lf 1117010364392734806)) (node (node (lf 1515687) (lf 8265105225299742343240) (lf 1515687) (lf 1515687)) (node (lf 6107586579) (lf 891806190613872682) (lf 6107586579) (lf 6107586579)) (lf 3178801) (lf 981870486714155036))) (node (node (node (lf 774704907278172292) (lf 819754093328646196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11437512784544503578646) (lf 9150666047623862812768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967070879) (lf 900805696441352220)) (node (node (lf 118209782145171) (lf 1026920777310175286) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 7674737322161552801800) (lf 13356277955) (lf 13356277955)) (lf 130857656139978) (lf 963875879145439239)) (node (node (lf 123708011454623) (lf 963875879145537600) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 6051252714582900473878) (lf 981897982089117834) (lf 981897982089117834)) (lf 25233924184) (lf 1080990363466727526)) (node (node (lf 6862972516324592599178) (lf 981902372551442508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641372183) (lf 882809986475393086) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 8486466129995403804700)))) (node (node (node (node (lf 1597575) (lf 819749695282135084) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 981902372551442516) (lf 16040468655) (lf 16040468655)) (lf 53332287332425) (lf 3342675)) (node (node (lf 5435957257) (lf 1080962874132234292) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 6493929528659879837704) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6778806339) (lf 94567328809004)) (node (node (lf 85232590831888008332066826) (lf 8855446061760190873654) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 792710506137124876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943791) (lf 123154362794060)) (node (node (lf 55528357404707) (lf 9150548936441364922432) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040714443) (lf 101165405241370) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 9150395794262824747036))) (node (node (node (lf 13221666949) (lf 8043681230626878980140) (lf 13221666949) (lf 13221666949)) (node (lf 12953460881) (lf 1080987063388209236) (lf 12953460881) (lf 12953460881)) (lf 122060489244874) (lf 3457383)) (node (node (lf 10403094675) (lf 837769591349788726) (lf 10403094675) (lf 10403094675)) (node (lf 1417373) (lf 7305649318299359805448) (lf 1417373) (lf 1417373)) (lf 125909249589412) (lf 100061195714567)) (node (node (lf 10537361557) (lf 981886979388571706) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 693635712381304852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1666396739890462770) (lf 125351037141003)) (node (node (lf 1368103) (lf 1008916274136842312) (lf 1368103) (lf 1368103)) (node (lf 1008921229322158224) (lf 891802892078989348) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162407) (lf 864776895999770652))) (node (node (node (lf 221195) (lf 8412679162496524402732) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 9150621006130030886998) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3449251)) (node (node (lf 810733704834072708) (lf 8855337975369133785142) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356162593) (lf 936849886690279432) (lf 35738356162593) (lf 35738356162593)) (lf 1876169) (lf 981886982677020730)) (node (node (lf 10671579287) (lf 8855419042361449857082) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 7674638249566820237332) (lf 48933703852101) (lf 48933703852101)) (lf 16712130775) (lf 1035947770391609434)) (node (node (lf 1351817) (lf 8634058121173113978952) (lf 1351817) (lf 1351817)) (node (lf 14430134419) (lf 891809489148756016) (lf 14430134419) (lf 14430134419)) (lf 3309873) (lf 1053928081825824796))) (node (node (node (lf 1302673) (lf 8855256909476329340980) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 7231754255613330292744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 85770967351324)) (node (node (lf 963870386419851398) (lf 1116992771199762486) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13624729795) (lf 936823495189987336) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 109960223162440)) (node (node (lf 864779649745649808) (lf 1035933474257207360) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436448843) (lf 7305631311597431685142) (lf 5436448843) (lf 5436448843)) (lf 16510730462) (lf 6641602571436743295004)) (node (node (lf 26941055131685) (lf 1053959967663112268) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211661586583) (lf 8781541999571487998020) (lf 118211661586583) (lf 118211661586583)) (lf 3473729) (lf 8855419025868775440412)))) (node (node (node (node (lf 1597603) (lf 8412535047308448284716) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 1053959967663112276) (lf 16040452263) (lf 16040452263)) (lf 5973385289) (lf 3178845)) (node (node (lf 9731940489) (lf 1026919677798547508) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 675614716802023432) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 1053936877918584843)) (node (node (lf 6862900449933387776138) (lf 7379562422871689527354) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 109964384813188) (lf 891789697939456012) (lf 109964384813188) (lf 109964384813188)) (lf 1974385) (lf 126452897726540)) (node (node (lf 55528357404677) (lf 8855419045659984740416) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 101165807894560) (lf 1712209) (lf 1712209)) (lf 3211535) (lf 8043600157037493141532))) (node (node (node (lf 188423) (lf 963864884029259820) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1080989262411497556) (lf 3691421747) (lf 3691421747)) (lf 999919527894007962) (lf 3285391)) (node (node (lf 12013723795) (lf 7379562420672666271798) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 7305658325498614562824) (lf 35738356211743) (lf 35738356211743)) (lf 13208400242012121219110) (lf 981884780365135883)) (node (node (lf 720662262378037388) (lf 1053944574500241466) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7896134315035445444742) (lf 7231844334202947633172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859795) (lf 131950455947348)) (node (node (lf 10847144907794593103878) (lf 1117002666804346952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069898621072) (lf 882796792335859750) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3326247) (lf 8412580074508629049372))) (node (node (node (lf 1269899) (lf 8412697176895033917484) (lf 1269899) (lf 1269899)) (node (lf 169328347742228) (lf 8634085152666482901082) (lf 169328347742228) (lf 169328347742228)) (lf 15101321435) (lf 3187075)) (node (node (lf 810733704834072708) (lf 1008906378532192310) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691389089) (lf 7231979435594699227144) (lf 106115691389089) (lf 106115691389089)) (lf 1117024664420122824) (lf 1080966172666970123)) (node (node (lf 14966579351) (lf 8855446063959214129210) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 936849887495585812) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023607) (lf 1117012563415990362)) (node (node (lf 828759099600830600) (lf 117653516222540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5704933397) (lf 107764488273988) (lf 5704933397) (lf 5704933397)) (lf 3473717) (lf 981870486714220572))) (node (node (node (lf 1695883) (lf 7896071253637961613364) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 5903624711100845686792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510288929) (lf 1008892084880637963)) (node (node (lf 5972877333) (lf 8486466144289054965814) (lf 5972877333) (lf 5972877333)) (node (lf 15235375299) (lf 7231790286609372577804) (lf 15235375299) (lf 15235375299)) (lf 62129856897103) (lf 1008916276754251848)) (node (node (lf 1008911880453062800) (lf 981890277923520576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436465223) (lf 738672808166719510) (lf 5436465223) (lf 5436465223)) (lf 3162371) (lf 7895981168451274506268)) (node (node (lf 1351106279510458404) (lf 1035947767908483148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1108003719927611542) (lf 999907975236354118) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162439) (lf 8634103132980131954716))))) (node (node (node (node (node (lf 548899) (lf 810742496027377708) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1035951066443415628) (lf 3288719399) (lf 3288719399)) (lf 5973401685) (lf 3457353)) (node (node (lf 1695903) (lf 8855337974269622157364) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 7305577260705321746440) (lf 16711622839) (lf 16711622839)) (lf 123709957996704) (lf 810742494416699403)) (node (node (lf 5972959253) (lf 8486484158687564480566) (lf 5972959253) (lf 5972959253)) (node (lf 55531042021443) (lf 6051207673089068548108) (lf 55531042021443) (lf 55531042021443)) (lf 16175194347) (lf 1117002667811340360)) (node (node (lf 3422904355) (lf 1080969471202066496) (lf 3422904355) (lf 3422904355)) (node (lf 7449731143) (lf 101165136805910) (lf 7449731143) (lf 7449731143)) (lf 3326211) (lf 810733699934355484))) (node (node (node (lf 2483134469) (lf 7896044227642150830124) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 1035947767908483156) (lf 62126769446957) (lf 62126769446957)) (lf 8120901705) (lf 3490145)) (node (node (lf 11879587985) (lf 8043744285419708792884) (lf 11879587985) (lf 11879587985)) (node (lf 1532077) (lf 7231844327605877866504) (lf 1532077) (lf 1532077)) (lf 8634112179769926238370) (lf 98961684070411)) (node (node (lf 2214830107) (lf 8633941019886220738618) (lf 2214830107) (lf 2214830107)) (node (lf 1630279) (lf 828744804740546580) (lf 1630279) (lf 1630279)) (lf 16175194321) (lf 136347495530507)) (node (node (lf 12148056227) (lf 8486529200181396406336) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192777) (lf 936836689329520672) (lf 62128917192777) (lf 62128917192777)) (lf 3162395) (lf 7084387479601361141788))) (node (node (node (lf 1368199) (lf 981879282807242796) (lf 1368199) (lf 1368199)) (node (lf 3691405347) (lf 8486484176279750525014) (lf 3691405347) (lf 3691405347)) (lf 794709) (lf 3539313)) (node (node (lf 1220629) (lf 8412580088802280210486) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 7305676339897124077576) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 1080963973643681803)) (node (node (lf 4228112411) (lf 1026922976333430842) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 828752501322055700) (lf 1646665) (lf 1646665)) (lf 8121147495) (lf 1008923973335646294)) (node (node (lf 8486322024707295297670) (lf 1053952271081701448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151171) (lf 792726998811541546) (lf 5839151171) (lf 5839151171)) (lf 3391789) (lf 8043681221830785957916))) (node (node (node (lf 81000834017446539126980612) (lf 8855446056262632734764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 8855491117547673960538) (lf 30239992635415) (lf 30239992635415)) (lf 14967070935) (lf 810733703893778460)) (node (node (lf 5838725143) (lf 963870381587464246) (lf 5838725143) (lf 5838725143)) (node (lf 4765294659) (lf 7674728314962298044424) (lf 4765294659) (lf 4765294659)) (lf 1630361895557480490) (lf 105562176651328)) (node (node (lf 6510092321) (lf 8043681241621995257920) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 7674737328758622568468) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 1053967664244621323)) (node (node (lf 90068884532267569981440010) (lf 128649974677580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775720983) (lf 122058139484248) (lf 52232775720983) (lf 52232775720983)) (lf 3391803) (lf 1080949679992766492)))) (node (node (node (node (lf 1335429) (lf 8486313016404165951532) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 1035953265466703948) (lf 7449468967) (lf 7449468967)) (lf 66526426882121) (lf 3260747)) (node (node (lf 3288473613) (lf 1008905279020564532) (lf 3288473613) (lf 3288473613)) (node (lf 1116998273120780468) (lf 5903633718300100444168) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1859683) (lf 94567060308012)) (node (node (lf 1261056275651919880) (lf 8412724203990356328502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 55530236715013) (lf 720652912099065868) (lf 55530236715013) (lf 55530236715013)) (lf 16175194287) (lf 9328820300)) (node (node (lf 15235113123) (lf 8486466149786613104704) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 891795195497594902) (lf 16040730831) (lf 16040730831)) (lf 3547567) (lf 8486313007608072929308))) (node (node (node (lf 10000343173) (lf 864785692092792876) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795126800) (lf 1026943867054456916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6107521051) (lf 3506533)) (node (node (lf 1812127763) (lf 8412724202890844700724) (lf 1812127763) (lf 1812127763)) (node (lf 1581213) (lf 6272631650169745866760) (lf 1581213) (lf 1581213)) (lf 1603336999258325028) (lf 100060658843655)) (node (node (lf 1946329101) (lf 8633977048683239768122) (lf 1946329101) (lf 1946329101)) (node (lf 56630687948871) (lf 828747003763834900) (lf 56630687948871) (lf 56630687948871)) (lf 974899) (lf 119852807913483)) (node (node (lf 15369412773) (lf 109956800544840) (lf 15369412773) (lf 15369412773)) (node (lf 123709085524113) (lf 7305793448880598712356) (lf 123709085524113) (lf 123709085524113)) (lf 3195173) (lf 8264979100320919928860))) (node (node (node (lf 900799099506311300) (lf 1080958476085788716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 8486529212276024311894) (lf 12550856883) (lf 12550856883)) (lf 696349) (lf 3375481)) (node (node (lf 3556941829) (lf 900819986669961270) (lf 3556941829) (lf 3556941829)) (node (lf 12819292319) (lf 792708307113869320) (lf 12819292319) (lf 12819292319)) (lf 16175112393) (lf 102260219002891)) (node (node (lf 10805829783) (lf 8043744288718243676218) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 747678907909849108) (lf 48933703852103) (lf 48933703852103)) (lf 7986798647) (lf 1026940568519524359)) (node (node (lf 1368201) (lf 8486466154184659615816) (lf 1368201) (lf 1368201)) (node (lf 102157552558725185994768402) (lf 101166881636400) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3211569) (lf 1008892084881031196))) (node (node (node (lf 81605370723245044590002182) (lf 819754093865517108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 6051162634893771505672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967038159) (lf 85767007469579)) (node (node (lf 819742003734659206) (lf 1035927976699134006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 891787498916200456) (lf 13624713411) (lf 13624713411)) (lf 130857656139946) (lf 963875879145439243)) (node (node (lf 123705863938193) (lf 981890277923455040) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053955576127045770) (lf 6493974572352735019030) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712122552) (lf 1117019160485757030)) (node (node (lf 8633859947400709554314) (lf 1008923970718318668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151126) (lf 891817185730150462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375425) (lf 8265123215508996046876)))) (node (node (node (node (lf 1204363) (lf 819749695819005996) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 1008923970718318676) (lf 11745452199) (lf 11745452199)) (lf 66526963769429) (lf 3391829)) (node (node (lf 3288604689) (lf 963869282075836468) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 828744803935240200) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6778806307) (lf 963864887317676076)) (node (node (lf 120407194837147) (lf 8486529194683838267446) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 101164465717260) (lf 125907571876035) (lf 125907571876035)) (lf 16040911055) (lf 123151745384459)) (node (node (lf 55528894275619) (lf 8412697187890150195264) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972615) (lf 738678305724858400) (lf 14966972615) (lf 14966972615)) (lf 3326217) (lf 819740899189112860))) (node (node (node (lf 13221798021) (lf 8486403088396713525292) (lf 13221798021) (lf 13221798021)) (node (lf 16174817457) (lf 1117015860944044116) (lf 16174817457) (lf 16174817457)) (lf 122060489244826) (lf 3391851)) (node (node (lf 12013707411) (lf 837769591886659638) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 738665111585325064) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 100061195714571)) (node (node (lf 88521223348365) (lf 1008908577555447866) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497987) (lf 8781343814799604269076) (lf 118210990497987) (lf 118210990497987)) (lf 2023651) (lf 126452897726548)) (node (node (lf 56628540137507) (lf 1026930672914759752) (lf 56628540137507) (lf 56628540137507)) (node (lf 1080978823360086160) (lf 936838888352776228) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3211559) (lf 7896071240443822080028))) (node (node (node (lf 352267) (lf 8855401020266358947884) (lf 352267) (lf 352267)) (node (lf 29140480991253) (lf 9150666042126304673878) (lf 29140480991253) (lf 29140480991253)) (lf 12913153249393756454942) (lf 3473785)) (node (node (lf 85771907383428) (lf 100061195894838) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028272) (lf 101164197281800) (lf 175926223028272) (lf 175926223028272)) (lf 2040049) (lf 1026922976333217803)) (node (node (lf 12819095707) (lf 9150566947541339553850) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 792714904183635988) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 1053962168632688730)) (node (node (lf 1515697) (lf 9150566955237920948296) (lf 1515697) (lf 1515697)) (node (lf 14698569923) (lf 936845485422542896) (lf 14698569923) (lf 14698569923)) (lf 3375413) (lf 1080949679992700956))) (node (node (node (lf 1433745) (lf 837768491838160948) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 7305541231908302716936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690018385) (lf 85767544340491)) (node (node (lf 7896026205551422750854) (lf 8043744286519220420662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161600707) (lf 999873890375893000) (lf 14161600707) (lf 14161600707)) (lf 62129856929895) (lf 109960491597896)) (node (node (lf 1008894837821505680) (lf 1053947873035124800) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5167996997) (lf 720658409657204758) (lf 5167996997) (lf 5167996997)) (lf 16510730430) (lf 6862963500321660567580)) (node (node (lf 26941055131661) (lf 1080981565829988428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568553951430) (lf 936856480538820676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522881) (lf 9150566931048665137180)))) (node (node (node (node (lf 7158066364012550996100) (lf 8486322023603420708908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 1080981565829988436) (lf 16040583343) (lf 16040583343)) (lf 8120901717) (lf 3277149)) (node (node (lf 10805715085) (lf 1035926877187506228) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 8191029983444245594120) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 900818890580885556)) (node (node (lf 8043618172539944263818) (lf 864793388137316410) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026930679425286276) (lf 936825694213242892) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856716849) (lf 126450682920971)) (node (node (lf 55528894275589) (lf 8412724209487914467392) (lf 55528894275589) (lf 55528894275589)) (node (lf 62127843434569) (lf 7305793446681575456800) (lf 62127843434569) (lf 62127843434569)) (lf 3260687) (lf 8264961085922410414108))) (node (node (node (lf 319495) (lf 981879282807177260) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1117019159478976596) (lf 3959857203) (lf 3959857203)) (lf 794715) (lf 3309935)) (node (node (lf 14161207443) (lf 864791189114060854) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 747672310840082440) (lf 34638576148511) (lf 34638576148511)) (lf 13208400238163494748198) (lf 1026920777309929479)) (node (node (lf 2214846491) (lf 1080966172667117626) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 7305631310497920057364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763) (lf 131948912214027)) (node (node (lf 10847144912192639614982) (lf 963880277192114248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 7674737338654227218470) (lf 1728595) (lf 1728595)) (lf 3195179) (lf 8633941003393546321948))) (node (node (node (lf 1400971) (lf 8486484153190006341676) (lf 1400971) (lf 1400971)) (node (lf 12416622741) (lf 8855446081551400173658) (lf 12416622741) (lf 12416622741)) (lf 123710025195679) (lf 3219847)) (node (node (lf 98966516703364) (lf 1026920777310109750) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953526433) (lf 7305766411889671651336) (lf 12953526433) (lf 12953526433)) (lf 1925227) (lf 900825487650652224)) (node (node (lf 1318945) (lf 8486529196882861523002) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 101165002588180) (lf 13490512009) (lf 13490512009)) (lf 16577781975) (lf 1026943869403299936)) (node (node (lf 1400875) (lf 119852807913548) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 936857586492899398) (lf 5704818709) (lf 5704818709)) (lf 3522869) (lf 1008892084881096732))) (node (node (node (lf 1302663) (lf 8043645206227906461748) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 6051198663690790535176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510223393) (lf 1026906486007955484)) (node (node (lf 2214780937) (lf 8855401025763917086774) (lf 2214780937) (lf 2214780937)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (lf 62129856897071) (lf 1026930675263766600)) (node (node (lf 2617548835) (lf 1008911876090396736) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 747680007421476886) (lf 7449747535) (lf 7449747535)) (lf 3187075) (lf 8043555121041219354652)) (node (node (lf 1351106279510458380) (lf 1053962166686400588) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1108007568553853078) (lf 1071965570348023878) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211591) (lf 8855464061865049227292))))))
set_option maxRecDepth 524288 in
private def p17115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6360c6818f0a85327602b82050b4101ae03582b500d1326e0bf81a0993305440454c9782a6022a64ac399068506260c481ec992712c4648cc130ad10cde19b801e98ff011463f4c8f87a231b2646cc8d0de60c3438c4c8d86220c2437f4c8b856605d2644c44313cd280e2268a0298af315c2714c878a4632162c58656990731846064c8191e211044844c7f80920fe263ec35b06ae2e2a63dc05f0432022a63cc5810b2516fe102822d0b7e078a63bc155017603da1c8c39706850bd61c882f4853f055c14f821905a10c9624884ac81bf0f4421b40b5816a047206cc0df001a036217ac2f5067d0c6e18d8011064931d62ef825898e7014c02b81fe875b0eb42464c718496098a2f4c5e90bb63102637c49f09d931b608c843698d719442b54c698a7210d2272c05900ae1392633c16b09153196287850d011605ac1d8848a98c7143c0454c618be60b620b5c16f02d6022a39cc15f091507fe11381fe8e3f1ce438f4c5f843e146a39cc44d0e71317615b82d883d707ac2774c5b847e0a6262cc05900ae314a62bc6530c7131561c683b10115314e24984e698a30e5428d4c4f80b6027c045460b8666182c026464b82a602a43254bd3894613b25e8cbd317aa0d645e84bd3869a0d4c5e94c4d871e146a624c3d1086930ee0aa80bb0239047e1e884590869030e08e811f018610d261bc55d0ae90be6230848485ef0be417b8542986b0e2c19f46638a1a15d21a2c39706891986241817a8cbf156c23085788c9b057407746498a2615d2322c50709e118b60c081e50c5a069231fc49f09e50bce17982d08c7b1654026463b87320bb419f463585a2156c179c21f0ae901b62ad8574806700cc03642f185e60bc42a146338ab611842ba462d8b6217022f2c20704fb023c01381fb0bc909d613a853b04f918a661d83328bcb014c61b43cb807e17921dec3cb077915fe020857e8bf30df462445bb841616ea026c03b009906ee01f81ba80cf014c03341e580ae079208ac05502290cce020833286630104198433580820cd20dfc03f037d0da602c836883cf015c0f345c78cc2171a2d8c64d0b6117de2fc85f68bbf17e42ef45cb8bf2172a313c6290c4d186631486188c1318a430446258c8a18ea311c6450c69181e32286068c3f191431645358cc614d22f6c6630c650f3e2f683ce8c3b17b431246138bda184a30ac6230c7d16ce31185b28b0f18f42c345ad8c7a16b22c0c65f0b0116be32f85ae8a6b192429a44538c3a114a2c3c61f08a50f3e30a83ce8013161c00445838b0600222c0c581001107be02f81ee8afb017c2be436d80c20db2036c05b00d90dbe030836e838f011c0e341ed80be07b20f8c05f03e1062e02f818a867f012419f40ef808a03ba07ac04501e903de02280f6809f010c02740f3808a03ca078c04501e1047602e811c868301241a0434380920d0a19ec2f50679301e0238c068413082404b82d5045916fe61a85be8b3f12cc18f42c18b3e0b021a2c0490689170e283857a8b57170c2d5465d81520eda2d3c65d0b4d0196029808f03f6009c03241bd807e06f2625c02d013a30c2325c38d011508c6118808a8c1717f42c8459d8c8e17e42fb82da80df01bc305859c8bff17fc305c65f0c150dc63258370989300ec1a883328c97005404545a38b4601ba2f2c5e50379167e2cf806e8bd7198432585348b3f167c31e85ea985b00240378c2d0b01171631185c48c0b17b43024c478be60b6a0f1c05703c5179e33085e68b8718f42e145f38ca617ca3c8cc45114203343c84c458196034c3f246558b8a002431185828b1b163430c46538caa194a2d0c5a100dd185e3308616988703e412d4c41847e096a612cc2504b130fe11f8258987b0e3c0454c39808a056c13880ee8b7319342dc45958c9a1652619cc250ad1166632f859880d7016c03545bb80ae00fc0c28c3903ca16dc32f85be80d7028403545b5807e30e22c2c08f03f608ba2bfc5b50b7615fc2c285910c0630cc02646018c9a180261dc5bb0c46180a61cc185037930de032822d0b3230d632f85ce8bab16142ea4c3380060cca618c05b00d501a602d8068985730ac2da4c2f8cba16d22d4c65f0b5117f632e85fc985b197c2ce411f80ba047a615c65d0b21173602f85cc8c8716142dd46378cc218da2f2c5bb00de16142d045cd843207c2090c05d017604822cdc22d00de173432e859a8b17162c32145e380ba04822c7c58f0bc5175e2eb85e48b1b163432c4c1b98361792614c23f184f15ac12d8c258ca2176633085d88b13194c2c485f305ad308e16c826d0bdf17bc2f0c6630bc1175e33185d6984308f412d4c1f81d209b2432c865088e212a60ec5530aed16962c685a49837198c327461b8cc6186a2edc6550bb517ee00c801b094d07be0c7821b03dd15f610c81ec879b08ac0b282da877b0f0c1e68315862a00242fd865d0af90ece1d9807907793066006801b06392c6e58d81fb17a50cf602483910679305e29b853d07f511ce0a984728c431974310417d8166035a0bcc17d00ea05e21ffc5530add0b8617080a7814e08ea1fcc3ff0a720fe20c5c18b03d930562b484ad18271944315c6610c5530461d583af0115303e2a484130ad530362a5856a9817089c2924c09848a0ae414a4c078316085c0e34c05844e07f2601c3a3074e2832600c32b06b9) (ReplayFast.packedGroup 6 0x2f8c3afc25f0911023613e8b01011a0504142c48d04bf004c005825f027203520a0c04900862b4c56b834f15a9023613e8b01050a02345a481408b9f16bc2e7414189060502282c34b15990506022804302822a640808aa68283010c024804506962a6c0808aa8811b01cc1a38083076e14742418049008a010c5778a9d155605043af8a7900a602342938af9070e1412190c073068e020c1db801500160c823afc073001601aa3a6c54b07d330cc610428580862b640218af707d231fc0238ac100fe01cc24484270e9a0a1409c81748dbf3234385830b0e6517962ae8cda84fb179413e86df0ec60d1c0418073008e010c398841b16822afc5a48ae906920c3457a875f077632cc2628af10ec12d0613e86df0ec61cc420d85e5068e0054005831d069a0d441a3808300e6011c5fb8bbd16822d541dd45e584fa1b7c3b18347010601cc024804316921cc420d8aef17e60d5c1868bfb0ebe13441dd413780fe01cc024817702f6048c09b82d30bca2c725b3c6510bb230825b2c049008e2f045cc8bbe96c72ed41ad8bb296c32d9c1ad8b689603010c0248b01150e0d1c5b48359163e2d825aac4b909921d825a6c35306a22daa580c34716020d341a9801500160c745b24b0180862c041a58a8516930d1c58fc01500160c72580c04315152a2629a864e8d1f2a2c1a78a8884fb11d413e86df19d633d41a3804319c22bd22d8c53d0a6e0ff2070c2070072168432180e1037509f667583470d1e0d4c13e856d0cb2189c240808300e60ed402280ff172109f634783530b6233cc6758347010601cc58083bb03a62edc0eb8bd7008e2f0c1038045172201fc03980ff174e05dc0bd8123026e0b4c13e8b1e96031a3c1a9834d19d60d1c36f8015001613243b78b0106422d065fb8cb317f12c061a98347010601cc02384b9076a2f0a347c6df19ea01243478ce317451a3e024804501fe2e3a12ec5d904b916c66758347010601cc02485b1076a2d9a2d8ccf319d60d1c00a800b069a33845b1831f008e2d3403f8073095212cc5a4802302fe1a3c0f981a50b6217440eb8b550126081c11682d302ce05ec5a0468f80e6002c6188b010d1e07ec0eb8b548d1f11243474cf399d60d1c041807319f601246758347010601cc1a98cf299f70ed45f24bdb869a2f6a67cc34719c133ce1da8bde99d733cc1ab835b19d60e841d3834700922fcc00a800b06421c8a67bc0ff165533ce36f8cf319eb108420a874299e733ac021804915dd33c616e817a99df05fc6114ceb874e33ac1d0872280df01bc1b44ceb86920d441a7804319d62ba2676c2eb06d133ae00a800b068e0c8626883208a0b011c0218abf00722be4578820f0a0932b62ec825897b312442554ae3995a15b2258c19b0961182e54f8ad28003001c000860a81cb111c37a40e181ca03846164a9f86a20d5c5ec46df953e2b8c36f83ff051a01fc039817b09b6012402180150016134c6758aef06920c845744ceb809201141a88b8f19d303fc5d146df89b62a7c03f8073008a010c009800b07fe0a34145817b0dbe2ddc55580fb01b62d0a54fc4db153d2e66024804700860d3c1ad8abc964b31d41924af18092010c57c84b915dd2b8e35d808300fe01cc022804302f6136c26b83bb153e2bd45c880ff174d2ab6023804500862afc5bf80ff17312a4e023804500862ab4549810916492ab60238043020603f454046fd8dfa1d1c21186f88dfb103420886fc953f2a7c20e84190df92a7e39884230de91aee14683fe87d30124022804315ee2a7c1f48af0850b01140218a9f050a1aec0808ae305ba2ab2673cad702022a5a672c0f9152d2cee59d80ff020a2c9a59dcb3b01f62dc2671c07f00e605ec157817699c3020c03983b495c701140218a9f04d22b8a66fc761088e1cda66ec5d904b51b7e37e81670dbd336e02380450592093c13f4cb3810601cc6594c23840e0f2a2bfc57f0379051e0a28147184517be2f782d899b305fc31ec20f037902761d4863d0c2100b6016809d009d0e661cc833e99af0bbc1b64cd58aba15da44ec03d0296168209acc610ad902d609a80b4823f047c44e8cd3929a113449f489d913a197c2a582c908c2334c3d28c8f1999334e44e854b0cbe0b2422788f2999f121463f8c10823f0a44666889d0a8a307c1e8846101be18cc08f8395199d33461ca84eb05fa0dba667c65f0c66087c2308c9f07f631fc0b58c3a999b3334221844113d133365158ccb889a280244ec549143e11344fb478d8f1a032c06987e08f1b1e34066889c875b005400583ad063d1a96352866701a619d2352c0cd01961a92664c6510c5612aa663c4930932283a662c50b0adf15642ba45578aae0a1c2b74cc3861a330624984aa997f158c1fd4cbd8aba0b0c2bc4cbb861612aa65cc56307ed32de27b849909c10c6618b8319003d31d663a8630996b0adc2bb4cb38a4e0eea387c44f0e1d32c6157867119621c3e228870e99630abc22786718cf211343384caf89ea15ea656c6510bb23102655c41f01a6309a654c5df0cb615aa653c4ad0c3e177230ac23d0196096a282c5050c2a16822edc5db187d307e030805d08ba10e22a8c551183d3296030805f0c89328e24984ac8b1f152c136856b0b1e196a21ec06100ba10f2650c54b048a0ae461145558aaa15ba64fc461091110f61e884670879)) (q (ReplayFast.packedGroup 6 0x27ea5c2c44d17090976069825c9717110422689fe971311042238a5c8fdf110422387ee970b110441f4b6b88822d925b3c23d0bd631aa5b2c44d111927e6220844d088e27e25b0c45110752d6e44484510f111f6622687d88fab11343ea4b55889e1de23c3c44d089e1e1a595c44d11210b2e195840f1655046e08d82cb086e14e42bc479f888e1e7a595cb2b0ad517b62f6864e9657195c31184ba95b7057c62e4ad98922151c60a48018ac209ea3fec08502e912be56c8c0c8473106c6064231847208c21b3c2a7198a2b6c15484d1095e0d9c3bd87e50fc61e643f08789033612646538b488f03154c2ba4367854e0aa426884af0f022cac56d83670ffa1e8c22884931076235c5ad89ea8ffb33143d1849308a220ec4f288d70336153c60a47a388a2278a3c0c4d1095e114444444af854e0aa456d8cc5089e2d845aa87d50f0220043d187fd0622066c248823d18ea12ba5aac36715b60aa46628b5516c6113424987790f2e1f645adc19b047a154c5ad825896ab2d8c2268b550a8e1f4a5b1c44d0fa12d86154844d0f0d2d6e2ee86250aea13d42704b578a8e15a25aac44f089a1de40cd849318292d360cd8b49847a09625a2c539086d1f3e3e78b450f9211243ef4b45889611444f047cf889a111c22787ce96831fa422889ea966f25ac22887b49657279c22887e4960b0e242424b01966e2d140928b0495b70b242ae857895b308f46124acd8ab6150a560cc4104b608f445d425d84ba15aa55cc28304e92a9e15c8c829537012c383470380961c0a546c3d3003d2a26623856a950b152c2b44a81873a148244ec4990a8e0a123e6c5590985108629e853707ed102e2058421137d09a613482da84bb0974328476387aa150a19dc33b0905175e62d85d7187d1d8619584ba8ebf2d9c6064747829a022a38bc04b0cd9105e02586f4882b154c2bc4401882a105c20089d08e2314cc12d409d812a02720f7c53f03dd11de2a4847680cf009c03342178046326a035c0a100d5062e10b818a8dfb114438b46df8992136419f46a78cca1b5a000c4b900011a3e08c84388ccb015402b8c5a8c7b0e6c10d808a8be7066c100459f889a1a8a2c6c6a3089a1a9a150c2c319a907be15082a703dd15fe17b8c348a531494642856c898b024c000c0010afd120e2ad83d108ce0fda23cc46701bd1036220840c88ef10141e083f0881b113c22687cc82fb00bc0be439989820e621f3cc3705a10f962d785b6875b101c2068413146d0ca62a38491199215a2184c08300e6012402180150016135426c832307720d92142ca890ad1097e25c863c8097012c12f8045050a0d4c1a68b4917150a160228043068e2a741a58b1f153104ee0f185c5193902361ed85428097012c07d804b01fa010c046825f00960d1c03f807301f22aac5a48ae906922bd4142817b090631fc57b83ed02750a161428ce0811b010c184825f1692023456b43099692097c1a6835317b909a62f9856c84bf097c134804a85c3089c16d428582e20a2435242698092011408480fb171d097e024804300962bbc0218049008a03f454d414b868e1b7a0a0cc850a4104ee39583090e21019e0fd80668273195c2b6413783c23022070c58d0ad902361a9834b15a1012e046845518fe011c0228043027204ec0a083ad009603841c28137159e2bd454e8abf0136081c1f6866503a6227455b864302fe06ec1348ae1090a01fc0398cf104bd04de22a8c7f068e121437e40e18092010c22a8c7f008a2bb45778a9b08ee0f9c2428746809705040248045009603841ad8103171903860248b6508aa01145ea8b8f03a62d8c242813719d1012e0a0845518fe011c022838506a60d445e18b9117ae074c0a583ed01262edc332804b02fe308c19480e08277023422a804505c20a1467c83e506a604ec3af8b2a827702341f283ed02720b841428cf906a6115463f807f00e614a45ab80ff08f2074c5a1817516960ad409d869703f62c0a1f2c08d050a33e422a8049008a0f943af8b2887cb0234170828519f2115402481030ebe2da2142c2e1009204e41a3804700860054005828517c20d345ee859f03b90a16024804506a60a12170c08d08aa31fc1a3808300e6012402184c515a62b5c1f2834b15a20edc02380431572012456980150016149c18f82e115b5131667c808d098a14a622a875e898b023422a8c7f068e020c0398049008a010c5438a7b15160fb41a58a85076e010c0238a8100922a1c00a800b0a4e0c7c54682e1898a0b8223cc2df091104e6021813908f2075c5414479827211e41a981d716bd11e602481d716b50eb602483ad169a2d821d6c04900861a3c5434139811a04e40eb814085c312e43a5413988aa0d1c041808100e6004c00585290776122409c82e105620372142c103170905060248141050a0d4c190c35117c90a165f0827d86b62f7a12fc45518fe01140218aab15ea2a7423c83ed0e8d023604683ad06a60d44580827d04be0a145f2425f960209f404683ad06a60d34022825f06422e8407f8b8a84bf120c12f8be6875b2c0413e808d00920eb43b0835b050a2f7a3b0c049050a2f822dac20b0b690eb6046804500920eb45c7827d16021d842418ce8875b02341ac827d16021d842418763075a120c0248045173e03fc5c443ad89a20eb23b1c073068e020c1db47618092) (ReplayFast.packedGroup 6 0x7a238c55b08e215e212dc3d105f50906120825a95fb110c3e5413d9986106c61a406788a2019a035c06b0279295652a8407147d00061c3800095f7146c1cd857887170e2c1a1462999b615e2299c53307e1174e24280a90911049658085d316062cd40928b428ba718a457d817f15fa174c598812516792bf659f81251665174e1c385d295f72cb40928b388c532bf457d8aff070e05fc2e9c2e7069618a22d6c7ef0a4905a60b485ad0ba52df6673810b01fe2e1a54aca95021603fc5c14a959a722a522d4c5a902292a46548810b16f934e60808ace95232adc0808a909a6f110c3bf418d831a07b2259c39319ad00de25980368b7f06342be4205801a081214bc245052d05660ac811c8b37057407a431f830207d42df420580360c7a0aac057040a07d42cd40bb8176055269ac0f501e601d4006804e9a6700f401f826e9a6300b40ee4d2f88ba10da66ec0b301e530560ad80f48a5f034c66e445b88b62c1421a41b3836614b429741b3982a15a201bc037036532ce223883a85fb14f421b843b05fa32ca696c39306d934ae2a0853b07f534a6212841f1091214668888509a4f119c62444c5840e13124cfc99f088e2602175c14d023907c61c082eb0661063e0f881ed031e13b2692c49f09dd321628384ee96fb03fc5be43eb87d614d20f5c4a303d506e60dc84bc98f30e1c0bf8628852b179c14a470b8e2a111c224870a8fdf32142b447df85fe0e741b2473198f20132135c245057209aa38ac715089a1cc2047c7ef0fbd019e0478066828f04fc0a34629897218a412f4d23806a306406b4d21805e013a68fc5590a3215da471c8f1089a238a68ec4f50a4133a60a8821f090a30f60548c3c8963089c67484b099ef05cc66d4c6198c215a2672c23f184f032c6134c638a1a318a66dc2c7058a022a64dc45d09151d8e5af8ad701f62e1a1dac3b50ec52f1e589843a97532ea44b7844d12f92efe29f853704f126d664d8447089a26d25d5c56319b507f60f081fc975311045df4b3b96762a946728a82962b07d416b4b1380c233da588cb11178e2c540fc8baa96232c440fa81fb16252c4658881f717510856223844912d5084e109821509dd346e10981ec82ab05540784d1982aa02ec0774cf785de007a545cb77168633dc5454b779a2e2a740828b769a2f03e407d8aaa85f70bec1b6439784f609dc0ad80f0867f0e5c19f4a37822e10da50ac27b138702fc2a147638ac61d8a284c4f30a1207b21dac25104a6007a1c6c38d0769108e20f8425138510262048423146d265650a89949a2b158c1ea82530a8502de05b80b90a85344e129827698db02f41fe4995932a262250ac41f1429274620f89d08d1f31b43478d0f87ae0dba52bc41f1a1d2856209897a93a3104c50a485990b2107420389d09487290c2038a56932b101c4ca4d11883e104c4224d0f88262872686cd0d083610144194d0d908a103c4184d0b9a16106c20289ca9a17285420789c090b3288420889c890a3214420388589a130ff432683f69a0f124c65d4d05890a1234231816a85db0bb41a04b8583362e12681c44111b7113446d4c8f81d22e1a644c8471733110c41d43c387860f044c54b6b88c23312450c44d11412c6e5b58b988ec313dc3b0445988b2323a514cb1b176127fe4ff8441191127fe4ff844d14512e7e5018441173d280e5018a2c98cb31942ba48dd91d6113446e4d01888e112446b452f8a5e12b209cc139095928be1138c0b08fe0b6a502c1a7035a007a4f1ca05145d187e22389e28b97172c60241398c3e04e2237c46f0ae9304e609856c8277081409d4b678a962d9a67fc5671827304c6514a05889a2812674c6310c5617dc32082d719d2148a1b8c06106e133f611e80d304b51826304862e993b089c64e4cfb887e111c4234cf98926138a2e5cca30b9618c24e6c447139916762ce85248beb089c60585f505ad33d6237833907f1278e22489e2969b2d3441d4cf391da03a450c44038a92100a678c45507dd311e6238a328847108c4e445f58b1617d2675c5590aed33a627a8ce3856e3072670c3d31599336e1e985429993089c2914a0d889a282a44dc44708922222447c89b089a223a4f5ca0d088e11244f54a0d946e11345064cb387260dba656c44913cd329e32b8623097932760b382da93f3003c00e831c93c327e44f04c9b935e11244e14c9188ce323a641c2270b11315e62b85689207110422389028817152c2a388ee8813106420e89d881c303841f04403893213dc1654401880610042058408939b10fc5154403990627342014c83942e28dc20789c2939b101420d89cc880727642018a4c8813288420489c898eb126427b84e298d715ac62ec54b0a92230a62dc22705ad23e62a4854b11f1216e42d84431081305660a86510a6232b2297c52f18e9297652e8c47889210fc4ff4a5d94ba110c5044c37895a30d66098566986300d418f4c2589320b2a3fcc7f90892112c3e847bb984a25c422887ba984b112422587b28ff3281422887f8984723a421f88ea97cf110c3e44a2391ae110c47447df944610fc22287de9447288c22587dc8b1316242b44be392fa2efe221896a976f289c22189e49767289422189e2974f32446604b9f888627aa4f0cb9f088610fc4f04b9f93be11245114b999132110c44447ef889e1fba5c6c441089a))) (q (q (ReplayFast.packedGroup 6 0x18f20abc157053a2aba1b9c37309c10cfe19f8c1691eb114422687c48fb31dec22687788bff2d0422787d8880f17fc203841f120117fe473841311e9157e17a855f07f50eee05583ba80072fa45d68be517c2000c5dc42d585aa17fc0f8496f892232ea3dac55d08ba15e22dec7b50b7a0ad404748a58ab611842bc8c9f02a20bca42cc4610f711fee0808a7a8fef016c101460988821fda2d8c609088a11444b7433f867e16c231ac4610c691ee62e9817509111ed615a82ad08c2174c244817508e305442384795888a28b204fc09f02e91e2e3c584410f1119865f387dc8c131ee422087b48ba31e5406680cb114916f615a82a7043911e622484510ff50a5e15c829685fb12d432182fc843b0f4423384790ab630ec1fd41c7980e071c10e8d248847334421a406d8a0e01b21aec60906b90d6e054899886af054c33042d5870233b2090c4750241097e1298a14841f152416541d981fa345a0a4c1f710b1046e236811a804f00f40a485a08007009c0018b16804f05fc12f8c2f0b22009c16a8ad700ca07645e7400382fe097c2dc85d1041e06440da8003179e077404d851f1386312a001c4b919b230bc2c8835b00060b541ab435b897233642de86050bf20d5e0ec8ad686ab0d542118353069e0d2c573435586ae0d6c1ac835515d90d6e5f8835b15c90d5e1ab8bf28c17182c5ef44ff844613fc2914a47857228da28cc0e90a3128de122855093db321c2b449cb838a2ae24dfc0e701c630b24ccc38f158522862098c8e8a4f149c24248939142224a1abc35717f524262e983b7090916662a0824f04a204745e340c1874e3002033c24f01820baa032c5b70b32019c03248f78abe0ff2234c469146d236e2ae839683ef109c209841f137d018e03181f71611229e12285ea8fdf151c3f78520895b066c31585d9170e12b2429c03d0076044207fc0ff020229e228bc55908c6145c2ba4337997e32e4076833680c7018c0fb8b7903f62e023fec00f0032035a3f9c0770ff91e3e3c780cd0196227a179c2f30af11fae1c4836c8eb3078463a40b981722a3217bc2f70681117e22f8a368eaf141c2bb47558572058c59e46d3862212aa323c12113c1142e0b181348243152428586330c8e229c2a588f70a8a15dc2a38a470aea119416481c505620a04125827b0242214c4a780f100322854059857d09460acc52487eb03c22e4c0948b508c8f142c31985490a8e291c2a588f7098e29142a285770586262c15b8647099a272a323c427160204d44298163056a1faa28cc56d021a169432c450b8eaa142c52f8a9713c214642668b268a5b0b0c32f45198a2e14642a4854b0a5a1d643ab8a491212118432f82cf0ba6022a296c54b0a5a191c36988db11d11b4e2308cbd1751191e296854913160abc590452d868e146427a85490a5a191c32f894f0da6342c2b646d38cae162c2918227054e214a323c5490a96191c47b82c9129d191e2b98485056e13d42a5839d0a42191c2fb8c5b0da60b24153881a8da722e436986d5059e30f464f452d89ea152429687f3073a148432086470c6e17dc27181e113da266456d8c9e93db197c4ccc853056a2c823f9c4f5090a118421385490a5a15b432886570c6e162c270852106ea27b23aaca970a92151c2a58755120e296c52384610cbe32f451382b7043e26643f9851b071e2ce44e9841b0916057c09a4b398cbe0b3c2308cce8fe7151c2a589070a92291c230865f059e289c3a98755167e0ec43f94b279366270622689c096431fac22889ec952f151c2888a97144d1fce227848b02de1fca54bc54713fb11344fe4a5f823e297a3c9ca97019a034c3c94a978fce032c45147638ec61f7406588988ec70334069878a875b0eb43b18a83883e109450b4a4d883e2ce2510c0610726325a3b1c3ad149a0eb420c8a2082131d8c5418b2702122a5a541c10301fa2a0a1abc42306ae2bba552cb7d15492c2e11e8c26960f13dc2904af589ea3492574c23d0a5e19446074ac3843e3262012c02506ae02524e1c1f3045d0b561a88094837f06fc01182d48c87127c25a46138022013a1c3c61307510cd605e89c285ab30ac026415d82ba03c2104c2090972180c3218cd8812b0254026420989720b9c1c3833482d3082416a814302d1108e2118ae906a22fda211c349069a2bd2204c409084e108a558c44513f517b65ab85ed15612a965ce8aa502062dc2558c491097d07e6081810902162c820fbc1f703f207d458541f7960e07dc5bd477595621dec06987749563032c06688088cc7118c331478f8fc6034c3c74aaf81820472052c0a51a4129ce1558a71855e0362537c04b082e113437949e5889e11444f2470f981a306c60446718e1e19c23adcb5d168e2d4c5a8809b063d1d063ad84410e811ebe3d78a7114de07d45394a7183ee07e455847af94e22abc0fd8ac2887710ec3d784470f5510ee225844f1289056621d8159086930d661a8cc08f5b1eb422284410f551eb63d6844f1285315e02f80610c7d01b6233806c837f05fc0df4c338a9630cc5a44b878a6209625c1c1710911081e10381bc9687071c0ee4b3f98c618ca59ec54b18c12ce62128a308f2b1fa40698794966b11244f24b33847e078414c4b31894613ba596c49909ee315a581c2d709ea32d2580c19b03652bfe28882a082ef028c0bb43b5876a) (ReplayFast.packedGroup 6 0x75c00080130086002c0228aa502e20c22009c015000208dc04180490086004c38a83bb163e0d54072401380162a6c070800102e21bd2005c01300160094000828901ae296a012c0150002002c00980d5008a010c3528109004a0b8c026404788261462012c001008a010c08482e315150056012814b002a011c53784d900d6282c0008171008a010c009800b01b61cac54540479536009400a8001010601cc26c872507720c945c14025829600541ce80010092011402180130016011c34286ab01aa0424065828300962a6c03f86c9004a136430a876f0ee617742c5852109722a1c5b481031651011e073814b002a0e7400080470086004c005817b0322037435281dd01c20a0c26c84cd024a1a840218191008e07742b486510c560004141804901261a0c33f86810cea19a420f807f17b21fbc574820916d1024e2b486510bb23084049417b8296002c00980dd008a010c0bd81d30d4a29fc5a58103164505ee005801301ba296a0a5c2ab000104962a58547099a1b1200aca6f0092010c0738365002a002c19140e789aa29ba070c0010096105c14182890d5a1a7c20f854b01a62ba42208b0b18521be437d87170d961164385408181a630a203fc04715262d3a026c1f90ff6049201ccaa316de040c5cd402389ee3322003c223152d0006025808300e6001c0a5803900021c0401283b7004500063708a5f0096001c0a5803909b6074c266876f00460e74026874b0a92303c20985ad0cae1964111822b0b16189c290800100fe0202000c049008a010c0008aef07da2a72000c049008e01140008bc1171e2ed407481be8003011c022800107da2dfa040c049008e010c57b8bc500022ff203fc39d0dc2115403f871508ba1d4c221871c80ff059c240404d98fe118466f40398e0a13343b6402589961334383402394be012c003802503ae020c040807f00e601240228565004600e407088f718fe0f443e6846106e20132070c4cd0df100e6025804900861c043a5836505fe31fc03f807300920114021855b08c20ff439b817b149a0efc5bb80e0804b131c26a8700804715940a580250662085c024804306ca0bfc26685490ad2195c2c586510c56001c0258049008e0114021871f0eca2a3420984ab0a46148424b84950136008c5778abf153a0df40738cee80470124022803900460254398859101c617f42fc8b8e842f009452f85490ad2196c2fb81d70092010c199836505fe104c10b851f09ea1b842b486510bce18ac003804b008e01140218039099a1c7c3b2869b151a1dac25582a7091e14c424b849509de1b6463c81df05322afc5bf8091015e008c39843338aca052c198c4dd0f9a1c0a012ca5f0a9215a4328862b03ae001c0258049008e010c1ab86ff0826328c5d3833109f2147c173833318f2181455f8bc30b2e0092198c5690cae162c198852086af0124021836505fe2e9c2668764866315a4328863700961bfc2498ba706e61bca192c45d0eb9052e003804b09921364380404d80fe01cc0bd8715000e012c3708167009a109420c8742809b01240218aad15562e8c5d28b9b07021312003c007009a29ea092c045008607e454780fd14f9013626d8a6e800f0494026800714be075c02586f30a8e15a432d85f7042e1a3422882b50cd9001e26a80070295085e37080450086089c54a82e082971c643994125800e012c26c84d10dfd0136544873c800f001c026406985722c54604404d96ae194431584910952013436984ab0e7a13640a5404d80961bcc26c8722800f1b8452f8b570ca218ac24884a90aca12dc02480430a3a0c94255802b05fe01a41478255024a08ac11384dd06ca0e743f784f509fa0d5c27a8b570c9e12442a3804b0bc6179402685910b2617f42d781a1042e001c0c185ed07d60cc22f2c04700862bc455f45e38092011c02286e716fd0d5e2128715082618cc1588696824b147425485470aca12dc3ef84dc80d314742548565096e137452f8b570ca218ac24884ab05fe0c9428e804900860d941ce82810fde13d403585e500d101ae0418073077101a6024804306ca1764005801301b601fc0398049008e15742ba835708ba178c03586a500d204943358c410ccd2a5e2a384f713d92a3664987648d43199c22886a0951311343914719889a1c623efc04900860ca43ef85ac8d631184047409388a21ac2048c09101262a2252fca5f15191d76221875c951b011402180130016036c0844a5f808a010c52f8aa494f71d0c226872494bf01fc0398c8a8e57107c209872a94b7011402181088deb01140218aa4829732340a586f48a0b2b2c2828ace945b2a3c1a68b74942b12446534a0b88c231fa3e6c049008e128c28887cc8dcf12e45c746e18dce1134370421b89da13cc10d818c9263282c49483a51261282e1d083a7127d044e0b28a890126044a1cfc4f9073e14824e1c4f706e614823a3c2c90ead017602e8746886310c41c982fa8a3f2fec28f8bd4876b2eac1da43d9878a25f21ebc3d907ae007a4ccc45113d124062468153090918f62bc8ce90911138e2b486510c6e27b40fa84e2863f151c27b8b570b9a2b644f68657063e162c04d852086ef18ac31b8cc106ee32da2e6c54716590ec6043836c83cb0ec42954185830a082c0f244e18316173413b447988f21f5c2258a0a818b0f64062429d80be)) (q (ReplayFast.packedGroup 6 0x157e0f08921145e25122a8c6270aa22e240f0855e8aa3311c0f08943087e2512299c903184510ee07485330aa10f661ec897a886f152c347870f057209ac21b82d6875f0ebc3aa87ac828b19a404787bb0876152c21482b9048a15a459e86510c9e179c2f08c09052e0514135468f8cce0a5c15c8aa7024e28dc3be45178dea22c224dc0c904190f1e2238641115d08362f080e90aa209bc0bf820d037a16dc2c0849b078e14d208bc5170ab2117434780e5022e0bca38accad14651c2e20989dc8e0f08f438f854b0bda12bc3af856b0052194432785e11a66286c06480e90aa209bc0bf820d037a16dc2c0849b078e17aa382c461090d1c0e3b88c590ed11c0600d836e8dff1e9440187830f8204dc3d846fb88c2197c16e8486892f125c2288ab08df3104c20f8a1e8deb1bd448c46f78ab201ca37aca3d15d22942362c4250d891bce03986e7881a0ebc228844513bd1986330866d8faa1f92330c44f08a2279a1d7c40d0cc10eae336867e86e70eac1d7837303d6119468f83088b6b197c62f86328b5315242a588fe828b16d41368145024e02bc2d485b68dc330fc5a488ba8db303643c68b5e8da70d9c21c46cb971a2eca2e1c947089a24e2234c9e108d2119c17945bf8b8616fa364c8ed1476212c09b89808d2f151c34b46c5883e23aa356c89b111d1aae45a844d116d1a96460844d117d1a8668088dc8d3f244c22388f08cd72cdc227844d0f6519a6334866a8d371a6c46b84510f311a6e227844d0f2d1a5e2a4854b11f91a3642189750cce24ea211c53708451a16477844f0f411a0e34187d708861fd2341c451088a28020abc45d02ae15e2340c8df0886241233fc9990fcd19d61548a6b134a2454433866712b919b6227844d0fad19ae475844b0f3119a6227879e8ccf0784387464b8c7a23b2324c87111da034c56042d999220b621c6c077071919062a5823d1955116622c89808c7b113446f44238a7a1174211804c8c53113422188468c4f33ec42d461f9a4a18fc289836c84ff157413f81c30859169e166850f19a9164e22689f28a3f169c2c941b18a3e111c50641a9883e109451a401f836206a400f46158882332a302c45b06dd17f624f8d1489432b5c5af810517390cfe250833e816f17ec05b45f98aba0b3c23285788beb104c20f8a1888bf117c2f7c7a30fc117b620f8413143517964c185e3889a25d22e1c44f089a1f4a2dfc9e50fc516be51c844d141d169e2238b348b3313d466a45979436113c3f64593940e113451845919342111c4c1446987a211a22b7c78d03361dd22afc441088e2542298c41f0826225a291c78716b507be05d81ee8a3f28d422489e88a33228c27cc44d11290e6e65e839b054113ae4c38447134913162308124846b05cc141823505c9125e3f884430fa112063de8445132d117e2278b6288b311344b943f58c3e278a160c3f50a85097e12f839681bf037c1e88c491a32157c1fc4081883e020210bc2171391035606a82c0886f089c2dd42fb85f62f4a025c50700961d5a217c1e119f103862178c5280970384025442d95f615da08dc11b08ba1ee220cc00b04e9105e1ce85f487fb0f1421683ee87cf15ec0a883e687db053c07a43eb80f2021c0ba43d795220f5c5cb810316d90f5e5488aa0877f154c1dc8780853b0ae40b385ef146d04961dc857481b7036c09289af055223d2000c00105390176000805c877700041eb43b9800218f21dac00107690e06000859886b700041ad4231800208c21bec001144102e600080b8866f000419b43738002336a1b8c00119ed0d5e0008c62867b000458943358002281218cc00106310cce0008c7a86630004627416b800205aa192c00118a90c8e000864a8117000404543098002304200fc001003d07460e8852a85831f1422889ae81bb00042a9846101b90a562528ce0849b18cc23082f9071e2422092c12501a906fe0008d04824b0aa406d40e588ba34bc687843881b7093426b824d01ca036c09289af11ea0abc4d788f51392258c16089c7136a1bdc22e8cc5037e0ad44e288cf1062091415c8b5703c20a52092c12501a90bee19e84c2852b0a543284125855e049406a42e38a0e170c2ba85390a6e157421b829f1909035622780d4824b04944da41bf800215742bc82cf18c904960df824d01b6117466280e504120b6422689bd136226e446683c102490b661e8865f08be18d2160c9b5051b141c22e804d00fe170c29c855d190a0a7c697428984e23052061c0c308710a1624988a6828f091414b82b90b1e051c16c80af024e04542d38452849b036c4da823788ba01cc484853908b5085e22689bc8413157403941eb8002156428b8628837f11344db417b98160b840a5c39d0e71050e29d853f049a1d5c2be8c8481c308640c780e10b7d012e322804b190904962a38491048a0a12073c0010ab215bc28b857909ea087c5408c6681cb24a4226892a81c314e417d84310c91037631e863281b7036c4d98441135d036e22189c081ab11343e140938c823322041c44d137501fe22e853d0a6e10d4275804c80e7000422e8c1f0c7a0132035c51103d5013622e857480971294696404983be2bd2022c5110add010e22e8488804b050c4f685ad04220dfc04c82c0802b02cc078400b866a03c2000c00100160a341ff800a802712643b0400b802a) (ReplayFast.packedGroup 6 0x26c2e6832f0c9e178467f831f02aa0afc51b41a3930e11344bc40f58c8221f205ec4990372173427b8a97160e0604271809b045a173c0d14003800613641a38c5d0ace195c31186510c6e13542c88499017a25ec377898d0dda264c2268cff186a0c7c2e684f7196e00ac0c088a709760ef416a40bd8932135462e85670cae162c31186510c5602f40ed84eb09ee2c1c25d839d064e0e0c1b240bd9142053c0798cdd017a0754131400389b2317426a800312f6263c4c6887d1326020418f40038aca0a3c450814f01ea0d8c0e781d506be0214043851b0005053e45080f519ba053c250439f92f611344b6438385fe33044cf43818ace195c2c586510c6e245c46f891906eb13dc65b83750a410cbe24c8501065e12ea0dcc4990a0606e2173c5670cb21694327861b01d2011c1f8810f02ca0b9c01d41df83be23521b4c6c30e3e159c32d85f70c9e186c32b858b0ca2179c2ec8c0b05c2089c1ce83a702be0b5c0128911193608fc599890718860ff219fc8050046221a142c58b0c4622a40118284861f195c2c588b3101e302c1d18890853b0a9414e43038356077a16dc71f110a273c0d2c6510bb2193c5a481a518410aee5278a4712bd0a765298a4712c10a164058013102108963d2879b00261e82037cc590932058c28582db10a60af415d806f056e0a944138829041e11746574221893211d43e5832b01d2083c21d83f307e2140415e842b08ae1884229406f844a07d46298cf9070601ba0efc4990b9a13dc54b81df097a088410181b51a6109be24e833e84a7156c26241458a76051201ec03d137d00ee01d873082d3094c1c04097812e05a2114c5ed14a9004e2a68012841b0ad4097414d8a5e261207cc2b5100e0aa409b8876800b12dc0028193047a196c2fb864f0bc2195c2c586510b8e03e40a681a58052178411e8d3309350536639876881f31d24528839f079a332417084fb02c203e41e5826e800b2154014864f0bc208f469986510c6e0324074820d04de00142728cd907ca069209cc303092a12aa097c4cd016603642b2828f096e2d7c263878d0f22036c24980d90aca0a3c5af856d02721944327862b0c6e330c62c81f7045204b40978129173a2c5c5ca87f307d60534198422984ae00a43ed87990ce603242a4820c83ef03645af878910de225c09488a11a322e520abc4451119051e20f8413128102ce15880b282831bdc15a8140828b15040ab8d2e82832ea41d7869a8167131c26480b281bf33cc22688df01d227c205dc30d061624ca059c2ab01be092c2b08281038a09dc13d815b056e02ec0a280f104be0acc059848f18e206440a086f9023e30dc4d5850b0ffd05160a085610c6611841dc80730e810506159847881bf0aac05d80df028e0a9437c85a90ace19442f38145089e110437f81170281051e37c8479055219d42238145930e23cc520884f0cce25320a0ca67133a242c4aa866710c1037e26680db01be109c05d811f0ace196c2fb865108ea179c15282b3043a1bfc0a287ad089e11142288147130d037e26680db0176109c23c867501be273205dc559028207dc266822904960a040e2827b0aca236c05d82b3016602fc6388d2f03220524330840d182617ba114c1f702820a040e284cd0496156413b82cf04f6036c46d800b084e0acc059848f18e2064409c87f883ef050412585590502071413b82cf058607dc23082b30f7107de0a0824b050207142ac827705920acc238414185560a940a04145828a113c220879c828b23a42228798828305042ac84cd01b605140fb807304523204340828518ba04f44604285861e11044738369102d08a62ac84b70a96159c32886570c9e162c2f0861b04520a6422086d10daa04f4142885c8453152c2b3864f0bc208a43d6829d0daa11044c24369837a303a187c121103606f42b342298a96159c32886370c9e08a4240849319fe30d462c830f06d211143db87a7078a229a1b4c54b1316248c3788245114e0f24106429d8a96159c32d85f70c9e178432885e7086e06f441542298a96159c32785e10ca2179c34781bd0eee111441441bd8cb617dc32b858b044e2c0c664414581b612dc21380e10d3e152c2b386570c9e162c2f0855f088e0e9c4c28c0b0cd103860708429028a048c0de8229053a111c1d388c10a52089c40b429d91f204f4475422991da111c48741bd8a96159c32886570c9e18ac31b858b0bc20e7c21f8c59092633fc6608cc319760c3c181829d0cd2314c67c819506d213ec306860f0b72161c0de83a70a4a302c114897b12421b944df824504dd10fe4cf88650a96159c32b858b0cce302c1d3895881c3154429986270a96159c328865b0c56179c31b85f7087e297466180e1124232744a2443f933e1c3c21f414185560502238c21d011d050615284cd0dea197c31a84710c6613d423080db084e122c2b6839d02811bd625b82b30289037e23380de887f256421f89528dab2924523899a8da3253c36a83c10de90a162f3813707860a144cb42998a96159c327861b0bc2195c2c586510c6e179c33486d10d9203844c28a4714390386122813703c20a64070897c8da325044a186d1078a1bd60748cf101cd157e4d18a4b148e256a14ec565075a152c2b3865b0bee193c2f086570b1619a42af8a33130a287414e894a8cd320bc4128a471089)))) (q (q (q (ReplayFast.packedGroup 6 0x20c06489f681073034327861b0cae188c04182a50d19020e1e0854b02a9008660686570b1600842268083004626e2010c8371066008441c406f856200160238003181a195c2c586230a961594003828f000a131c03780d916be1e4c3c7802306061dd2037c007000600142638047005a0ad403780950aca0a3c606830f181a195c04d8284812b303432880918bb233f2037cc0d0cae162c32885d90a960b6c24c833f16ce0f7461040058aca001c0018047005a303432885d90a96137406d813d00de11041e380911692001461040918dee22aa037c047000e159410684dc808f134402380b3005a3034327861b0a96001c06d813d0b5e113406f89f1065611da023c02d0006001c26885650a960a3c01d8c0d0ca2179c2ec831b17ba11341ef8c2101f100ee06c86d916be04f406680d30f0900b60018c0d0c9e178432b858b0a96001c01680b30076011c52382b10122032c037867e81230a944a4406f981a193c2f08a470cae162c2a580cb017900ee2688003012200ec01680b3000e303432785e10ca2179c347865b0bee19642d2861b0c6e18ac2a5845f0b7e03543e786e719fe341c09c8221085201ba01dc4d10122000c60686510bce001c01d86c90552251a01dc54b007630d2048c2b1005b000c60686570b16188c2a58565000e0a3c0168091012a03640978b5f09ba1e3c18180ca812b001c0018565051e00b40488c0d0cae162c2a582b5013a131c04a80cb8932008c27b88310596211204ec0910aca137406d84b70552038437b8298812b1c1c44f40918136287a016c565000e000c1478c0d0c9e178432b86230ca218dc2a5851d0992134404a8cff092630d462c802b013a03645af878f03ee06e411e819716022d9c2b78d3305d202b41198583179e1754117858501222c5c0168ad6813b152c2b2828f012a30d415a803a812b026c50c403b981a193c2f086510bce0aa406d8669026e02ea013c8ff11fa008c40c40098d2e159c32b858b089a239440a802311c1001e00484d9004e000c059803b068e135434b85670cae162c311865104aa02541e08447089a1acc4728cc711be238400385cd160e17ac61a830706260cbc0c3809d07be196c2fb86590b4a0f3401e810e812b1a5c2b386570b16188c328809511f5009e00480b3007623bc24c86970ace195c2c586510c6e136447984d511da235c4e18c34801300ec00488e7089a2362004c4d5004e1364001803b068e13341e085490ada19642d286570b16188c3288637070233fc2498c3518b2113418383130bd621b447286af11c2095c0c18243088e0cbc5838113070e0022013c54909b2000c2b6865b0bee19642d286570b16188c32885d9007623cc43786b7079a033c09787990d0a032c67281630a160cbc00380230b9a09040f1810d0b8a009a067c03b09b223cc02084d511d901062b6865111ae1a84221837711d2045c477403f878215242b686510c7a124c22682a90bd621b411f88b48077000c60686570b1600ec01f80b309b2011c1a384d5008103264f980231079010612a8c0d0cae162c31186510a96010404ac63719fe124c61a844d062627dc4f980230b9a13dc65b8181097607c40d085b30c05011e50f8a1b00460ac44224041889a27c201fc03b181a19442ec803f0076303432885d9112e2d2461080cf0192010426a8a1880831cb4394854b092630d40cb8b6705d200244ee8443079d00fe67e844d111500ee26c8095007e0d1c26a8003181a193c2f080b300761c7c02082a5057501061e08c0d0ca2152c2498c35062617ac1ef8249048e0b9a01dc54b01d2000c606864f0c360f041f78477070a010432b86230ca218dc0dc8021113a0cb43818249048e00ec0b0816502ce168c30e844108ad00ee0748c0d0cb216942a580470222034401d4095800600fc05984d9012902f6154894c812b303432b858b0c9e178452382b1054a20944a68023129100ee048803a807f136401f8003099a303432885d919fa0d1c27c8021165500fe2668003068e1364606864f0bc219442ec854b017a008438f81a5113d00860748c0d0c9e178452386590b4a195c2c586230a9612640dc832f0046173427b8a97160e12f4115803f036e04ec0f181610b82011c08885950042025205eca471146253461082a90f25000e62e85670ca218ac00180bd118222f466188c7098e22f44618c5d0ace195c31188c90026134446540bd8aca31742b38651000618ac05e80b3051e131c06d809b12f6330c4c640bd98ba159c32880030cae162c311862b029e25944bd898f198612644c680f504aa06bc2688993160e13dc05e84bb175a0d440ed8ab682ab126444e832b097e099c23b414f98ba159c3278003029e186c32b862301d205540e783c108ee178c62e85670ca2126419588a7054a24720e7c983130e004c4b1415589a203a42b3864f0c361784328862b02aa11dc0e789691986269a0e7c32b01b5055607489811306258c249832b059610ec1f984f5056e11542bd414f8aca0a3c04dc14f1a6a2282001c6a5099a0d1c62e85670cae162c31186510c6e1364001847502aa25ec4c78993093213dc65b8a97160e12ec1bd81f101361804308844d0751055626c8c5d09aa17942b386510932068c0aa89810782113c45387bd055224920aac5670cae188c24c84f7097a00fc2c58b07152e) (ReplayFast.packedGroup 6 0xb8401f8942815f11042268823022a24d201fc45d029500f6001803f17521a9422e82d9008a31ac32886570c9e162c2f081a30a960e7c01e896b130628dc19482b706f234742bd403d889a0f0401e8974807f000c26f803f023e33342b582d90c9e1784057844d11e6291c50f40af91ca291c4fb403f824615b432886570c9e196c2f3858b0bc217dc09380af0d72033440b88d7007e302c0dd88ee815f152c15c80af19062e62093c5e70246110422680af1a06205408ac45d02f502be2a58aa7048a1c3c15c829704d6163c641813f015e04542d5818481a319ac1d5869b0ada19442f380d1024e1eac2288932824f113c22687a881a3152c55382b9052e320c09387d8807b1244453402b85560a04152802b01a206a43628d290a96089c64185ad0572107c01e402b854a06c41fa82810d42152c2b5865b0bee193c2f082ab0006137c020802b03721c3c15c826b190616ea0dcc1e303031124058c44d128900ae2a5856b0cb617dc32785e10ca2179c15582810006137c248832915b200ac0dc80690e1e0a5c12288a704d6061402b8181016234cc17486548373078c22481b883c7208c64e893683bf274422184410e15073e18d80a483770de419441b9862225120dbca3f089a28420d0c6f9148503ee17a863b09d9018e03180fb0f5d067606b8c3082cf06840ce8166834b134c18d41a197d62b741a98bec833b0d641a58ade8107020c48f4195945a2dca0c3c1af0c8505fe29b817e826f300c09b41838c860cf410d4165810a01d40b240a5814a00820bfc50909d9059e570834d17dd059611d8b4282c7144c2bd41618ab6144c237415986d605620abc2b30f9d0556185830d1075053e5c88c7d153905365678bd706a22f5207fcb0d01fe2c3a09bc9db137a0e944ec4117822e04da09ec1e10b9904ee55e834b157504e6321833d0c7d04de5f0832115ad04be0b983568237046c55f40d78036004406b411b977a0d345e040f58c1603d45ed8ad4822f045c56a834f15a5045e1a9827c80cb05fc032820682270e8c1d389ee82230e4464a8780804300845ee410f89a6036a086c10d089e1822086c7950fd103f61d08a1281f30ecc5f240f5953e0d24568402195ae0d345f040138042004c4f740eb96c21dea04fc901013d039607284511a6d03963bc8445107d038e2fc855d01c6117402680c3072a0dbc072801b0239039e41484411049038e16487b481c3157402640d58a923092068c425083e25fa067c191040103366818a22819730fc45c40c9832206ca05ec15f193d02de05b841b081e225a05bc883080a220204ec1bd1011026e1b08484812b11344204091889224ca03ec07d0f15020e49b893f104624c4605407d88a2055a037c2bd01d609b2023c3c307b1010610a897f089a25c2001c003083e01042b284070d8a1ae41294041800601040238009083e01bc2128413142e1f6c2228082808f19ac020c0410006107c212806f0122025403e854b0ad219442ec800300de0aa402340958006010403782a9028d011e20f804681230aa44a24083828e046c4e8407d854a2292023c04710f101be2a585690c9e178412282b904da040459e4047984203f40838ca1114a051a020c003084a107c2b289950dd6094c4bf403f88ba039a01ec933074a251201dc715089a111c504402d816e035a013c82f130e260c3ac892080430e9c58340078aca1372001c003000e0082012c48305ea349a010c003001319c412987ce800f0aa4452855b08d10016129807d0b69000e002800311c500160018005004e2872002c003000a02cc34b85670c9e001c2f0800900421a5c2b3864f0c3617840748a4708ee1354012832b05390096152892e804311344bb400980122612003c003000a02cc34b8567000e00840128027889a27d2012c003000a02cc34b8567000e008432785e1148e113c336844d055224f2010c6970ace193c2f08a1d0013291c152894a800f194434b8985135a26444d48491089e0f043df88a70552249a002c00311c6000c2b6864f0bc219442ec8893047a05346108091188a287452382a91295000e0018007000a00840598027005a13440048024805b0ac40104027804202cc34b85670ca218ac00280070562036c02086970ace193c30d86570c46194431586b50d6e239c47688ef102e33fc2498139041e0cac0ce81950a0612fc0dd85b70b020f2407183f0804300142b2800700060a3c2b686570b16008426384d10d2e00940168027007600fc43a803d04b900fe2b686570c46004c4398369103d00f61e0856d0cb21694327861b0cae188c328861710ea1b1c48d882101a61264197820f0656064c0cc811307c2140c23b8301007900ee469881300462352016c4c709a206ac2b686570c461a5c0168025056a113c112402d83be234a012c8cf11ce23bc20188f28043000c2b6865b0bee19442ec862b000a001c010802d0076036c66185170c921b0447d86bf103a0a442a482e1044e00942c4403b800a0084016856d0ca218ac2b28007051e132434b803b01b6330c01f88fa805b21bc4768b01102d00862b686510c56159400380050042137406d812f005a0106661863c805b23b402088f28043159414784c90d2e008415a803a804315b4328862b119e23b468388d6800b001c0018c0d0cae162c0168047000a02cc0378021089a)) (q (ReplayFast.packedGroup 6 0x18540598b8b0eb224d2062c05d05520ad426884d5046e003a005c55d049e0b2466a827f03de002a02ec00d0aba1bcc3e7403b8bfa127c62b846707a20174128831901f632e2014c2af0051004e0d8803b136a147c1ba80128183344c0ae8274805300a43e740a5850614dc29f82c3024e10b2014c2af0dce00a4071800c80530abc3e782ad001a135415182c30f6a003a006c029001a1a82014c0d10052031405240298a96035400684d10ad2196c2fb86570b1619442f385d909be029400484a909aa131c15486ad07d22d2401481b10106010428f80c11811020e32b858b0302020a06ac2af0149034615a80a4801b029415a80a5001a03161578002813718a441f402b911a113444c400d814a190c04d82a9001e0aa41578c5706c2003401581be8137190c268809a818301a427f862c8137117404d82368173141c69240b582da04ba057c0090a45029e1ea80a68157082c31640a78ab631b456640a589a213543e782370dcd0236424884510620304426400f8c86127c4fc8c19011a145400781ed0271023e0fd8b1c811b349463781ed0112335a042c84d10620354422407f89460bea038c449196501b660f837308ba326c0b981ea808b21440d08229028e04f452b402d88ba1212006c3170c3e003401640338a222cc40228ceb03d200ca02ec3d1159900261598008802b0e542ba4009802a0ffc004403f8612122a01ec70105d500ce23282d0805f1934017400f8022003c28a851303da0db4279403189de13c4252836c805f30e42bc401585660a2c004c0090bfd00362be821905a200741d8400985620024263802f001206bc0068281054a00c4638855d0496049c268842d059e02d417e84b509aa138415982ab002a09bc13980df0476029c05587050f9d00560198565002a052413d81cb16220392018c00d049600242ae82f1035e0a04638803509aa0c72017c009001a06bc1408c71030e13541598d22801b0a9400482ab0006127c26a818701f600344fc8c19005e156c27784ed03da3424044825a805f30644fc855b0a2a144c0f6863f04b63422006c2b300120aac00184d5030e348c00482ab000600340ed849f09aa061c2688565055630640798031007a017401f802f0ae212cc276403f85e2023201ec5410a76086c177814506da12cc04382f2806305240bc8a8a801b00241558003093e06bc26a8187056600342ad8031006a127c62b89f9183202e40c140318ab6098c2a0821d0436058466b402f9212021c3dc402d86da12cc0b1400d801206bc155800309aa061c4fc8c19001a098c01a8139067a07b4015c51518dd00361558003001206bc26a818713f2071c60c84d1093e150429d8183006a00c40b281dd01ee084c0538b3a801300342648008804317e41ab400985660024010803f007a092c01581c90aba236c2fd825e80430acc00680210f9e18cc2308526804300f4125802b18e20acc01f800d0aba159426c831b01b60bdc0168149005e008201fc00d007a15742d38507194a1d5c2ba82cf007e07441928156807f0034015803d054a31c4159855d0eae0b3c2838575194a169c2b287fd01ae07b43228393011608c40f284d90a561b7c204819d014a036a01ec2a500560034155800300e201b40d382ab007e012c01e853700363214079818903aa01dc04282b302ea2a92036c26105560a3403681430a0e07440d68ca505660b8c076859b018a10cc322818f09b20e32038c00d0556000c01582a50286098c1598003007e035c3fe80030aca01c401ec507007a012c29585371a363212038c0d7194a141c14682e3075a11b42358345046214ac26c81cf01b500f602587eb02fd003601e824b005600342b080ae801b0a9401e855d00e201fc125856501a2003c00680110566129c2a1811507b6001404740d1856600f42ae807100fe092c01585650556045401682630322023c0028565028e295c2fa899510a2034437c41278aba0b340e1827680e30a9403840ed834e0eec0ac833480e300f4125812702960a541598565007a01fc0d381ad027e0aac076807100f605d464f808e81db159401e807f034e06b409f855d04960ed419a853d01da1ac41fd414b8aca01fc09381910bea2b64114413f8aba01cc1d6840908ce0f4421e8336824f01fc01e824b005615941558c7105660454093808f0bf22162093c55d0aca0eb44ca88510df208a42fc8547002a09e415b8c82822b1574039821d0759037e13d817d03b903460f085ca80ff0acc03f40b3976e11044fe407f807a092c015855d00fe02be0e288010166144413b815b0946130c160800a80ff0a9401e82ab00fe1574068407f843a01fc2a485470b2d01fe01e802b0ace195c31180af08be157412587cf01c201fc27a825f0b7e06d424884bc804f009c4c240d18ada16c407281bd0d0502be3e787b50bf2117407082cd18a2030a01ec2a502ae0aac01e405d8556117402180730ba61fcc1f5853900ba34ba015c02b02ad00fe283855b00da00fa025c507007f012c2ba402b85560a04001802b051a0acc373402b85020aac152802b007b00f401f85c308be1b2c16c80df0c96116412282b90b1d00fe45285f4807b00f42b288a5132a34440d08407028e152c15c8c82807b034401e86ab0a96334c2b586570cb6162c2fb803f123e1134490403f815e24cc41284431816) (ReplayFast.packedGroup 6 0x1ac146845d043e0b4414d86d2805b00240358011051a307c22e85790af614e4286850f086a34bc0b5836700790046008806b08ba013c20a85790cbe14e46978c77005a020403d84dc81031054039c009051d013e22e85d3183e1174039815108ba013c0448485009a14e4697845d0f020024035828f0c6631dc32e807b86c60422027c04d0a72307c027407386b61212008c45d002201ca027c45b0115004622e807b00d615ec02685391a5e0a7c6928081010e028c1b7801109aa013a043c06b08ba01ec02685391a5e1e04004828f0c6631dc084408181120fac08c83e680f70e5422e848509a2135432e406b983e1174151806b008605c40b6837102e6030c04585790af6145429c803d1a5d01ae22e82a3010e01ac64d8389055e030a035c08708ba0a8c0b88b05018501862178a68803702fc00d839907ed01061fc8d2b098215fa00cc32b003100d60b5801f88ba013410f8578803b002435680610082007400f89eb09ae06c4113803507ea012e04284ad09ea17c467182d6806b00243568035003f00743e785651602012c1fa8651001617640c88c3f0552007a030c2af0f9d017e0fe85db0b91012e4f089eb0ad215b42a385490a3e2a0c19d8408804b009423f847b04d10096294847d0b39007e04080b1126d007603582b50f9d000619980010aed006613280e9002e2e3c0ed83ed19ba2bbc5d1810516d1005e1a3804b05da0d041c5801b01e6053a002cc57001200642fe8c5709aa134c00b828309a2131c002801f0012315c00c84d1098e0072002c0050812009200ec5fd093e158c00b82830546007400883d3055a060c10d83b303aa0bd408b89b4802f0b0c29682830012006402f801700c201ec0788bbf09e502360d5800a810b12b404940838322002a040c447012101ce634807280ff0644619407980ee01d41684071951607e403881d9020e2a3a038c1f90ff629f2037cac9179a0d345e5406797422e8c1a68aaa80c71074208884480970d0c1a080790c2500de1c88c950ae9006614180190aba0b0c0608cbc806b134c4f5401994e20062012c04b01f1006600c84d5038a0064269828302922d7c01284d3055e1742012c1c900090066010801909b60a0c2ae82a1058632f415784f5018200940da83ad14e62d7c3c785d10f1a151c50a856680330a0c2ae82c3197a03040e582830aba0a8c15682c3197a03040c581c3004a0e6c1a1801901b60abc01082d305ca11cc0a98323066205dc07a803700e209e40338169006a01bc031877480e30814078406f96b22d4459782930eb5012e09b8a6d01fa276a013c55d0e8e012a010c52d05420b0c1cd85f9046a0084013808a80db017c3fb4019803209440e08396802b0df400a406b80e20254424405d855e00a60048028808b03240034029800e06440d98522800f001c014403b8aba14440e284cd00fd001e3e7803b000e0114222844f0412277a022c7c90412103201dc44d0886114400387cf04121f72019cb01105d00360358032800f1f3c01d8007015e2c040228003001a01ac0a04045800e0114004869b0cd6148c2df854b047a0fa41948c3316ae065c0cf849107be19442f5870d0f921c242f382e9015a04a418a8297001202ec186888916020a9c41d40458012001c226845107561a6c3c4866b0b7e19e433986770816094c11e81b3032e067c1948b5709221f6c18283790ca2195c32785ad0bd6162c2f0822304560f24290806f09fa30b201fc1bd101900ee0038003051a1b9a003c0070f9d00a6005845e804f0b0c2ae8cbd004a0a8414185150386029420c4025850607144e58d1302b9001e00382830556002c29682ad004e0092011c5110c650036075844d16a9001e003800d0dce01b411b4007855a0024006800b0046001c01384610cbe0b141638cb10612121c1b8833919ea108405380ee8047008c0058009004b15b432880d916be1e343ba84ad0a45008e004800d00161594011802700521372011c023001a15b432b858b004a1b9a014c65f0df60b141638cb10611009627a8025073a14841d5402585be326a011c023004a117437340279a2217d45808530804b15ec16282c705ba32c401f40238016159426e800d8dce0ab460f845d001a02d4244400d8546108c22e85750af6003429c82c5058e047421a8019003607b464286048027048c3b1400f82aa0ca2006cb450ae9002e263800589aa002c00284d10aca10242b689e10cae162c31186510c6e0094009400b80ba0ad4004802900ba0014321849f01f61594006800b05520ecc17f800f007610042b686570c0e008c0eb81db03621ab44da8083029a2b8c020822701a60232011c56508020ecc5f28be10362147c4da832b0225002e24f855d0b4e02e4283875709da15d41648431056a0632002c05d018a021400282b5001a17e42b2802300160112011c05d056a03140428005001a17e401480090ada194432b86370b16002c0138ba913fe02cc666854706ea008c4038823010220ea013c02900ba0ad40068085018a17e4002800b0ada194431b87b501aa0adc0af8135004e11344bc80d112ed0216267808481a3247c416875912e9021602e82b5001a17e406280290aca1344126800b046e05242b686570b16194431b89ff175202cc66680d109ee008c04240d581c21ed464d82cd18990346220844d107e))) (q (q (ReplayFast.packedGroup 6 0x15e5c286ca8097011400e80110aba012c005819100ab12bc066404b808a007400780110057106c01540458aa6012a015c4410009000e0218002801f00742a98045003a004400782a90dcd003e007800b0322157402180030012015400e84d1001a00442a2801f8ad2194432b85c70bb2162c00f8c3f0055007e404801f0a310156007808d0aa6007415a8054801f00740088553173e00740088bb30a8a015c2b58651003a00442ac80090052016415a80db001e12b458d400f801e213202bc55b0012015c01482b500b2343458080b680b300742ae8029056a00240088545068e00142b486510bb2110c58d8b4d0199015e00e80110d950156008810c80a70c2c1ae896e80870abc02186e680a30e3c32e40478b26286a019c01d00222f8a006c04712c600344c188c10a9e15a4328862b12d625bc4c08009001601fc43d400d801a131c4c0400d801221ec2658989001a00ca023c4d509b626244c088c10a9615a4327801d0dd60024008825310f6011c11e8b010a6a20bc248800d130500661f18018809315b402485bd0ad2007423a80110c8e0144220869504a5014632f82b70ad2004423a864700a2047c045844104a60be420b86ea80a300742b685690a8e00440248b6b016500ae5a4802b088222da025c01d008b00445cf4039952a00e2016c4630001004e26b80128043154c2aa865f08c218cc13880410909004e6668045005a0014009804b0616277a009c009004218c42ef8899056a0a9c3ee894300263102025cbd90996289a022c02d00420ad42064021804201140048b64808b0014010830d008a012c31786310c32177c20e80d30e220f82025c005061a2f64265885e808b001418684b08043002444c8021108d00b635d8ba88043089c0254005800a333426c8020804b22b44308b0114c5008626880da800b0014010808d004900ae5a480ca804b0014010802b004a0ad4022402593f6113451240218076280a002c03b173e0084016802b01362c04028800509ea13540128996800b00141648cd4800b2c0400184df09aa265c48280050a96089c580874f052230cc2c4874d0ad227b42d6819304220af4328865b06fe171c2fb82e1013216842e281e703fe04ac15487f080a3259c11380db0056009427a80510ad2162432d82b70bee335417088d10e9a04b415487c680a3151c26389d2804b089c01289ec805b00ec015802d00a213544318a6512ae066c11f805280a300ac01684d501362c04365402d807600ac4eb80db106a259c496822700a2064402f89d5005a0096012864680a300ec4eb800b01b50086015803b0042275c151892d047e036c4d9800b032209642ef84490cb6191c2b4402189aa0144532875100aa0abc3f880210896296202ac9050c822892028c05100ba243411e88630336014e59284cd036d014615084f505460abc028886312ae066c11f8c3f164a17740db862515fe0182028cb010efe113c423402b801200aa006c01d001a000a01dc4db021d005626d8072800b0154002865100a615a42a3871f002a014401d4053800a194402a8a85003a0044066400580b200142f380090d46199415386cc800b01ec04480050bce00243518665089e0244154866e800b01ec2e3800500a6015c34981ff09a21cfa03dc71b0b8e014c02b86910be600243514059889a00740088080802b0054390844d0e75005600e805918b218e4329801480b3025438f807b0ca218dc2f3800900b2015c04980a3010d024e04980950e3e01ec32886370b8e0154002805300ae02940ff85cd054e1a72052c4d100b2015c3b880a38932139a049c0950e3e01ec32886370bce002402a800505a6000c02c80570ece024c24c82c90b3213a204ac07b0ca2179c02a800505a6000c00484c70ece024c164863709ca13d4675405180a2094c00e407b803a005602a856d00920144129400580aa00142b48055000a00542b6804900f6022e296801c802b01542a580430d7a110c359400580f6001404580150e6a113438d40938d4e1aa2045c2a30116134436e40918d16171c0298057019d022e00486510bce19942688518800b01ec00282ad00aa017404586990d12002c32885d903220aac5a48686811719442e3805700a608040c88055055e001a044c00b00a9001603d80150009021e44986650db5005602e8054800b002432880870112005432880870546179c33280050db5022602a80570b9a131c38f40878bce0024354866505461b5a03dc6e3089a1ba202ac07b00aa021c33d84410ced021e22284510e2501ee03d844b00221bf403dc055002201ec33e405580aa1c9c02a844d0e89015615a800900aa1632040c4430e5d0156154808105520152040c59f01a6020422686cc80ab015402b86930d9e175c0cd84d30e6902062f4866480f7112c224866e802f03a41958411002e2e3c66e8b6880d7136c0d2404f823604ec1ac8353177501360268bff17f20d3457c404d809a2fd41a98aea809b0d2c1ac8af28093007400881de8087004400e403d8216040454c403597a21412016c5690ca2195c2e3858b003f30140248cc8802b001444940118dee010c60f845d002200b40b781311a5e10e429c801f002a00d2016c01100120362008c20900d60044146845d001200b40a8803d009a14e421a8d2f06ce01e40998174807b00b400881510012) (ReplayFast.packedGroup 5 0x4c05080a9006a013c0128013073a003c03883d7018e006425c80070056205400b883c80570c2c01e80528013147400481230046007c1ff800508ea136c0eb80290006004c01a804d071e014448480150ae602840b38025012e018c0334009800a002435d851d00220112014c4db09960442013c027005200ac0fa8baf06a62ec2015cbc906a601ba014c02706b20d3403781f51769009e014802703ea2b241a58ac680532acc0fa8ac4804b00d40128029156607ec53a4029804e07ec53c834b14ed009e55a834b156d00960128359069a023c5da402594520d4c5d781fb1631008e0ed83fe800b001400fc1d307fd004e1aa83650005001600281d707fd00162a9806d0026080c0028125001711940164005856a0ffc0ed82870016136c00184cb00da03741df839106aa02a42cd86bb00ea01dc0f98011000a11d415382d102ce00e4222809715fa10440334007832a001c033401980ca011c20880fe80270ad4009401587fe154c26d84cb03b6000c1db803706a9004e03683bf08c61aec00980a100760d1c26b83b68027027c246400f90d2215440e800d88220062005c6bb07fe00540d2400782062aa2002c00109a600040098007120a1d4400289fb0892296406e8a450822000400983ff0996006453040078aae00060008b9e8007043c10b8001803a00a415a80110086001c005800d024200042b48003001e190400880090065003e0218011001a002c0908001005615a2001c011118a06f440d400180520004005800d0086002400880050242000c26f851912160094515899d10c230cc11c84a90552106c0cc86510c9e196c4aa85e70bc217dc007400d8882007c32f82b70016000c0118043001a102c05e8c60803f00c401f8441004e002c021800d0012000c00080110106007a01fc00b0a92152c22088e680630aa401440278012009c2a480110ad2012c3284027908a225c5808a18801700a41548031004e012432885d900020044021800700162ea46668191037a30fc0734031809200040088043000e002428c8031088200ce01f887e8063001c004809d0065009e0248651001200440258b1b171a015c0d940018052001c00080490ca20ad401340018cc6004402180030a0e1d5c2ba803108ca00041548078804f015431584d1002200240138b1b17162e3402b8ca280ab1344008804b80122c6c36584ad19110116072807d0b62125c04286828057001c00681bd108d00a600886e6800f002400e8011000e2c6a007c70f00d202ac1354007808a003c00e80110056012c022855d0a8a015415382b50052001c0c88ca90dc101560258045001e0074008855d00aa)) (q (ReplayFast.packedGroup 2 0x14003800b09b6000c26b84cb050e075c0148013001a00940508008801b21ac410800d10ad001e003800b89b618cc23083ff0aa600842428041003600ba004c023006a007c2a98025004e016c00583be800f134c28e8023003e0ffc002800909ea30743c0828908c6136c265828703ae073401480150006) (ReplayFast.packedGroup 0 0x3a000c0088000800701ac011801f07fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17115 : (runProg 6 (evenMask 217) (s17115,get4 s17115 0) p17115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h84 h94 h102 h106 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s17115 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5047,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5729 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2243,Z3645⟩,⟨⟨(R u71 Z328 71),(R Z5353 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1422 84),Z6735,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2479 u64 64),Z4102⟩,⟨⟨(R u12 Z553 12),Z5479,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1714,Z6896,Z1714,Z1714⟩,Z2837,Z4494⟩,⟨⟨(R u1 Z817 1),(R Z5611 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z7227,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,Z4933⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5219,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R Z5759 u106 106),Z1182,Z1182⟩,Z2259,Z3750⟩,⟨⟨(R u71 Z364 71),(R Z5378 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1499 u125 125),Z6779,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),(R Z4270 u102 102)⟩,⟨⟨Z651,(R Z5511 u106 106),Z651,Z651⟩,⟨(R Z1762 u106 106),Z7038,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4539 u102 102)⟩,⟨⟨(R Z885 u20 20),Z5633,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2041,(R Z7464 u108 108),Z2041,Z2041⟩,Z3388,Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5261 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5783 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u62 (R u46 Z2354 46) 62),Z3827⟩,⟨⟨(R u65 Z430 65),(R Z5433 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1579 u63 63),Z6815,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u116 Z2645 116),Z4347⟩,⟨⟨(R u7 Z710 7),(R Z5542 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1815,Z7077,Z1815,Z1815⟩,(R u121 Z2963 121),(R Z4580 u106 106)⟩,⟨⟨(R u84 Z945 84),(R Z5664 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2086 57),(R Z7614 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3521,Z4988⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5289,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1331 94),Z5823,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u127 Z2433 127),Z3875⟩,⟨⟨(R u12 Z496 12),(R Z5459 u102 102),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u94 Z1646 94),(R Z6852 u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R Z2740 u54 54) u61 61),(R Z4426 u102 102)⟩,⟨⟨(R u12 Z764 12),Z5577,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u116 Z1856 116),Z7145,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z3059 121),Z4654⟩,⟨⟨Z1032,(R (R Z5710 u102 102) u106 106),Z1032,Z1032⟩,⟨(R Z2160 u58 58),(R (R Z7750 u28 28) u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3572,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5198 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z5734 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2247,Z3658⟩,⟨⟨(R u71 Z332 71),(R (R Z5363 u102 102) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1431 84),Z6743,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z4195⟩,⟨⟨(R u12 Z561 12),Z5484,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1723,Z6905,Z1723,Z1723⟩,Z2855,(R (R Z4513 u102 102) u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5615 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z7265,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5227,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,(R Z5764 u106 106),Z1198,Z1198⟩,Z2295,Z3763⟩,⟨⟨(R u71 Z369 71),Z5387,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6786,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2560,Z4291⟩,⟨⟨(R u46 Z659 46),(R Z5521 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1768,Z7046,Z1768,Z1768⟩,(R u116 Z2923 116),(R Z4553 u106 106)⟩,⟨⟨(R u84 Z894 84),Z5639,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2052,(R Z7508 u108 108),Z2052,Z2052⟩,Z3443,(R Z4968 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5270 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1251 57),Z5792,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u62 (R u46 Z2362 46) 62),Z3833⟩,⟨⟨(R u12 Z443 12),Z5438,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u127 Z1592 127),(R Z6825 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u116 (R u84 Z2699 84) 116),Z4362⟩,⟨⟨(R u7 Z722 7),(R Z5546 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z7090,Z1819,Z1819⟩,(R u57 Z3021 57),Z4599⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5670 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2099 57),Z7660,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3530,(R (R Z5002 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5298,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1358,Z5833,Z1358,Z1358⟩,Z2440,Z4062⟩,⟨⟨(R u12 Z503 12),(R Z5465 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1668 1),(R Z6859 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2745 u61 61),(R Z4431 u106 106)⟩,⟨⟨Z782,Z5593,Z782,Z782⟩,⟨Z1893,(R Z7154 u108 108),Z1893,Z1893⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4683⟩,⟨⟨Z1053,(R (R Z5714 u102 102) u106 106),Z1053,Z1053⟩,⟨Z2198,(R (R Z7765 u28 28) u108 108),Z2198,Z2198⟩,Z3593,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5205,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R Z5745 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u12 Z2251 12),Z3691⟩,⟨⟨(R u7 Z339 7),(R Z5368 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z6750,Z1447,Z1447⟩,(R u57 Z2509 57),(R Z4211 u102 102)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5489,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1729,(R Z6955 u108 108),Z1729,Z1729⟩,(R u127 Z2862 127),(R Z4518 u102 102)⟩,⟨⟨Z864,Z5621,Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z7283 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351,Z4948⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5248 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1215 84),(R Z5769 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2332,Z3783⟩,⟨⟨(R u1 Z405 1),Z5405,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6795,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4326 u102 102)⟩,⟨⟨Z679,Z5529,Z679,Z679⟩,⟨Z1787,Z7060,Z1787,Z1787⟩,(R u57 Z2946 57),(R Z4562 u106 106)⟩,⟨⟨(R u84 Z906 84),(R Z5654 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2076,(R Z7542 u108 108),Z2076,Z2076⟩,Z3491,Z4976⟩⟩,⟨⟨⟨Z194,(R Z5275 u106 106),Z194,Z194⟩,⟨(R u121 Z1276 121),Z5804,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u46 Z2368 46) 62),Z3859⟩,⟨⟨(R u12 Z455 12),Z5446,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1600,(R Z6840 u28 28),Z1600,Z1600⟩,(R u116 (R u84 Z2705 84) 116),(R Z4384 u106 106)⟩,⟨⟨(R u71 Z739 71),Z5559,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z7108 u28 28),Z1825,Z1825⟩,(R u57 Z3034 57),Z4628⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5678,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2121 121),Z7705,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3547,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5321,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z6719,Z1373,Z1373⟩,(R u127 Z2446 127),(R Z4080 u102 102)⟩,⟨⟨(R Z541 u76 76),(R Z5469 u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1694 65),Z6866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2769 u118 118) u125 125),Z4437⟩,⟨⟨Z800,(R Z5601 u102 102),Z800,Z800⟩,⟨Z1923,(R Z7192 u28 28),Z1923,Z1923⟩,(R u127 Z3254 127),Z4711⟩,⟨⟨Z1073,(R Z5719 u102 102),Z1073,Z1073⟩,⟨Z2213,Z7798,Z2213,Z2213⟩,Z3615,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5213,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5755 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u12 Z2255 12),Z3713⟩,⟨⟨(R u7 Z343 7),(R Z5374 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6756,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2518 57),Z4231⟩,⟨⟨Z635,Z5496,Z635,Z635⟩,⟨Z1754,Z7009,Z1754,Z1754⟩,(R u127 Z2869 127),(R Z4530 u102 102)⟩,⟨⟨Z881,Z5627,Z881,Z881⟩,⟨(R u71 Z2022 71),(R Z7419 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373,(R Z4956 u106 106)⟩⟩,⟨⟨⟨Z88,Z5255,Z88,Z88⟩,⟨(R u84 Z1227 84),(R Z5774 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2345 u110 110) u125 125),Z3805⟩,⟨⟨(R u65 Z422 65),Z5423,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R Z6808 u28 28),Z1554,Z1554⟩,Z2632,(R Z4332 u106 106)⟩,⟨⟨(R u94 Z690 94),(R Z5536 u102 102),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1796,Z7069,Z1796,Z1796⟩,(R u121 Z2956 121),(R Z4571 u106 106)⟩,⟨⟨Z935,(R Z5658 u102 102),Z935,Z935⟩,⟨(R Z2080 u102 102),(R (R Z7593 u28 28) u108 108),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3501,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5283,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5817,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2428,Z3863⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5455 u102 102),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6845 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2711 84) 116),Z4402⟩,⟨⟨(R u71 Z746 71),Z5566,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z7128 u28 28),Z1833,Z1833⟩,(R u127 (R u121 Z3055 121) 127),Z4636⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5691,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u121 Z2128 121),(R Z7741 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5330 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z6727 u108 108),Z1390,Z1390⟩,Z2463,(R Z4084 u106 106)⟩,⟨⟨(R u12 Z547 12),Z5474,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1701 65),(R Z6880 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2828,Z4478⟩,⟨⟨(R Z807 u76 76),(R Z5605 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u46 Z1935 46),Z7203,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4926 u102 102)⟩,⟨⟨Z1082,(R Z5725 u102 102),Z1082,Z1082⟩,⟨(R Z2237 u108 108),(R Z7814 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3620,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5051,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1125 u118 118),(R Z5730 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2244,Z3649⟩,⟨⟨(R u71 Z329 71),Z5354,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1425 84),(R Z6738 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2489,Z4110⟩,⟨⟨(R u12 Z555 12),Z5481,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1715,(R Z6897 u108 108),Z1715,Z1715⟩,Z2838,Z4498⟩,⟨⟨(R u1 Z819 1),(R Z5612 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1993 7),(R Z7244 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325,Z4934⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5224 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R Z5761 u106 106),Z1191,Z1191⟩,(R u12 Z2260 12),Z3756⟩,⟨⟨(R u71 Z365 71),(R Z5379 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6782,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u121 Z2544 121),(R Z4271 u102 102)⟩,⟨⟨Z652,Z5513,Z652,Z652⟩,⟨(R (R Z1763 u102 102) u106 106),Z7039,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4542 u102 102)⟩,⟨⟨(R Z886 u20 20),Z5634,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2042,(R Z7470 u108 108),Z2042,Z2042⟩,Z3390,Z4962⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5263 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5786 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 (R u46 Z2356 46) 62),Z3829⟩,⟨⟨(R u65 Z431 65),Z5434,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1586 127),Z6818,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2665,Z4349⟩,⟨⟨(R u7 Z713 7),(R Z5543 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1816,(R Z7078 u108 108),Z1816,Z1816⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4582 u106 106)⟩,⟨⟨(R u84 Z948 84),(R Z5665 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2089 57),(R Z7623 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522,(R Z4991 u102 102)⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨(R Z1338 u122 122),Z5825,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u127 Z2435 127),Z3881⟩,⟨⟨(R u12 Z497 12),(R Z5460 u102 102),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1649,Z6853,Z1649,Z1649⟩,(R (R Z2741 u54 54) u61 61),(R Z4427 u102 102)⟩,⟨⟨(R u12 Z770 12),(R Z5588 u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 Z1863 116),Z7147,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z3060 121),Z4666⟩,⟨⟨Z1044,(R (R Z5711 u102 102) u106 106),Z1044,Z1044⟩,⟨Z2189,(R Z7751 u28 28),Z2189,Z2189⟩,Z3579,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5199,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),(R Z5735 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2248,Z3663⟩,⟨⟨(R u71 Z333 71),(R Z5364 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1435 84),(R Z6744 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2504 u110 110) u128 128),Z4199⟩,⟨⟨(R u12 Z564 12),Z5485,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,Z6906,Z1724,Z1724⟩,(R u127 Z2856 127),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R u65 Z849 65),Z5617,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R Z7268 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3335,Z4944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,(R Z5765 u106 106),Z1202,Z1202⟩,(R u46 Z2296 46),Z3776⟩,⟨⟨(R u71 Z370 71),Z5391,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6789 u108 108),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4306⟩,⟨⟨Z663,(R Z5522 u106 106),Z663,Z663⟩,⟨Z1773,(R Z7049 u108 108),Z1773,Z1773⟩,(R (R Z2928 u118 118) u128 128),(R Z4554 u106 106)⟩,⟨⟨(R u84 Z903 84),Z5640,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2061,(R Z7518 u108 108),Z2061,Z2061⟩,Z3446,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5271 u106 106),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u121 Z1265 121),Z5798,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 (R u46 Z2364 46) 62),Z3835⟩,⟨⟨(R u12 Z452 12),Z5440,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u127 Z1595 127),Z6831,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u116 (R u84 Z2701 84) 116),Z4374⟩,⟨⟨(R u7 Z723 7),(R Z5547 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z7091 u108 108),Z1820,Z1820⟩,(R u57 Z3022 57),Z4602⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5672,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u57 Z2100 57),(R Z7663 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3534,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5304,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1363 u28 28),Z5847,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u127 Z2441 127),Z4066⟩,⟨⟨Z512,(R Z5466 u106 106),Z512,Z512⟩,⟨(R u1 Z1672 1),Z6862,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,(R Z4432 u106 106)⟩,⟨⟨Z788,(R (R Z5598 u102 102) u106 106),Z788,Z788⟩,⟨Z1914,(R Z7163 u108 108),Z1914,Z1914⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4694⟩,⟨⟨Z1058,(R (R Z5715 u102 102) u106 106),Z1058,Z1058⟩,⟨Z2204,Z7769,Z2204,Z2204⟩,Z3610,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),(R Z5750 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u12 Z2252 12),Z3696⟩,⟨⟨(R u7 Z340 7),(R Z5369 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z6751,Z1461,Z1461⟩,(R u57 Z2512 57),(R Z4215 u106 106)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5490,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1732,(R Z6978 u108 108),Z1732,Z1732⟩,(R u127 Z2865 127),(R Z4523 u102 102)⟩,⟨⟨Z869,Z5622,Z869,Z869⟩,⟨(R u71 Z2018 71),(R Z7333 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352,Z4949⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5249,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1221 84),(R Z5770 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2336,Z3784⟩,⟨⟨(R u65 Z415 65),Z5409,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6798,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u116 Z2602 116),(R Z4327 u102 102)⟩,⟨⟨(R u94 Z681 94),(R (R Z5532 u102 102) u106 106),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1788,Z7061,Z1788,Z1788⟩,(R u57 Z2947 57),(R Z4566 u106 106)⟩,⟨⟨Z915,(R Z5655 u102 102),Z915,Z915⟩,⟨(R Z2077 u102 102),Z7547,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3495,(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5277,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5807,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u46 Z2370 46),Z3860⟩,⟨⟨(R u12 Z456 12),Z5449,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1606,(R Z6841 u28 28),Z1606,Z1606⟩,(R u116 (R u84 Z2707 84) 116),Z4390⟩,⟨⟨(R u71 Z740 71),Z5560,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z7118 u28 28),Z1827,Z1827⟩,(R u127 (R u121 Z3045 121) 127),Z4630⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5682,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2123 121),(R Z7708 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3548,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,Z6720,Z1384,Z1384⟩,Z2449,(R Z4081 u106 106)⟩,⟨⟨(R Z543 u76 76),(R Z5470 u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1695 65),Z6868,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4470 u102 102)⟩,⟨⟨Z804,(R Z5602 u102 102),Z804,Z804⟩,⟨Z1925,Z7194,Z1925,Z1925⟩,(R u127 Z3257 127),Z4722⟩,⟨⟨Z1076,(R Z5720 u102 102),Z1076,Z1076⟩,⟨Z2214,(R Z7799 u108 108),Z2214,Z2214⟩,Z3616,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),(R Z5756 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2256,Z3716⟩,⟨⟨(R u7 Z344 7),(R Z5375 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1476 94),Z6757,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u57 Z2524 57),Z4234⟩,⟨⟨Z641,Z5500,Z641,Z641⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7012 u108 108),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,Z2874,(R Z4531 u102 102)⟩,⟨⟨Z882,Z5628,Z882,Z882⟩,⟨(R u71 Z2023 71),(R Z7440 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382,Z4957⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5258 u102 102) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1232,(R Z5775 u106 106),Z1232,Z1232⟩,(R (R Z2346 u110 110) u125 125),Z3806⟩,⟨⟨(R u65 Z424 65),Z5425,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1558,Z6810,Z1558,Z1558⟩,(R Z2634 u52 52),Z4334⟩,⟨⟨(R u94 Z692 94),(R Z5537 u102 102),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1799,(R Z7072 u28 28),Z1799,Z1799⟩,(R u121 Z2957 121),(R Z4575 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5660 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2081,Z7605,Z2081,Z2081⟩,Z3505,Z4984⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5285,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5818,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2429,Z3864⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5456 u102 102),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6847 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2712 84) 116),Z4407⟩,⟨⟨(R u71 Z748 71),Z5568,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z7130 u28 28),Z1836,Z1836⟩,(R u127 (R u121 Z3056 121) 127),Z4640⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5705,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z2131 u106 106),(R Z7743 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3566,(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5342 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,Z6731,Z1391,Z1391⟩,(R u46 Z2465 46),Z4091⟩,⟨⟨(R u12 Z548 12),Z5475,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1703 65),Z6888,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2829,Z4482⟩,⟨⟨(R Z809 u76 76),(R Z5608 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1981 7),Z7204,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4927 u106 106)⟩,⟨⟨Z1088,(R Z5726 u102 102),Z1088,Z1088⟩,⟨(R Z2238 u108 108),(R Z7823 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3632,Z5039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5196,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),(R Z5732 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2245,Z3651⟩,⟨⟨(R u71 Z330 71),Z5358,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z6740,Z1427,Z1427⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z4114⟩,⟨⟨(R u12 Z557 12),Z5482,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1718,Z6900,Z1718,Z1718⟩,(R Z2850 u63 63),Z4502⟩,⟨⟨(R u1 Z823 1),(R Z5613 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z7250 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,Z4940⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5225 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1196,(R Z5762 u106 106),Z1196,Z1196⟩,(R u12 Z2261 12),Z3757⟩,⟨⟨(R u71 Z367 71),(R Z5380 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6783 u28 28),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2550 121),(R Z4274 u106 106)⟩,⟨⟨Z654,Z5515,Z654,Z654⟩,⟨(R (R Z1764 u102 102) u106 106),Z7040,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4546 u102 102)⟩,⟨⟨(R Z887 u20 20),Z5635,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2044,(R Z7475 u108 108),Z2044,Z2044⟩,Z3437,Z4963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5268 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),Z5790,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2358 46) 62),Z3830⟩,⟨⟨Z436,Z5435,Z436,Z436⟩,⟨(R u127 Z1588 127),Z6821,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u116 Z2693 116),Z4350⟩,⟨⟨(R u7 Z716 7),(R Z5544 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,Z7081,Z1817,Z1817⟩,Z3018,(R Z4583 u106 106)⟩,⟨⟨(R u84 Z952 84),(R Z5667 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2095 57),(R Z7627 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524,(R Z4992 u106 106)⟩⟩,⟨⟨⟨Z268,Z5292,Z268,Z268⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,(R u127 Z2437 127),Z3939⟩,⟨⟨(R u12 Z499 12),(R Z5461 u102 102),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1657 u128 128),Z6856,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2743 u54 54) u61 61),(R Z4429 u106 106)⟩,⟨⟨(R u12 Z775 12),Z5589,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1866 u108 108),(R Z7148 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3071,Z4674⟩,⟨⟨Z1046,(R (R Z5712 u102 102) u106 106),Z1046,Z1046⟩,⟨Z2194,(R (R Z7759 u28 28) u108 108),Z2194,Z2194⟩,Z3589,(R Z5017 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z5736 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u12 Z2249 12),Z3665⟩,⟨⟨(R u7 Z336 7),(R Z5365 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1438 84),Z6747,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z4206⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5486,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1726,(R Z6913 u108 108),Z1726,Z1726⟩,(R u127 Z2859 127),(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R u65 Z854 65),Z5619,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),Z7273,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3337,Z4946⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5236 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1203 u20 20),(R Z5766 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u46 Z2299 46),Z3780⟩,⟨⟨(R u1 Z396 1),Z5394,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6790,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4322⟩,⟨⟨(R u46 Z665 46),Z5524,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1779,Z7055,Z1779,Z1779⟩,(R u57 Z2939 57),(R Z4555 u106 106)⟩,⟨⟨(R u84 Z904 84),Z5643,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2073,(R (R Z7527 u28 28) u108 108),Z2073,Z2073⟩,Z3472,Z4971⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5272 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1270 121),Z5800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 (R u46 Z2365 46) 62),Z3854⟩,⟨⟨(R u12 Z453 12),(R Z5443 u102 102),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u127 Z1597 127),Z6832,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u116 (R u84 Z2702 84) 116),(R Z4379 u102 102)⟩,⟨⟨(R u71 Z733 71),(R Z5548 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z7102,Z1822,Z1822⟩,(R u57 Z3032 57),Z4614⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5673,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2102 57),(R Z7669 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3545,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5316 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1364 u28 28),Z5850,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2443 127),Z4074⟩,⟨⟨Z535,(R Z5467 u106 106),Z535,Z535⟩,⟨(R u65 Z1689 65),Z6864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2766 u118 118) u125 125),Z4433⟩,⟨⟨Z794,(R Z5599 u102 102),Z794,Z794⟩,⟨(R Z1919 u102 102),Z7188,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4698⟩,⟨⟨Z1070,(R Z5717 u102 102),Z1070,Z1070⟩,⟨Z2207,(R Z7772 u108 108),Z2207,Z2207⟩,Z3613,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5211 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),(R Z5753 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2253,Z3706⟩,⟨⟨(R u7 Z341 7),(R Z5370 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6753,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2515 57),(R Z4216 u106 106)⟩,⟨⟨Z621,Z5491,Z621,Z621⟩,⟨Z1734,(R Z6988 u108 108),Z1734,Z1734⟩,(R u127 Z2866 127),(R Z4526 u102 102)⟩,⟨⟨Z871,Z5623,Z871,Z871⟩,⟨(R u71 Z2019 71),(R (R Z7358 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,Z4950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1225 84),(R Z5771 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2342 u110 110) u125 125),Z3789⟩,⟨⟨(R u65 Z418 65),(R Z5420 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6799,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2611 u118 118) u122 122),(R Z4329 u106 106)⟩,⟨⟨(R u94 Z684 94),(R Z5534 u102 102),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1791,(R Z7064 u108 108),Z1791,Z1791⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4567 u106 106)⟩,⟨⟨Z917,(R Z5656 u102 102),Z917,Z917⟩,⟨(R Z2078 u102 102),(R Z7548 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3498,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5279,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,Z5809,Z1288,Z1288⟩,Z2401,Z3861⟩,⟨⟨(R Z487 u76 76),Z5451,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1614,(R Z6843 u28 28),Z1614,Z1614⟩,(R u116 (R u84 Z2708 84) 116),Z4392⟩,⟨⟨(R u71 Z742 71),Z5563,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z7123,Z1829,Z1829⟩,(R u121 Z3047 121),Z4632⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5683,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2125 121),(R Z7714 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3550,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5324,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,Z6723,Z1388,Z1388⟩,Z2454,(R Z4082 u106 106)⟩,⟨⟨(R Z544 u76 76),(R Z5471 u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1698 65),(R Z6874 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,(R Z4474 u106 106)⟩,⟨⟨(R Z805 u76 76),(R Z5603 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u46 Z1926 46),Z7195,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4921⟩,⟨⟨Z1077,(R Z5721 u102 102),Z1077,Z1077⟩,⟨Z2230,Z7802,Z2230,Z2230⟩,Z3617,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R Z5757 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u12 Z2257 12),Z3742⟩,⟨⟨(R u71 Z361 71),(R Z5376 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R Z6760 u108 108),Z1485,Z1485⟩,(R u121 Z2535 121),Z4239⟩,⟨⟨Z646,Z5509,Z646,Z646⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7018 u108 108),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2878,(R Z4534 u102 102)⟩,⟨⟨Z883,Z5629,Z883,Z883⟩,⟨Z2030,(R (R Z7449 u28 28) u108 108),Z2030,Z2030⟩,Z3384,Z4958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5259 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5776 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2347 u125 125),Z3823⟩,⟨⟨(R u65 Z427 65),Z5431,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1559,Z6811,Z1559,Z1559⟩,(R Z2635 u52 52),Z4339⟩,⟨⟨(R Z700 u110 110),(R Z5538 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1813,Z7074,Z1813,Z1813⟩,(R u121 Z2961 121),(R Z4578 u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z5661 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2082 u102 102),(R Z7608 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3506,Z4985⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5286,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5819,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u127 Z2430 127),Z3866⟩,⟨⟨(R Z491 u106 106),(R Z5457 u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1638,Z6848,Z1638,Z1638⟩,(R u116 Z2713 116),Z4411⟩,⟨⟨(R u71 Z749 71),Z5569,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),(R Z7132 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u127 (R u121 Z3057 121) 127),Z4642⟩,⟨⟨(R u84 Z1017 84),(R (R Z5708 u102 102) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z2143 46),(R (R Z7744 u28 28) u108 108),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3568,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5343,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,Z6733,Z1392,Z1392⟩,(R u46 Z2467 46),Z4095⟩,⟨⟨(R u12 Z550 12),Z5476,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1704 65),Z6893,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2831,Z4486⟩,⟨⟨(R Z810 u76 76),(R Z5609 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1984 7),(R Z7211 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317,Z4928⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5727 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2239 u108 108),(R Z7827 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3642,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5197 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5733 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2246 12),Z3656⟩,⟨⟨(R u71 Z331 71),Z5360,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1429 84),Z6741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2502 u108 108) u110 110),Z4191⟩,⟨⟨(R u12 Z559 12),Z5483,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1720,Z6903,Z1720,Z1720⟩,(R u127 Z2853 127),Z4506⟩,⟨⟨(R u1 Z828 1),(R Z5614 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1996 7),(R (R Z7253 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3327,(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5226,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,(R Z5763 u106 106),Z1197,Z1197⟩,(R u12 Z2262 12),Z3762⟩,⟨⟨(R u71 Z368 71),Z5382,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6785,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2556,(R Z4275 u106 106)⟩,⟨⟨(R u46 Z656 46),Z5517,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1765,(R Z7043 u28 28),Z1765,Z1765⟩,(R u116 Z2910 116),(R Z4547 u102 102)⟩,⟨⟨(R u84 Z892 84),Z5638,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2047,(R Z7479 u108 108),Z2047,Z2047⟩,Z3441,Z4966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5269 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1250 57),Z5791,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u62 (R u46 Z2360 46) 62),Z3832⟩,⟨⟨Z440,Z5437,Z440,Z440⟩,⟨(R u127 Z1589 127),Z6822,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u116 (R u84 Z2696 84) 116),Z4359⟩,⟨⟨(R u7 Z719 7),(R Z5545 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z7085 u28 28),Z1818,Z1818⟩,(R u57 Z3020 57),Z4594⟩,⟨⟨Z969,(R Z5668 u106 106),Z969,Z969⟩,⟨(R u57 Z2097 57),(R Z7639 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3528,Z4994⟩⟩,⟨⟨⟨Z270,Z5295,Z270,Z270⟩,⟨Z1355,Z5832,Z1355,Z1355⟩,(R u127 Z2439 127),Z4058⟩,⟨⟨(R u12 Z500 12),(R Z5464 u106 106),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2744 u54 54) u61 61),(R Z4430 u106 106)⟩,⟨⟨(R u12 Z777 12),Z5590,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1871,Z7153,Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4679⟩,⟨⟨Z1049,(R (R Z5713 u102 102) u106 106),Z1049,Z1049⟩,⟨Z2196,(R (R Z7763 u28 28) u108 108),Z2196,Z2196⟩,Z3591,(R Z5018 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R Z5738 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2250,Z3666⟩,⟨⟨(R u7 Z337 7),(R Z5366 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1443 u76 76),Z6749,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2507,(R Z4210 u102 102)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5488,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1728,(R Z6942 u108 108),Z1728,Z1728⟩,(R u127 Z2860 127),(R (R Z4516 u102 102) u106 106)⟩,⟨⟨(R u65 Z856 65),Z5620,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),(R Z7274 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3339,Z4947⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5237 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u20 20),(R Z5768 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u46 Z2304 46),Z3782⟩,⟨⟨(R u1 Z398 1),Z5397,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6794,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R (R Z2585 u54 54) u58 58),(R Z4325 u102 102)⟩,⟨⟨(R u46 Z670 46),Z5528,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1782,(R Z7058 u28 28),Z1782,Z1782⟩,(R u57 Z2941 57),(R Z4559 u106 106)⟩,⟨⟨(R u84 Z905 84),(R (R Z5653 u102 102) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2074,Z7539,Z2074,Z2074⟩,Z3489,Z4972⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5274 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1274 121),Z5802,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 (R u46 Z2367 46) 62),Z3858⟩,⟨⟨(R u12 Z454 12),(R Z5444 u106 106),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u127 Z1598 127),(R Z6835 u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u116 Z2704 116),(R Z4383 u106 106)⟩,⟨⟨(R u71 Z736 71),Z5551,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R Z7103 u108 108),Z1823,Z1823⟩,(R u57 Z3033 57),Z4625⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5675,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2105,(R (R Z7693 u28 28) u108 108),Z2105,Z2105⟩,Z3546,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5317 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),Z6717,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 Z2444 127),(R Z4079 u102 102)⟩,⟨⟨(R Z540 u76 76),(R Z5468 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),(R Z6865 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2767 u118 118) u125 125),Z4435⟩,⟨⟨Z799,(R Z5600 u102 102),Z799,Z799⟩,⟨(R Z1920 u102 102),Z7191,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4702⟩,⟨⟨Z1072,(R Z5718 u102 102),Z1072,Z1072⟩,⟨Z2212,(R Z7778 u108 108),Z2212,Z2212⟩,Z3614,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5212 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R Z5754 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2254,Z3708⟩,⟨⟨(R u7 Z342 7),(R Z5373 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6754 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2516 57),Z4218⟩,⟨⟨Z629,Z5494,Z629,Z629⟩,⟨Z1741,(R (R Z6997 u28 28) u108 108),Z1741,Z1741⟩,(R u127 Z2868 127),(R Z4527 u102 102)⟩,⟨⟨Z873,Z5626,Z873,Z873⟩,⟨(R u71 Z2021 71),(R Z7407 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5253,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1226 84),(R Z5772 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2344 u110 110) u125 125),Z3803⟩,⟨⟨(R u65 Z421 65),(R Z5421 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z6802 u108 108),Z1553,Z1553⟩,Z2613,(R Z4331 u106 106)⟩,⟨⟨Z689,(R Z5535 u102 102),Z689,Z689⟩,⟨Z1793,Z7067,Z1793,Z1793⟩,(R u121 Z2955 121),(R Z4570 u106 106)⟩,⟨⟨Z932,(R Z5657 u102 102),Z932,Z932⟩,⟨(R Z2079 u102 102),(R Z7557 u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3500,Z4982⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5282,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1296,Z5814,Z1296,Z1296⟩,(R Z2425 u63 63),Z3862⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5454 u102 102) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2710 84) 116),Z4399⟩,⟨⟨(R u71 Z745 71),Z5564,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R Z7124 u108 108),Z1831,Z1831⟩,(R u121 Z3048 121),Z4634⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5685,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2126 121),(R Z7723 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3563,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5329 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,Z6724,Z1389,Z1389⟩,Z2459,(R Z4083 u106 106)⟩,⟨⟨Z545,Z5473,Z545,Z545⟩,⟨(R u65 Z1700 65),(R Z6878 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2826,(R Z4476 u106 106)⟩,⟨⟨(R Z806 u76 76),(R Z5604 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u46 Z1929 46),(R Z7198 u108 108),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4923⟩,⟨⟨Z1079,(R Z5722 u102 102),Z1079,Z1079⟩,⟨(R Z2236 u108 108),(R Z7808 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3619,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5217,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),(R Z5758 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2258 12),Z3746⟩,⟨⟨(R u71 Z362 71),(R Z5377 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z6761,Z1487,Z1487⟩,(R u121 Z2538 121),Z4266⟩,⟨⟨Z649,(R Z5510 u102 102),Z649,Z649⟩,⟨(R Z1761 u102 102),(R Z7027 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2888,(R Z4535 u102 102)⟩,⟨⟨Z884,Z5632,Z884,Z884⟩,⟨Z2036,Z7461,Z2036,Z2036⟩,Z3386,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5260 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5781 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2351 46) 62),Z3824⟩,⟨⟨(R u65 Z428 65),(R Z5432 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,(R Z6814 u108 108),Z1565,Z1565⟩,(R Z2637 u52 52),Z4345⟩,⟨⟨(R u7 Z707 7),(R Z5539 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,Z7075,Z1814,Z1814⟩,(R u121 Z2962 121),(R Z4579 u106 106)⟩,⟨⟨(R Z941 u20 20),(R Z5663 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z7613,Z2083,Z2083⟩,Z3519,Z4987⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5287,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1326 94),Z5820,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2431,Z3868⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5458 u102 102),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u94 Z1644 94),Z6849,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2719,Z4422⟩,⟨⟨Z758,Z5572,Z758,Z758⟩,⟨(R u116 Z1854 116),(R (R Z7133 u28 28) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3058 121),Z4650⟩,⟨⟨Z1023,(R (R Z5709 u102 102) u106 106),Z1023,Z1023⟩,⟨(R u46 Z2154 46),(R Z7749 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3570,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5344,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z6734,Z1393,Z1393⟩,(R u46 Z2469 46),Z4098⟩,⟨⟨(R u12 Z551 12),Z5478,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,Z2832,Z4490⟩,⟨⟨(R u1 Z814 1),(R Z5610 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z7223 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318,Z4929⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5728 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2240 u108 108),(R Z7829 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3644,Z5044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17115 ok17115)
