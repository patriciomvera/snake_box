import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125359358771211) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1130525562596212762) (lf 12013854883) (lf 12013854883)) (node (lf 127556839309448) (lf 10738139168) (lf 127556839309448) (lf 127556839309448)) (lf 7986798679)) (node (node (lf 1155085) (lf 13422362664) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1130534361105285182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 8781478938181588418608) (lf 14430134467) (lf 14430134467)) (lf 3473693)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 8781478916191355863048) (lf 31339638464533) (lf 31339638464533)) (lf 123710025162911) (lf 3359067)) (node (node (lf 8043618172539944263818) (lf 16108011622) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 6125057704176870785044) (lf 4228341815) (lf 4228341815)) (lf 15638257865) (lf 327691))) (node (node (node (lf 1335431) (lf 1966091) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 137999715483684) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 7010591500505180471332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056411)) (node (node (lf 139275) (lf 15704342568) (lf 139275) (lf 139275)) (node (lf 130303739076749) (lf 5460866824533992112136) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112082825364) (lf 12348686392) (lf 117112082825364) (lf 117112082825364)) (lf 3195179)) (node (node (lf 12147925125) (lf 119859250413626) (lf 12147925125) (lf 12147925125)) (node (lf 34638441930775) (lf 1044909887320686600) (lf 34638441930775) (lf 34638441930775)) (lf 15772459235) (lf 3359079)) (node (node (lf 121506572230797) (lf 1130525561388253192) (lf 121506572230797) (lf 121506572230797)) (node (lf 401441) (lf 747680007421476886) (lf 401441) (lf 401441)) (lf 16175177963) (lf 1053941275965161483))) (node (node (node (lf 4630683653) (lf 8633995046589074866204) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 137999850012710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 7453277330577507614758) (lf 130305886822541) (lf 130305886822541)) (lf 3350935)) (node (node (lf 1433735) (lf 15033794604) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 84671522357256) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 13153992772) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 10134659209) (lf 15034056780) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 6051252709085342334988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108474425541) (lf 3187075)) (node (node (lf 4228112411) (lf 1130491477332590612) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 720660608143589402) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090799) (lf 963872583899070522))) (node (node (node (lf 1237127) (lf 1053936877918584872) (lf 1237127) (lf 1237127)) (node (lf 31338833158153) (lf 138000521101360) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523156041) (lf 1044926379995103270) (lf 44535523156041) (lf 44535523156041)) (lf 3326223)) (node (node (lf 5436219409) (lf 119858847760436) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 8560036922513145774088) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305051) (lf 127550328864848) (lf 15101305051) (lf 15101305051)) (lf 3260747)) (node (node (lf 50029859676187) (lf 16107880534) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414162721943142426) (lf 127552744914956) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 135805726941351) (lf 94560953106443)) (node (node (lf 1318945) (lf 1130507970141470742) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 10335485978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 131955086163979)))) (node (node (node (node (lf 548871) (lf 1835143) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 1130494776672829472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1044923081460154400) (lf 1663051) (lf 1663051)) (lf 2023639)) (node (node (lf 81000833945388945089052676) (lf 123159530078248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 16846143582) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 882802289357127728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211553)) (node (node (lf 1220629) (lf 119858981978166) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 107761266884616) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1008928926440472734) (lf 3162463)) (node (node (lf 18143888236565) (lf 1130485978969063432) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9932455956) (lf 860289795624386718) (lf 860289795624386718)) (lf 16175145161) (lf 900814492534374444))) (node (node (node (lf 1597579) (lf 10469310492) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 1130514568150859812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 855774095059959844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056381)) (node (node (lf 647179) (lf 98967589650476) (lf 647179) (lf 647179)) (node (lf 1062952877965025420) (lf 630578719991365640) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587159) (lf 1044936275599687736) (lf 48934106587159) (lf 48934106587159)) (lf 3326251)) (node (node (lf 117110136283269) (lf 1080992565912485946) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 7010429357724455305228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15504007363) (lf 3441003)) (node (node (lf 6936696433977169445004) (lf 1130491476795719692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 855766398478565398) (lf 14161633475) (lf 14161633475)) (lf 16175177957) (lf 12080734260))) (node (node (node (lf 13221568645) (lf 1008923974744850460) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 138001057775658) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097415308) (lf 101166210285606) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3260681)) (node (node (lf 1695919) (lf 128654404042796) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 6125057697579801018376) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350219) (lf 107758045757508) (lf 122610379350219) (lf 122610379350219)) (lf 3408183)) (node (node (lf 12416376969) (lf 16107798604) (lf 12416376969) (lf 12416376969)) (node (lf 3825655861) (lf 720652911562194956) (lf 3825655861) (lf 3825655861)) (lf 130307497435301) (lf 102263909990407)) (node (node (lf 6375858207) (lf 1130507970007253012) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 91269800181786) (lf 125907840344261) (lf 125907840344261)) (lf 1080995317913796782) (lf 1053944574500093959))) (node (node (node (lf 9740061023700435124228) (lf 12080021544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 1130507972423172152) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513254010252525584) (lf 11811553322) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3162391)) (node (node (lf 10805715081) (lf 125356405981236) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 9127149576) (lf 3959857203) (lf 3959857203)) (lf 15101305045) (lf 3539277)) (node (node (lf 85232590831888008332066826) (lf 126458467762266) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 6051225691885624573972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108016365787996326) (lf 109960491499560)) (node (node (lf 15100813471) (lf 1130525562327777302) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 91270202834976) (lf 57729796874309) (lf 57729796874309)) (lf 2056439) (lf 1053958868151468043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956696973323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1130507970812559392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 8560036937906308562980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871)) (node (node (lf 112709673787525) (lf 14362001448) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 138002265997386) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531272257522516036) (lf 130853695766576) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162407)) (node (node (lf 10182981059645083369476) (lf 128655075131446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 111059801817096) (lf 103915996881045) (lf 103915996881045)) (lf 123709958095008) (lf 3342687)) (node (node (lf 1279039888305635348) (lf 1130494775062216712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015575691422) (lf 107762072190996) (lf 105015575691422) (lf 105015575691422)) (lf 1630363545429098570) (lf 1026915279751708683))) (node (node (node (lf 7158066364012550996100) (lf 98966515908636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1130531060825522212) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 122056797306916) (lf 42336231399437) (lf 42336231399437)) (lf 137454792966332)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 6124985639985762959368) (lf 3288719403) (lf 3288719403)) (node (lf 135254830145746) (lf 12751339582) (lf 135254830145746) (lf 135254830145746)) (lf 3522861)) (node (node (lf 10256777031044682629126) (lf 119860189937736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 675616912738271244) (lf 101717107859607) (lf 101717107859607)) (lf 8634112179769926238370) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 1130500272888872972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336097181763) (lf 10067050518) (lf 42336097181763) (lf 42336097181763)) (lf 15906676909) (lf 1026920777309929483))) (node (node (node (lf 11074183301) (lf 131956428996636) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 16844980266) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 104464745218086) (lf 7449747535) (lf 7449747535)) (lf 3195149)) (node (node (lf 2214731789) (lf 1008906384169156660) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 738665111585325064) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 13556711498) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 12416458889) (lf 15034122324) (lf 12416458889) (lf 12416458889)) (node (lf 12416639157) (lf 909804095509184524) (lf 12416639157) (lf 12416639157)) (lf 1062975421309026468) (lf 954848891969896476)) (node (node (lf 14966595743) (lf 1130534358286712852) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 10335109146) (lf 125908377247941) (lf 125908377247941)) (lf 132507192107185) (lf 12482723851))) (node (node (node (lf 900799099506311300) (lf 123157516566568) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826474012186542088) (lf 1130534360702631992) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5839167571) (lf 15972810794) (lf 5839167571) (lf 5839167571)) (lf 3293463)) (node (node (lf 1543675923) (lf 7527109351664846848054) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 7453277314084833198088) (lf 12148170915) (lf 12148170915)) (lf 14832803997) (lf 3342673)) (node (node (lf 102814874558611) (lf 15302656100) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 693635711844433940) (lf 12685107381) (lf 12685107381)) (lf 57731273498665) (lf 125351036780555)) (node (node (lf 1008894837821505680) (lf 1130494776270176282) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 792721501253402656) (lf 57729259970569) (lf 57729259970569)) (lf 2056419) (lf 14227767307)))) (node (node (node (node (lf 1335429) (lf 131957099675659) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 137999447425056) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 96768029491236) (lf 129206375243971) (lf 129206375243971)) (lf 2015416)) (node (node (lf 7526974222789667537028) (lf 1835048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 138004279394384) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 855785089639366712) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 99516339626131) (lf 116560715481146) (lf 99516339626131) (lf 99516339626131)) (node (lf 846776247694688404) (lf 127552476479496) (lf 846776247694688404) (lf 846776247694688404)) (lf 6913040483) (lf 3424613)) (node (node (lf 88521223397517) (lf 1130507969201946632) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228259873) (lf 130851816718356) (lf 4228259873) (lf 4228259873)) (lf 1126030764565946594) (lf 11543085067))) (node (node (node (lf 4630585349) (lf 7527109337371195686940) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1130504672680280102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 909818389160345638) (lf 121509793849541) (lf 121509793849541)) (lf 3252619)) (node (node (lf 1302667) (lf 1008923975818592300) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 7010438362724686807048) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145686) (lf 909831584239665214) (lf 135254830145686) (lf 135254830145686)) (lf 3326257)) (node (node (lf 14429708439) (lf 16107765832) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322663) (lf 7010456379322219577356) (lf 135802505322663) (lf 135802505322663)) (lf 1603338648727339044) (lf 3359091)) (node (node (lf 2214846487) (lf 137998105182220) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 6051252716781923729434) (lf 55531042086981) (lf 55531042086981)) (lf 1648378493627121710) (lf 12214919222))) (node (node (node (lf 73735) (lf 1080992563899219996) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 1130504673351368752) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 11140726822) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 3288473609) (lf 109963242962996) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 6789149491433807593480) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675162) (lf 15972810832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309887)) (node (node (lf 101165137297544) (lf 119861129461846) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 855760900920426508) (lf 1531963) (lf 1531963)) (lf 13208400238713586335782) (lf 131951865421852)) (node (node (lf 12819095703) (lf 1130494776001740822) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 104463939911706) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1085498367919587504) (lf 13422878792))) (node (node (node (lf 614411) (lf 954873077803057192) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 138001460625470) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 7010591507102250238000) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 7010591485112017682440) (lf 12282388627) (lf 12282388627)) (lf 12913148743045081579550) (lf 3539285)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 7010483405318030360596) (lf 12685058205) (lf 12685058205)) (lf 15638257893) (lf 16107233320)) (node (node (lf 2886000675) (lf 1130507970409906202) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 104464342564896) (lf 57730333745161) (lf 57730333745161)) (lf 1859763) (lf 1053962166686400523))))) (node (node (node (node (node (lf 155653) (lf 128657893703691) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1130531060154433562) (lf 15235080355) (lf 15235080355)) (node (lf 127556839309448) (lf 122056528871456) (lf 127556839309448) (lf 127556839309448)) (lf 7986798647)) (node (node (lf 24740957921293) (lf 954875276826345512) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 16845930564) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 104465416306736) (lf 14430134419) (lf 14430134419)) (lf 3490077)) (node (node (lf 12013756563) (lf 1008923976489680950) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869924) (lf 7231979435594699227144) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1008928926708973774) (lf 3473755)) (node (node (lf 8043618171440365453450) (lf 16108044394) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732412989545260630046) (lf 90169885884436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16175145189) (lf 1138728))) (node (node (node (lf 1597575) (lf 1966219) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 1130500274499485732) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634004080183119200394) (lf 101166076067876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056379)) (node (node (lf 253969) (lf 1966120) (lf 253969) (lf 253969)) (node (lf 846773498580074636) (lf 5682227753418909384712) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990909030104334484) (lf 12348751928) (lf 990909030104334484) (lf 990909030104334484)) (lf 3244331)) (node (node (lf 14295408773) (lf 15033909306) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 1071931485487562760) (lf 31339772698647) (lf 31339772698647)) (lf 15369789635) (lf 3408231)) (node (node (lf 88521223348365) (lf 1130534357481406472) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 96767089967126) (lf 13624713411) (lf 13624713411)) (lf 15906726117) (lf 131953476034612))) (node (node (node (lf 9463472261) (lf 112160655638556) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1130525563401519142) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 792724799788285990) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3178761)) (node (node (lf 1695879) (lf 1080989266438029356) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 693629115311538184) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 13154058308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506485)) (node (node (lf 12416376981) (lf 125358016593996) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 720652909012058124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 125909316706469) (lf 3219847)) (node (node (lf 6375596059) (lf 1130493676355878932) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 720660608680460314) (lf 125907840311491) (lf 125907840311491)) (lf 132507192058063) (lf 981886982677020730))) (node (node (node (lf 1368199) (lf 11543085096) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 138000521166896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513254010252525640) (lf 1071947978161979430) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3178773)) (node (node (lf 9731940489) (lf 1026943872423198772) (lf 9731940489) (lf 9731940489)) (node (lf 131953275027600) (lf 8781397851398063046664) (lf 131953275027600) (lf 131953275027600)) (lf 14832853205) (lf 3375437)) (node (node (lf 50031738724379) (lf 1035951074228093018) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 130851279847436) (lf 105016045559963) (lf 105016045559963)) (lf 1108016365787996386) (lf 98965106622504)) (node (node (lf 2214846493) (lf 16845553686) (lf 2214846493) (lf 2214846493)) (node (lf 8412670172896167501956) (lf 127553684439066) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 963886877550231636)))) (node (node (node (node (lf 155659) (lf 1835019) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 137999447048224) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 6494001601647080685604) (lf 58829979623499) (lf 58829979623499)) (lf 2023607)) (node (node (lf 81000834017446539126980612) (lf 1026937269984591912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 16846225512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 11811815472) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 46732801187861) (lf 15033876534) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 882780299124572168) (lf 99517816152213) (lf 99517816152213)) (lf 1004422578034032798) (lf 3244383)) (node (node (lf 18143888236557) (lf 1130488177992351752) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192430) (lf 96766955749396) (lf 105015844192430) (lf 105015844192430)) (lf 1080992019110461640) (lf 918828887084204043))) (node (node (node (lf 1335443) (lf 8043555121041219354652) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 137999715794980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 107763145932836) (lf 1679437) (lf 1679437)) (lf 1941725)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (node (lf 1062952877763625100) (lf 630578720528236552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232775720983) (lf 107764890763326) (lf 52232775720983) (lf 52232775720983)) (lf 3375405)) (node (node (lf 7822230220957683957892) (lf 128655343566906) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 81373255860236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15504007331) (lf 3457387)) (node (node (lf 8117288054694580748428) (lf 1130493675819008012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 8191210135125922136086) (lf 15235375299) (lf 15235375299)) (lf 16175177933) (lf 954863182198259723))) (node (node (node (lf 10000375941) (lf 1008926173768138780) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 138001460477994) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 7453313359374526644262) (lf 1695823) (lf 1695823)) (lf 3293449)) (node (node (lf 7600842271574581133446) (lf 16107536428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 6493992579054663139336) (lf 12819226791) (lf 12819226791)) (node (lf 122610379350171) (lf 1044942872669454404) (lf 122610379350171) (lf 122610379350171)) (lf 3424567)) (node (node (lf 10805747849) (lf 1008926177526235220) (lf 10805747849) (lf 10805747849)) (node (lf 31339772813353) (lf 720652912099065868) (lf 31339772813353) (lf 31339772813353)) (lf 1062977070778040516) (lf 85770966990876)) (node (node (lf 10805829787) (lf 16845537300) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 747682206444732442) (lf 125908377215173) (lf 125908377215173)) (lf 1080995317913600174) (lf 131953878056971))) (node (node (node (lf 9740205138888510980100) (lf 837769590141796392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57728185999369) (lf 16845832248) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513254010252492816) (lf 909823886718533674) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211543)) (node (node (lf 11879456905) (lf 126455917625396) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 909801896485928968) (lf 3959873587) (lf 3959873587)) (lf 15101305037) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 1080992568059969626) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261210) (lf 693635709294297108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1108016365720846502) (lf 112159246352424)) (node (node (lf 10805813393) (lf 1130534358420930582) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 747685504979615776) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 131955623518292)))) (node (node (node (node (lf 1106053) (lf 131956697292900) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 16845635616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 11006197796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577798329)) (node (node (lf 112711552868493) (lf 123159932780584) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 1130525565817438282) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522515988) (lf 96762929479728) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211559)) (node (node (lf 10537312403) (lf 16107618358) (lf 10537312403) (lf 10537312403)) (node (lf 846777897163571364) (lf 9127460872) (lf 846777897163571364) (lf 846777897163571364)) (lf 15101313184) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 137997836435464) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 860289795624386718) (lf 9932767252) (lf 860289795624386718) (lf 860289795624386718)) (lf 1630361895557480490) (lf 1053936877918584843))) (node (node (node (lf 872488965) (lf 7527091322972686172188) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1130534359360454692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 792724797103882278) (lf 44535388872717) (lf 44535388872717)) (lf 3187075)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 6493920521460625080328) (lf 3288719399) (lf 3288719399)) (node (lf 122060220809366) (lf 12751405118) (lf 122060220809366) (lf 122060220809366)) (lf 3178801)) (node (node (lf 10256777044239291965446) (lf 15034024008) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 82472767504396) (lf 135802102669479) (lf 135802102669479)) (lf 1876069) (lf 3309935)) (node (node (lf 8117414157133615890572) (lf 1130507969470382092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 122055857782806) (lf 46734412161093) (lf 46734412161093)) (lf 15906480301) (lf 1026920779927552054))) (node (node (node (lf 13221666949) (lf 15033663516) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 138003608223786) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 855775194571587622) (lf 6375989323) (lf 6375989323)) (lf 3244301)) (node (node (lf 3288473613) (lf 100067638165556) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 8560027915313891016712) (lf 3288703017) (lf 3288703017)) (node (lf 122610245001371) (lf 127556905664586) (lf 122610245001371) (lf 122610245001371)) (lf 3473723)) (node (node (lf 828750302433935496) (lf 125358553464916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 96766418878476) (lf 12416639157) (lf 12416639157)) (lf 1062977070777794724) (lf 963856091224653852)) (node (node (lf 10671579287) (lf 1130488178931875862) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 909811792090578970) (lf 117111747289221) (lf 117111747289221)) (lf 132507192074417) (lf 12483387450))) (node (node (node (lf 106507) (lf 12214255656) (lf 106507) (lf 106507)) (node (lf 89464347826477860678565896) (lf 1130511271360757822) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6107603027) (lf 1044946171204288554) (lf 6107603027) (lf 6107603027)) (lf 3326231)) (node (node (lf 1812111379) (lf 8043618185729653817398) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 792708307113869320) (lf 12148170899) (lf 12148170899)) (lf 14832738461) (lf 3375445)) (node (node (lf 120407060603027) (lf 15436873830) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 693635712381304852) (lf 12685107373) (lf 12685107373)) (lf 57731273269289) (lf 125353654517800)) (node (node (lf 1335331) (lf 137999044395034) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 7010591498306157215776) (lf 57730333810761) (lf 57730333810761)) (lf 2056403) (lf 981902375571374166)))) (node (node (node (node (lf 1597573) (lf 131957099946090) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 1130525562998865952) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314784459) (lf 792723699739787300) (lf 129207314784459) (lf 129207314784459)) (lf 16510681272)) (node (node (lf 7527046280383705464964) (lf 131956696973352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 138004682096720) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 855785090176237624) (lf 121510330671253) (lf 121510330671253)) (lf 3408169)) (node (node (lf 117110136283283) (lf 1008923976758116410) (lf 117110136283283) (lf 117110136283283)) (node (lf 846777897163456660) (lf 130851011411976) (lf 846777897163456660) (lf 846777897163456660)) (lf 7181475939) (lf 3457381)) (node (node (lf 103914654638235) (lf 16845438984) (lf 103914654638235) (lf 103914654638235)) (node (lf 516145) (lf 7010456384819777716246) (lf 516145) (lf 516145)) (lf 1126030764565946570) (lf 11543863340))) (node (node (node (lf 1409392645) (lf 8043618171436002656284) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1130507971215212582) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 999890383049932838) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 1433739) (lf 8634058105779951190060) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 82472499068936) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 104459510874174) (lf 48934106603593) (lf 48934106603593)) (lf 3375413)) (node (node (lf 14429905047) (lf 116561923440716) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 84671790792716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13134550210374361710628) (lf 3391859)) (node (node (lf 4228128799) (lf 1130525561656688652) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 720660605593452570) (lf 112713432342723) (lf 112713432342723)) (lf 1648378493358686254) (lf 12214255627))) (node (node (node (lf 188423) (lf 128653330300956) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 1130507971886301232) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714443) (lf 11140792358) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 5435957257) (lf 112162266251316) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 91268592222216) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029609626) (lf 15570108504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 101165808402568) (lf 1053965472469172310) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576050203) (lf 107761535320076) (lf 34638576050203) (lf 34638576050203)) (lf 128108608643239) (lf 131951864545291)) (node (node (lf 14966579351) (lf 137998775959574) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 855768597501820954) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507124990128) (lf 981896878281670732))) (node (node (node (lf 1155211) (lf 981894675969933352) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 138001460691006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 101166881374256) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 101164197019656) (lf 12550824099) (lf 12550824099)) (lf 1576312102422429726) (lf 3359063)) (node (node (lf 120409073868947) (lf 128658162139236) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 87970862596116) (lf 12684992669) (lf 12684992669)) (lf 128108608659657) (lf 16106455051)) (node (node (lf 11208532131) (lf 16845586458) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 855771896036704288) (lf 128106595131529) (lf 128106595131529)) (lf 1728691) (lf 131956025802763))))) (node (node (node (node (node (lf 286725) (lf 16107962379) (lf 286725) (lf 286725)) (node (lf 1017911383462019235) (lf 1130534358689366042) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15570903176) (lf 127554087092256) (lf 15570903176) (lf 15570903176)) (lf 7986667575)) (node (node (lf 42334217805837) (lf 1026932871938015272) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 16845979722) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 855780692129726512) (lf 14698569923) (lf 14698569923)) (lf 3522845)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869908) (lf 104462731952136) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1008928926708973726) (lf 3490139)) (node (node (lf 8043618172539877081226) (lf 1130480481410842632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 6494001592850987663380) (lf 105015911309487) (lf 105015911309487)) (lf 132506789388489) (lf 810742494416699403))) (node (node (node (lf 1204363) (lf 774704900767809564) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 1130507971080994852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058124478226456714) (lf 828752497295687716) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056429)) (node (node (lf 253963) (lf 1008905284120641580) (lf 253963) (lf 253963)) (node (lf 1062952877965025444) (lf 5903588682303826657288) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120960574849172) (lf 127555697705016) (lf 120960574849172) (lf 120960574849172)) (lf 3260715)) (node (node (lf 14295670933) (lf 125356808634426) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 6051198665889813790732) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 3457383)) (node (node (lf 103914654638221) (lf 1130485979237498892) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 101165136543766) (lf 14161584323) (lf 14161584323)) (lf 15906726093) (lf 131953475354635))) (node (node (node (lf 10000343173) (lf 1008922875233206300) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1130534359494672422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 8560081975002093977638) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3211529)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 87970057289736) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 127556503011396) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522869)) (node (node (lf 10805764233) (lf 126457528238156) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 7010483400919983849484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130307766132901) (lf 3416479)) (node (node (lf 4228112407) (lf 137998641741844) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 738675004102967322) (lf 125908377182403) (lf 125908377182403)) (lf 131407411994799) (lf 123157785034759))) (node (node (node (lf 1122313) (lf 900818886352863272) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 1130525564072607792) (lf 31339370061833) (lf 31339370061833)) (node (lf 12396576851988690042896) (lf 828759092217905194) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195157)) (node (node (lf 10805715085) (lf 1035951071677956148) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011216) (lf 792708304429465608) (lf 131953275011216) (lf 131953275011216)) (lf 14832853197) (lf 3440973)) (node (node (lf 50031738740763) (lf 15034171482) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1044912086343876620) (lf 103916399648923) (lf 103916399648923)) (lf 1071984270166999206) (lf 98959536488459)) (node (node (lf 1297054836638056464) (lf 1130514567211335702) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1646665) (lf 1044919782925271066) (lf 1646665) (lf 1646665)) (lf 679987) (lf 981901276059746388)))) (node (node (node (node (lf 286739) (lf 1053967664244621323) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1130500274231050272) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 6789149506826970382372) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975)) (node (node (lf 81000834017453136398098442) (lf 14227767336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 16846274670) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 46734814781461) (lf 11811881008) (lf 46734814781461) (lf 46734814781461)) (lf 3277089)) (node (node (lf 10182836931262867980292) (lf 125356540198966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447589) (lf 882780299661443080) (lf 103916265447589) (lf 103916265447589)) (lf 15101313244) (lf 3277151)) (node (node (lf 15944730714125) (lf 1130491476527284232) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192414) (lf 8560081965106489327636) (lf 105015844192414) (lf 105015844192414)) (lf 1925227) (lf 918828891312324652))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 137999715860516) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 11006509092) (lf 44535388921925) (lf 44535388921925)) (lf 1941693)) (node (node (lf 81605370723245044590002182) (lf 7527109346167288709164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 5682263782215928414216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315822162) (lf 882809985938522174) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3457325)) (node (node (lf 1237015) (lf 16107651130) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 666609716570521612) (lf 105015777091751) (lf 105015777091751)) (lf 15772442819) (lf 3506539)) (node (node (lf 8117414157133615939732) (lf 1130494775330652172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064244931) (lf 107762206408726) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 16175177901) (lf 981884783653765174))) (node (node (node (lf 11074117765) (lf 1026943870812586012) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 2056234) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 828753596807315494) (lf 5436465227) (lf 5436465227)) (lf 3326217)) (node (node (lf 1187857) (lf 6863008549512073887796) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 6789140484234552836104) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 1044942872669519940) (lf 121510733439179) (lf 121510733439179)) (lf 3359035)) (node (node (lf 12416458901) (lf 119860995244116) (lf 12416458901) (lf 12416458901)) (node (lf 3825655849) (lf 738667307521572876) (lf 3825655849) (lf 3825655849)) (lf 1062977070778040484) (lf 85771235426332)) (node (node (lf 10805829783) (lf 1130514567077117972) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 8191102050933888303130) (lf 117111478853765) (lf 117111478853765)) (lf 1080995317645164718) (lf 131953878720570))) (node (node (node (lf 79791760605864921497911300) (lf 900819985864507432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 1130514569493037112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1513254010118275088) (lf 104459510726698) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3227927)) (node (node (lf 11879587985) (lf 128654940913716) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 6789194527430081380360) (lf 12282405043) (lf 12282405043)) (lf 15101304989) (lf 3211601)) (node (node (lf 85232590957989897410068490) (lf 128657491050586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126003273486450842) (lf 7010456383720266088468) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1908841) (lf 116557292929064)) (node (node (lf 15100813469) (lf 1130491477735243802) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 909815090625462304) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 131955623100427)))) (node (node (node (node (lf 1138821) (lf 131956831477862) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 1130514567882424352) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 909817289648717860) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2015464)) (node (node (lf 112711552966797) (lf 14630469672) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1130534361910591562) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531270608053633044) (lf 1044931877553176624) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943)) (node (node (lf 12147925139) (lf 109963645616186) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571348) (lf 9127526408) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101296800) (lf 3375461)) (node (node (lf 1279038238836817932) (lf 1130500272620437512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228325425) (lf 9932832788) (lf 4228325425) (lf 4228325425)) (lf 131407411962059) (lf 131952938418187))) (node (node (node (lf 1409359877) (lf 1008906382558543900) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 137999849701414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 828753594659717158) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3195139)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 81372987424776) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 122058542137406) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244337)) (node (node (lf 10671546515) (lf 125357748158536) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 6051225687487578062860) (lf 105015642841255) (lf 105015642841255)) (lf 57731139018789) (lf 3342703)) (node (node (lf 1302559) (lf 16845471756) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 127553416003606) (lf 55530505183301) (lf 55530505183301)) (lf 1957999) (lf 131953610252342))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 138004279394346) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449731147) (lf 8191210143922015158310) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 5435957261) (lf 1008908583192444980) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 747672307753074696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410684874907) (lf 720976) (lf 120410684874907) (lf 120410684874907)) (lf 3506491)) (node (node (lf 87970997764232) (lf 126458065109076) (lf 87970997764232) (lf 87970997764232)) (node (lf 1515703) (lf 792710505600253964) (lf 1515703) (lf 1515703)) (lf 1892455) (lf 1026906486276390940)) (node (node (lf 12819095707) (lf 1130491477466808342) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 96767358402586) (lf 125907840311429) (lf 125907840311429)) (lf 132507057856689) (lf 918844280247222279))) (node (node (node (lf 221195) (lf 12482723880) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 16845881406) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 5906235434) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 1812127763) (lf 8633913996089433210934) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8560081958509419560968) (lf 12550856883) (lf 12550856883)) (lf 8265136760400524181660) (lf 3424597)) (node (node (lf 120409073885339) (lf 15705309290) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 6051252713483388846100) (lf 12685107357) (lf 12685107357)) (lf 57731139051561) (lf 126453166161960)) (node (node (lf 2617548835) (lf 1130500273828397082) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 101165807632416) (lf 48933703852041) (lf 48933703852041)) (lf 2056371) (lf 14362001419)))) (node (node (node (node (lf 1138823) (lf 15704612970) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 1130531060557086752) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 792723700276658212) (lf 129207314800843) (lf 129207314800843)) (lf 1900728)) (node (node (lf 7527046286980976582794) (lf 15301640232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 1130531064717836382) (lf 130304007577741) (lf 130304007577741)) (node (lf 120960574963908) (lf 8191210153817619808312) (lf 120960574963908) (lf 120960574963908)) (lf 3457321)) (node (node (lf 12147990677) (lf 117660227125306) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 74772696924168) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 3506533)) (node (node (lf 86322065875085) (lf 1130514566271811592) (lf 86322065875085) (lf 86322065875085)) (node (lf 516129) (lf 87970996813846) (lf 516129) (lf 516129)) (lf 1126029664987136202) (lf 918833285130780683))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 16845684774) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 6789194543922755797030) (lf 121509793849485) (lf 121509793849485)) (lf 3285391)) (node (node (lf 1695883) (lf 119858310889516) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 675614716802023432) (lf 7449468971) (lf 7449468971)) (node (lf 189121973354568) (lf 1044939574134571070) (lf 189121973354568) (lf 189121973354568)) (lf 3391797)) (node (node (lf 7896026205551422750854) (lf 119860458373196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 693631313797922828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 6375612447) (lf 1130534357749841932) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 7010483408616565243930) (lf 117111478853827) (lf 117111478853827)) (lf 132507192090855) (lf 12214951990))) (node (node (node (lf 319495) (lf 16107405340) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 16845766704) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 127554489745446) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 3288604689) (lf 116560312827956) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 7453232278088559411208) (lf 131953275027628) (lf 131953275027628)) (node (lf 9224362949183415074970) (lf 127558247841886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 101165808386184) (lf 15034138710) (lf 101165808386184) (lf 101165808386184)) (node (lf 1414164371814629418) (lf 9395896332) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407277777063) (lf 10469212171)) (node (node (lf 14966841503) (lf 1130500273559961622) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 111061009776666) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507124957360) (lf 1026932871938015243))) (node (node (node (lf 1269899) (lf 1026930672914726952) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1130525565012131902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 7453313364872084783152) (lf 14295916691) (lf 14295916691)) (lf 3375389)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 7453313342881852227592) (lf 12550824083) (lf 12550824083)) (lf 1576312102153994270) (lf 3178841)) (node (node (lf 6862900449933387776138) (lf 16107995236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 851282596235411612) (lf 720657309608706068) (lf 851282596235411612) (lf 851282596235411612)) (lf 16175145191) (lf 16107266088)) (node (node (lf 12013838499) (lf 1130514567479771162) (lf 12013838499) (lf 12013838499)) (node (lf 15570903236) (lf 107762877497376) (lf 15570903236) (lf 15570903236)) (lf 1126035161941164210) (lf 14630469643))))) (node (node (node (node (node (lf 286727) (lf 1835015) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1130493677161185312) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 130852622024736) (lf 127556839309448) (lf 127556839309448)) (lf 2023655)) (node (node (lf 80999653353768227677749252) (lf 13690830888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 2056272) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 107763951239216) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 1008926175512969270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 855758701897170952) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708908190) (lf 3539291)) (node (node (lf 1286173) (lf 1130484879457419272) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 8560036929110215540756) (lf 105015911309471) (lf 105015911309471)) (lf 15638241481) (lf 837764092583575563))) (node (node (node (lf 1335435) (lf 123155771621404) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 16845668388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 104464611000356) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056413)) (node (node (lf 385035) (lf 1080962878158569516) (lf 385035) (lf 385035)) (node (lf 1062946280693858444) (lf 76974940848136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 130854232637496) (lf 1761367) (lf 1761367)) (lf 3309867)) (node (node (lf 99516339626117) (lf 126456320278586) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 666609713483513868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15772475619) (lf 3359083)) (node (node (lf 121506840682637) (lf 1130488178260787212) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 104463671476246) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 12080021515))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 138000520839210) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 8781442903887011250214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227913)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 720650713075810312) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 130855037943876) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)) (node (node (lf 12416458903) (lf 128656551526476) (lf 12416458903) (lf 12416458903)) (node (lf 1515577) (lf 87970325725196) (lf 1515577) (lf 1515577)) (lf 128108474179749) (lf 3383707)) (node (node (lf 6375596055) (lf 1130500273425743892) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 747682203357724698) (lf 117111747322053) (lf 117111747322053)) (lf 1080995317913796814) (lf 1026922976333217803))) (node (node (node (lf 40134926016521) (lf 123157382332456) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 1130534360165761072) (lf 57728186064937) (lf 57728186064937)) (node (lf 12396576851988690042896) (lf 855780690384781354) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227925)) (node (node (lf 11879456909) (lf 15033860148) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 828737101985300488) (lf 3691421747) (lf 3691421747)) (lf 14832853149) (lf 3490125)) (node (node (lf 85231410240267290920763402) (lf 125358956118106) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 82473304375316) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1108013067185963174) (lf 100064886702120)) (node (node (lf 10805829789) (lf 137998776270870) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 90170691190816) (lf 48933703852101) (lf 48933703852101)) (lf 1666396739890462770) (lf 123159530078219)))) (node (node (node (node (lf 548899) (lf 131956697260132) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1130504672277626912) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 91270471270436) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943)) (node (node (lf 81000834017453136196747268) (lf 123159664312360) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 138002265931850) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972254741) (lf 127555160834096) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 10182981046450943836164) (lf 126456051843126) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973625493) (lf 8560172030501967134728) (lf 101716973625493) (lf 101716973625493)) (lf 123709958095008) (lf 3318163)) (node (node (lf 18143888187405) (lf 1130493675550572552) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 855765298966937620) (lf 105015844126878) (lf 105015844126878)) (lf 61030076604459) (lf 123156845395979))) (node (node (node (lf 1597603) (lf 1008905283046899740) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1130525563267301412) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 11006574628) (lf 44535388921869) (lf 44535388921869)) (lf 1810621)) (node (node (lf 1187979) (lf 8043618180232095678508) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 5903624711100845686792) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 882809986475393086) (lf 135804653068439) (lf 135804653068439)) (lf 3506477)) (node (node (lf 10256632915856606773254) (lf 117661166649416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 6124994649384040972300) (lf 135802505339063) (lf 135802505339063)) (lf 15772442787) (lf 3539307)) (node (node (lf 8117414157133615939724) (lf 137998104870924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 10066984982) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 123157516566539))) (node (node (node (lf 13221601413) (lf 1035951070067343388) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 138002265882666) (lf 31339370061863) (lf 31339370061863)) (node (lf 6376005711) (lf 8781478932684030279718) (lf 6376005711) (lf 6376005711)) (lf 3178765)) (node (node (lf 1140957193) (lf 8043600170231632674868) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 90169080578056) (lf 16040583343) (lf 16040583343)) (node (lf 121510733373595) (lf 13556645962) (lf 121510733373595) (lf 121510733373595)) (lf 3391803)) (node (node (lf 12416360585) (lf 1035951073825439828) (lf 12416360585) (lf 12416360585)) (node (lf 3825639465) (lf 90169349013516) (lf 3825639465) (lf 3825639465)) (lf 1044961022799544484) (lf 774704907143184412)) (node (node (lf 12819112095) (lf 137998642053140) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 882790193923702810) (lf 125907571875973) (lf 125907571875973)) (lf 1076488969238724782) (lf 12483354682))) (node (node (node (lf 9740205152083120300038) (lf 918834384642424872) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 89464347826477860678582308) (lf 1130525564609478712) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1728595) (lf 15570108458) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 1204243) (lf 16107601972) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 96766150443016) (lf 12550840499) (lf 12550840499)) (lf 14832804045) (lf 3244369)) (node (node (lf 120407194837147) (lf 16107913306) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078618) (lf 84672327663636) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 57731273498697) (lf 119855827861544)) (node (node (lf 15100813457) (lf 1130493676758532122) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 96767761055776) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 14228185172)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 137999447359520) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 6789194542823244169252) (lf 120410416455883) (lf 120410416455883)) (lf 16510681272)) (node (node (lf 6346382602072256233604) (lf 125359358771240) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 138003608223824) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522401300) (lf 104465953177656) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260711)) (node (node (lf 14295408787) (lf 8043699252721969889338) (lf 14295408787) (lf 14295408787)) (node (lf 828761849185206420) (lf 122054918258696) (lf 828761849185206420) (lf 828761849185206420)) (lf 1859683) (lf 3391845)) (node (node (lf 88521223397525) (lf 1130504670667014152) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228325409) (lf 127553281785876) (lf 4228325409) (lf 4228325409)) (lf 9224444023324234498250) (lf 131952939196460))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1130500274633703462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 855775192826593318) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3219847)) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8559955857719852957704) (lf 7449485359) (lf 7449485359)) (node (lf 135254360342678) (lf 127556100358206) (lf 135254360342678) (lf 135254360342678)) (lf 3309873)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 693631311247785996) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339076) (lf 3482023)) (node (node (lf 2214846491) (lf 1130514566540247052) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 130851950936086) (lf 55531042054213) (lf 55531042054213)) (lf 61030076833871) (lf 131953609588747))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 138004682096682) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449862223) (lf 8781505954281794551846) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 6494001586253917896712) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956933029675210) (lf 15570108496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277119)) (node (node (lf 101165808402580) (lf 16107864148) (lf 101165808402580) (lf 101165808402580)) (node (lf 1515701) (lf 7010591487311040937996) (lf 1515701) (lf 1515701)) (lf 61029942616103) (lf 1035913685531148316)) (node (node (lf 14966579355) (lf 1130493676490096662) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 7010591495007622332442) (lf 125908377182341) (lf 125908377182341)) (lf 132507124990184) (lf 131954817695751))) (node (node (node (lf 352267) (lf 918844280247222312) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 1130514569895690302) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 127550328799274) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 10134659219) (lf 1080966177364590646) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8781442887394336833544) (lf 12282388643) (lf 12282388643)) (lf 1826911) (lf 3490133)) (node (node (lf 120407194820755) (lf 1966304) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058221) (lf 720657307058569236) (lf 12685058221) (lf 12685058221)) (lf 132506789404901) (lf 128651921014824)) (node (node (lf 2885984291) (lf 1130504671874973722) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 828750298272432160) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 123159932780555)))) (node (node (node (node (lf 1204359) (lf 1966215) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1130534359092019232) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 8560081973902582349860) (lf 129207314768067) (lf 129207314768067)) (lf 2056427)) (node (node (lf 7527046286980775231620) (lf 15435874344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 1130534363252768862) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960574963860) (lf 107764488110136) (lf 120960574963860) (lf 120960574963860)) (lf 3162411)) (node (node (lf 14295474325) (lf 1008926175781404730) (lf 14295474325) (lf 14295474325)) (node (lf 34638441930791) (lf 1044909887320621064) (lf 34638441930791) (lf 34638441930791)) (lf 15504023779) (lf 3539301)) (node (node (lf 121506572230805) (lf 137997836746760) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825606689) (lf 91269531746326) (lf 3825606689) (lf 3825606689)) (lf 1126030764498763978) (lf 1026919677798285323))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1130514568285077542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 96768163708966) (lf 121509793800333) (lf 121509793800333)) (lf 3318163)) (node (node (lf 1302663) (lf 1026943871886327852) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 5903651732698609958920) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1071961172301512766) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 10805764245) (lf 1053965471798083660) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925142) (lf 693631314334793740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603338648727093284) (lf 3449251)) (node (node (lf 2080595991) (lf 1130488178797658132) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 87971265249306) (lf 125907571876035) (lf 125907571876035)) (lf 132507192090831) (lf 954865384644313146))) (node (node (node (lf 1122439) (lf 123156845396008) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 1130514568956166192) (lf 57727649128485) (lf 57727649128485)) (node (lf 130856783569098) (lf 91265371340838) (lf 130856783569098) (lf 130856783569098)) (lf 3293455)) (node (node (lf 5436088337) (lf 1008926175378751540) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328720) (lf 747672310840082440) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956382669815962) (lf 130857453863016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 9395961868) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526567) (lf 10470121500)) (node (node (lf 8191210140627843104918) (lf 1130504671606538262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 10335420442) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506990739632) (lf 1053954470104891403))) (node (node (node (lf 1663115) (lf 1053952271081603112) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1130531062570352702) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 828759094365454384) (lf 14698602707) (lf 14698602707)) (lf 3440925)) (node (node (lf 10403111059) (lf 1008922876978036790) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 828737104132898824) (lf 1482805) (lf 1482805)) (lf 123710025195735) (lf 3277145)) (node (node (lf 8043492070650799079562) (lf 128658296356966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 720657310145576980) (lf 1564735) (lf 1564735)) (lf 132506789404873) (lf 1105960)) (node (node (lf 15235063971) (lf 137999044706330) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 10738073632) (lf 13490487432) (lf 13490487432)) (lf 2023543) (lf 14630871130))))))
set_option maxRecDepth 524288 in
private def p22623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188c4d88d75071920ae07a863c8c6f18e4336812e8c67016c097438d857a01dc1658623141a0e2c1c780d1066e06d40ee81d513ba29944e989f4865b364416580630c52189c31186210c3e0cb46bb8393047a02e406381b503ba075401781f303f606bc214838d0c6628344fa89b11446291c5328a5f03161304144882a8c67016c13b8633140e18dc14282871355281e15b8a15136e27f454980dd13a7062c22b8a588c6718a431381af0c4226bc51089f31416293c529828b03161304415438d83b202e44e989da82270b2c031811303f60e3454686231b3606d40ee81d903aa073c1c5831d0c6527de31f80ac8c7b18f405649c38e7a19b2319c633132f284c1cf8a6a9177286c1cf8a6e8d6f0adc4ef8a0f13ee016c07a80dd025e351c31fc66d0e7a196a31ec63d0cb918ce13b8a0d13ea291c4ee8a65057a016c07a8457025e19b431c865b1abe02b21ddc63f0d6d09de03a807713e5044e165862302260e3a0d1c07b0346356213ac7410cd1044e13b86290c4a0b2c03d82a500c62a3431385f50be202cc0da81dd03b207540e788bb00ee0af44e18633047a0cb41898997008601c404d8097030e06b4089803107761544503828504ea357c5064a07918a275e10688a884eb0a1450689dd14ca115c13a49c39446275c4f78a07145e037422b8a5900f6061c0c480970096270a319ca8d00f622ec15e8077039e07640ee81b5016618a431282a50c6628344ee8a6508ae1acc4ca8043012e061c52c8d5f81be298252cc05b1ae51ace02d803701ae01a40568d5f0c8518ce54682cb04ee22ec0e781d903ba06d40318285071a18cc06e80e1142d18ce50982bd00ee296435986330cae0e7c6a3c9df14de016c22b80ac94b30af416a48bb839e07540ec81dd036a188c52389f313b6294c50582b700ea03d402d845701ba02b432d86390cda367c1c544118596018c1c6c32d047909de314862500f60a9454686270c42187c00c802b005e35ac1c68d9b0166031c0da81dd039e026c04b8429035a10ac0c3827703b2351a13bc02b1ad607cc3148625054a01dc15e8da700b6104445d89f514ca297c07a84570982163c20a827702d122ee12e825b050a18dc536814f133918de15e80770c42187c22a858f117609f435086370cb202b406e89ed0982286a208ca2313de281c5178a2901ea03742084997932e26541308a58932f097412d89969b4f18a431282cb054a188c4e98393065a0cdc4ef89dd04b6275a4e9c02b1ad600bc310861f018e07740ec842913ba275c4e989e513d20a142c784c11175351e6d389da871b00643148625059601ec1528a8d0c460e3419b88631b5636a44ed8daf013610ac6a38dac9b5f188c059838e9b5b01ec01786210c3e10a40158d6b059627cc0df801900c6025c065818703ba073c6d34dab8c3e22826d4c62304f221d26d3ca0b148e27cc5298a4f01ba0adc03a80f50823115c26084109b4b188c196838a9abb357450f463d8c7a19bc0974da38566017431180ad0cb618e41c58695063a08ca6d0c31d0715367e18e812e9b3b05044e84d9b8c4635fa6ccc1bf025d365e0cc8d7c9b2b00d40344d938e8619da6c8c6291b1f18941544d8d8c46353a6c5ca951b13113454d46e181920e3a33dc7430cb110460b486770cf618dc31e86590dc202b400484109b0f073c6c2c6231b070b1c1c742778cf61cc4370427580b601dc311861f1ae202b413a8277125536060a081ac9aff0b2c1c74d7d8c4618846bdc07d0301356e6ad818b00f626f26bcc0b305b535de3118d75839e0e3a6b9c0ad1ae3195c3198d6f8d0e07926b6c623071d35ae0ea8d4c9ad319bc39886969acf04bc03486690e82190a6b2c7430cc935863a387388e9f062c3a7422d8c4618846b04225844a00641164d6383f208ca6b0c0ff0309357e3a086569abb037c54d4d5b830e06240c589d1137a356602580969aaf188c6aac0b3016a0e4a6a9c063059635460fd823c9a9f02cc05a838e9a9b188c3108d4b80fa06121c6c62307170e34062838a9a93188c30f82cf0b9e351e063838e9a8b0f1c277849c9a5f34bc36642038402080c2fe4d438b0218526a0c10902a91af63a286bc9a7f0bb418a4d3d9a2200c269dc375023a34e2363c7470d8d34e61778d3786ae0c5269ac5890bad34ce23b8d3189e2047c24f4d2f8e8e1aea696c2ef024a0c5237ac73f0de91c0638087470cf934ae38287130da934a63a387009a4f15f430a46fb81da0b6a379c5890c2912b625686f30e8e1bea1b5c62306d5349633f86bf8e7e1afa691c5d30c29348625d8d1f88e2124268ec1fd1a31346e58a8b1916251a4616a86910e821aca1b6c62306e60db268cc62306d9345e05980b70a0d2c661f98b189a2b1cc43374d1386e20bbc1894d1183fa07fc2fe4d0f8bae177c1648d0d88ba032a685c4eb08893426303861a9a0f113423447098e821c22682c4eb0891340e06281f09a03187c311892a99ff162c67ec6070c3133ee02f80eb00e133e602f83fb00e133de07682e28973045410a8030896712e42f684b28a0b267426089a08a071414063850299eb088410c803099e713cc1bd863099e313cc31847178e8a1c5a677c4eb0c6133b62fd85ed03a6075419f4ceb820a05fa674c5f70bda159c2b182cd0479339e23d847d00613396175838106b9338e118834d04dd) (ReplayFast.packedGroup 6 0x281c15c89f293df000c0628251049627ba1a0c003036a01641a087310cde367a1a0c6290c4e078400181af030e035c09681b5018a01643248a2900d2094412589ef068203d470f49ef93de27d2514c6970c52189c0f08003035e031c05c86210c3e00e4514842508762a0a514c037000a03145148d6704a235426b3c0d7036a031c06280590c3e281c11b82c10aaa38921a0c6290c4e000c0d781ad018a0164034825104960d045148d519bea297a1a0c04b018e031405c86210c3e10942148a27012a00bc6fa8dcf0682382a001ce2d1c8e354471480029aa301dc5264003949a39446a88e2f03aa06d402c8d670006376409782bb13ed359e7288d511c5e07540da80b900b218843118d67030603bc097866f0e6219747254d67839601947278d6703aa393c72a8187039606d402c80ad0cae394c3a08e4d0d0e0a1c0f28a0c9cab0aec1588a5a9c9f061c0ea81b500b2393c7288e4b1ca7354471781cb036a016432b865b0e821cf4343866d025e03c40f289a91bae2702728c1cb1c65393e0c381cb1c9a0a0c0c04e4d819e07540da8059010e19443a186591c9702b4724c2bb14e9391e0eb8a889aa3075c5448d511c5b38b451e4d519c523542722c2c314ad390e52583211491390653b832114d935466a8831d018e031405f80b90c42187c11e802f08522a126a8c15f1be2354471fc58f1499354618e80c5017e38fc7208d51144d390671781cb03aa06d403c8a751426293415d86b29c7f031405f823d03f62a3471ecdb7144e098c5454db7818e031430f855d0b9d359e06b8db71419358e6b18a0a940f0164503870f0d3208cc00680051acd281e02c864b0ce2281a71dc457151938e62e785cb1c6f174c2b34a1d943a174c50f4e358c422422716c1cb03ae38b411681d50bea17a411783450c4e14444854e3381ae036c50b4e2d9c5a38ba718ca4b018e02cc06280b90c4e1884312861f05c637d42e98a810b1e29dc6dcc4251b7210a2717c22d13c538b619281d514e938ae22980ac9c53113c5434e27857207e403b861f0cba1a5c05682390aaa16dc712c5cf1519388e0dc8d7d0c521884311807d030a03e431381e10366039c07782b903f201dc097866f0e62197434b80ad04721884311807d030a007c22585b701960b245464e2181ea06fc03b835b064a387e0b38e071c3b270c33c4e1b8e1e1a9a70cc5d30b91385e16485ce9c2b28141ad8a569c27174c67b4e118ba60b8a6d3cda70159383e16485d68ccb19940864e0d8c42188c4df812f00fa03bc0c14e0b948e0d6c52d441183f61042704c35b02cd381e07a812e9c0b0d6c13d4dff81da37fa700c6231c01380e0318daa9c0307546c14dff8396353400f802b045a01f42fa85e91b0e0d14162823f019637ec1714dfd80ee09ea6fdc5c30c4a175a0c0c07d0c52189c3108623058a0b6c05980e70302353407c81b29bf30d4c18a4df7858a0b6a367c7450d9d37ce31386211be5256e31385e90c3e17cc4ad46558d4e1c3c32a49ef93de37d6073829905b537ce28a85029be337b41aa86cc9b5b01ec07382991b5937be6c389f49bdb17a430c46418c821bc26f5c2c5047937a6360869d8e6e1a726efc017008606cc0c146cd9bc21b326d5c2c51aa134060f685148d9b1b34680495b895613dc25a850f12b51b366d585f10c4a187c311838b1bd229a46ef82eb06be1b343a386bb06ae23b41818207041a25ec2a68583130537a62f483470c31379e32f80ac93c327e411689e09bcb0ba41824de385d20d7a6f0cd010702377e30f89109bbb0ba41814ddb81f20612116c1d30459375e03e86210c46375a6ecc07d0c42188c0198035136627246ebc0f9033a060a0d1c0e50345199633287430c8937564f9858f13f9265e4cb82d10c4a176c46549978c460b3c4cb838e8a0b14144c54dc18c4a187c22e85df0b95265e6e081cf132d099e53782671539374e0718d809ba303e46b54d59816602e46ac4dcf861e088a6b6c2cf1ad9373650a81b913c934be1748d2e9b9706d450581b7037227cc11689da937f04bc07a80f1137d372606e8a169b8f09f433dc0ad0cf61a8234fc7410d3d37063118355071526ae6e089ab135d37162288a869b4707e46d14dc381b2034c4c24dc185160a1c5104d9580ba09446ca4dbf88a229026dec0e1015934be1818d2f06bd36ee3a386cc9b730e8c2244db781ba03644c64db582a2264a4d5c285135536ce3a186509b630c746b14daf8a7235862f38d610e2936b602680969aeb35d46c046938d2636a63a186a0846b017411a4691947e267411a80d90d21369e32b87410c9d360603d8043012d35d63148627028a36026afc6290c4e010c02281b0944711545424641815a190433049d38cb602b245dc05d14790e3622c850a846b07e411a43418c4617d42f4834107150cb66cb8a0c845b01f4116411382260b2c5468623065a26bc6ba838c8d6f016c31e463981de03d46b589f2871b291c0698073056e0b2c3118a0b07160e3c19b81b503ba07544ed8a5313a627ca196ca8d02260cb4165862300ee0af41c68a2307160e3c18e8337036a07740ea8d5f1176115c35b80d30c720e7c4ea463980b60af403b80ad0cb618e4336805b1b3f04bc07a89fa9abf26a44d289bb134e037402d8d4788ae20aa511c2cb1aed281e0348003025d0e3654681130596)) (q (ReplayFast.packedGroup 6 0x89c31c46b58d2e130435a47458982116c542470d8006188c1c78a4a8d6b000c3118699871e29da34bc37f0006189c31086250c3e293415d869700fe116c21284290b96173c017802300360e8c0658449019a039404980e70bbe15dc1138a2714261ad452e469789822a1231cca75144e2974142899689f70b3c1c74341800635b211bc003071d02ae1ad8a4c8007000c037c0db150d000e00189fb000609dc0da8059015601bc0e681cf03a235446b380ad0cb21d0c33b816993c6293453a80f506b605b2037c169068201bc52c8a4d02d207746a88745000609dc0da8059015a19643a186a10d3101be0b481dd1aa229341a08a7506b601ba0b4c0ab000609dc0da80590c461a5c27d8d5103b22a3415e89db0c7208dc0b486790e7a19b46a34237846e13ec34b8d51151a0af450581d913b61d146d28a49036a01643118187031626bc6d68a21006e098403486430e8219a46a344fb846e1d146b380ab000609dc0da8059015a19643a1867709f636940ec870d02d203d44f1470d830e1d140018277036a284c4f18a6b031626d46d68a9d144d13ee32e87310e1a19643a186a10cee09dc0da8a2902d613ec6acc35b14e913ee32e87310e1a13ea514c1b509f61a6653a835b145113ee27d8a528d2f359c0018277036a016434c8d770de2076436d8d510cc3198405640ab800608dc13b81b5018e031405f80b900b202ac0e781d114ea35446b380ad0cba1cc436b869694470d6c30f862312551ace4f484c113c91a5e526835b0c42187c54484c1150a0e0c214831d144502ae34b80ab0683076c0ee800304ee06d450983410d6535467248a4c8d67278c5268a7501ea3822055c1630d6602ac0378a599b8a2a32037c1870e8a000c11b827700b236dc5458a13149a2a1c1fb818b145226d43518dad0e7a38f403746b38d2e076c0ee86b314b22a065188a8094b3058c3a2800304ee06d402c80ad0cb21d0c3508a4d1453061c50981890316272c4da8dad1ab228a451346b3830e1d14001823704ee06d450989e3149a29d40c582bb136a36b471e86b3144d1a5e6a88a4d0d2e35dc54682bd1ace000c13b81b5142629644f14d5182c635426bbc2370006077c6d28d6700b236dc34c8a8b14d61bbc543826b0e7a0fdc037c64700dd359e7148a888d2f1a5c5264d6386b6354631386230a1e248a34cc2371b6e2a2c34c8a869503292c15e8a809a8f36847034a9d84c21aca514c1f71451295605980c505b528166f88dd5140928c615d8e44944b0c7411e47458e8a2972495c58f1255288e017823c8e8b08dc06380c50c4a187c51187450b95288e11b8113073629d2501ca231b151ad602c803704ba01a4323873d0d6a0b541cc8285149527be32b80ac8e8b36dc2ef473b9caa0ad4525469987ee11aa22bc35b123d0b0622b82c1058628ea22bca45057e2a0211bc00313f6293422b8237039a1a5e313851103b2188c53a835b124508de11b89e288af08dc0ed89e28473031c30f80c50b96173c2f885e91c6d08de11b8003018a08e434b845713f235dc4f6469783a20774508445780ea08e451e8237036a02cc06280590c461a5c34c82510496096422b8d7707162834505831d05c638cc15c8d471439115e0da80b3018a01644f78a5b144a29fc16d82e31bea174c7188283149626cc54082b9019e115c6e3469984721a6453a46a58e8a1cec2f34699947a08dc06286231aee0e2c18e86990572282a34cc059036a358c34c870f0ce2381a34bca7d1aee286a11cca3d046e04b400185f50bd20dfc19283450472280c34b887300ea0afc0da80b3018a0164128824b04b229945178a9d05b60b8c6fa85d30506294c4dd8a9f152e07e41ad80cf08a219ec13d469780ea0c9415f81b50166031402c81d11c0e19bc39886970d4a358c1288a0d14160b6c0fc835b14530a0c13d4a03940207444f64239864a08e41bf812d000613dc0ef8e351406058c0f388369407188c47c496d8c42188c71a8381124108e600189fa846f188c11b831d071625b411c49ef83f2292a4b6c32514e908e63118237063a0e2c51d838104710d0633b87430d12079211cc1e10c4e188c28a8922846f0d0451e80d7000606d406380b3018a02e431386210c4a187c4f78239046e27d46f889f30572281c12c82e31406174c5028db91ba908de0da8239046e297211cc0d704a20acc503423780b206d4703866f0e621a5c33487410c86193c4f780d7018e031430f8a290472281c11b80688473035c05980c500b2096416d82e3050625b411c82c114ae174c52a496d80ea00144d7818b010d08e632e8075036a02b434b80c7018a188430f8623047215542e78a570b6e25b4495816310b528a602c81b51c0e19bc39886a500ea035c06380b3018a07e415c82db0506389c13e49ef81ae06d405980c500b227bc03a8e070cd219bc3a087310c86197434b86a514520944125825914ba0b6c1718df50506288451881f90572174c13e80ad047216dc519434183c2000c3148627035e28f44f780750c52189c0f08003035e01640da89ef1c0e19a43a086430cde1cc434b8a2904960944336873d0cf203d40c3834102d2059c2608d5114ca07747054d51818a37d45178a2103ba38845124a2981ae06d406380c500b2187c5038069057208de1608005046e15542e78a5693df035c00181b513de) (q (ReplayFast.packedGroup 6 0x324225845d00de0d043ed822d030a00ac07780f9084a297454289e3139601e405686570cb61d0439e86430cda36540978a251479109672a873b148d103e53a840f0006189c31086250c3e18dc50382c513d2269c03f842508521f3c2364a078c6e00e400186210c3e188c503807f085227ec0168184940f103c16080391be21f6c5468d83045a293c4ed81c50c42188c03e8003030a03bc11680391be2016403c84550b1e28d44ed8325025e19bc398865d015a035c0678a0b1b2e26ba500c3251c4527a631486270c42188c4f449a78072281231bc637150d18f62c78a508c6f112c06180bd081e00e400180590c42188c06d89a7068218f451887db045a061401580ef149a278c03b80ad1bd6196c18e86368c7b00e44d38341081e0b0431e49a7807237c450384591b06293231ec0db089602f400180590c42188c3ed822d030a03bc5268a3d13c601dc192863c8fb700e44fd46358b1e276a207ca75059200e400186290c4e18843118635140218d420780390fb60e6c30f82c90b9600e4001846d13f603b416c81808fb7189c310862500fa01ec03f89a7088a1f6c4fe4635807211741a0844b018602f4037800300b218843118a4d13f601dc15d822d030a02b44f180ef0cb61cf4336812f0c6a0c9451e440f881e29d2500c9ff13d301f46be8185003e03e44f480ca881f01bc2078039000618a431386210c4628044fd807d1afa061423680f913d12806037839b081f00e422e83410896030c05e8a4d057601dc02c80ad0cb61cf4336840f0c6b00e400180590c42188c4fd822d030a278c01580ef025e0c746f5440f949a01dc15d803908ba0d042258059015a19643a1863508b602f403b80391be2000c02c86210c4627ec51e8a85030a07e420780ef01f2004401a89ca93d3039c07681b2868307140e489e9045a2802089c35b064a23ca01cca83068200e40898a9c86830d0401c42378896188422682370a0e28a45424d878c42188c4904d8588ba2a5a6c1c58f15091f6e21787da9aef13dc6a34d6d838229d20e1c1c1038629f26a3c62703c214446a34d5194220aec5054d478c422592541c0030c46360c01c492186b62482535c07f084908de2278a8881570b64065403994ea00e4310862301562482033c2bf146900e63108067000608dc285803914d6351c6a881131505354611b80670c42000c28386271506361c28a4d47800617a431185f3059a29d41c98337096d29ae0018a6b1506361454ec6250bb628f452e825111452a0e01c8a748c7f02b431f813094d700e41a08a748e67189430f873294b3188430f8a2780fe10a211bc03914ea188c0648236807301bc01c46478b1e23d2236c063058a032a01cc0670006188451384590a0e29ac01c8a29150e189430f84510e662a3201cc07f0c42187c033845908520e8c5418425085628f452c839b14ba2a1c128803900b20fac03686470e7a1bbc2364a6b8c42019c513845900fe187c21483a3084a10ac52682bb038201d402c80ad0cae1d043758a83150e0fac2324a2980fe188430f84290746008c2128625058a032c0738d04944f2a1434c8a4d144e288c5424a27949a0aec03a81c100b202b432b87410dd6019c5038a8d1452289c5424a298c3e0b342e78a290aba3702514c2c50c3e2a1c2e585d308d60fdc5454a27949a0aec03a81c100b202b432c87430d42195c3a086eb06b628f40fc82810816341c5434a0788ba2a324dac0b701920b6a399c2cd0b96173c2ae85de8daf09441928a068d3311345434697856a0afc51b45bb88ba0e6e2f885e90c3e0b2471c406780ce2a22049c0031b09019e526809307361a5c03385bb022629d22ddc093149a0e6c34b8067058a26d2033c1c300ea0d6c03382c50d31019e2dd80d901b6298436b80db019e01fc03189b90c3e188403286230aaa08fc43a802f00ce109c48a843b07fd1b5e06685f10bd2188c493856310ea019c48a857f05c516ee15d85ba8d33188c31286988b7738ec02c80ad0cbe1c3c399865d0e621b5c0318a8d07060c742dd855504851c3605b82e28d2f29341cd80930e1a1a5c51380d901b629e41638a60944f024c1cd8a4d0e1a1a5c71d81c300ea29d41638a268d2f01fc310861f019210a41d1842508560abc71d81c300ea01641ad869700de02b234bc2af0bd217c42b581c30c46197439886d70706249c34b887504622902513ca75147a1d1452e470d8e1a26d60018623071e29d2386c093149a070c03a835b057601bc71d8059015a197439886d70e1a0e0a3e7c3a301ce1122386c6230bd217c42b589270c4628f411888748737024c2608e3b038601d402c8a8f01b60e6c15780ad0cba1cc436b8a4f0e1a29dc16582c7147e297c3a2c2511b451c36312862306b61c3416286988e1b13043868a94873713043a2839b149d1a662ed892c8737000c31186990c460d6c1ce87d30f9e285406580ed07351d16049845e8e1b0d6c0e182bd0706130451f839d064a0c7c50a86b3028e29b2049c09315111ad606c80cf1361024e04982cf14ea024c16482af019202ec26086210c3e0e6c212842908560e8c5438697838601d402c80db089e02b4541865707d61d0431cc6eb08cd0e6e1cd8a5e81271a5c00186270c42189430f870d0e8a172c2e786b500fe1094214802f0046006c1d180cb0892024c07385df0aee) (ReplayFast.packedGroup 6 0x5ac45d863706b62a1c47986590e861a840d781f90e7506be140858f0732287a0b5ca471446299a089c0390bea17a40b58113147e293c45781cd068a191c4f241138c3e05ac06380c50b96173c05980bf007217d42f48625035e07340e88345047213ec495811289f7074452984c112d908e601c88390472044a0d7c61f02d6031c06285cb0b9e02cc05f80390c4a06bc495839a835f17d42f4816b017e02cc063861f018a173c2e581af03b613ea0d7c0390c4a0e6c0d7892b8086177c490c57f00e105ae01c800302d6267452f88af02a2245e1ca8a6c915f297c1cc8a149073294c26088391077000c6da41af8c52189c31282a9035e1f6c1ad883b115e130447ac399143522be3108623115e0e6414389a8907718843118a0d136229940c584c110750e6e0018995073226320b5c0390bd20e6c456816b007223c651b8399141105ae01c839b11e205aa479c44d1b7923c62f488ad82a21862370c0f302cd08e631486270c42189431182a9088a08e41ad88ad0dc2298454b8287098222ba456c9bb0982054441cc5f50bd20cf44b646e18c42188c21788ad122e0a1c2608a64847318844d78a5314a21304217893c82d700e41cd86970c4e1884370823901c601740e080750fb60d6c0fc88f10cb21d0c33b86a104f60a0c6c08839030e05ac0b380f50d6523c64208a61142e2a5c06e8e2a9083113405680e101be283241cc0e31ae91b8631480390c4e18843128445035e08e437044fb868a13ea370c6270c42188c28887db06b61b84419c4c1123d1f6e52386378732282a1cdc697038201d40018991133e264c4ca805d01c211341ad81f9015a19643a186770d4209ec1418287050a26144c7807b009a0e6c0d180e5130e025c079818702cd0e6e1ad86270c4216ec11cc45d0c6d00e601c839b047228123a2ca7914ee18a431386250c3e26cc22281af085e062c4204505800614146c38992885313042144647864a188c1ad88f889f718a431386250c4611140d7874506b613ec3ed83251482282432389ac8fb7188c4ea89e70c8e26923a2ca51141628d44d789db085e062c19288328dc3188c4dd8a1b152e191e0c5842f107116ee3138511000618843118505123d13ee310861f0c4623d4479840b11e10e6e1cd8a74835b053c0d6439b950a00e4063839b0bd217d427d8345151a16ec3a28a23146916ee30f8623149a0d6c32344fb8072031c1cd81cd03b613ec52644579b4e022a01cc03908ae35b4502445788ae27e42dd834088af16ec0e1403994ea2a145268457140a17d42f48039068a0d6c3708745148a1f3e2c78de08e8b0c944f1473b94462912370c61f0c4623d434ac58f1519115e4fd803908ad1a461ad87d288af17d42f4834514ea16ec4b68457150919964ec831f13bd115e2608a88822717d42f483450006188431189911312266428281128073293401c8a0508ae1992214c62708511996207814514ea2a14313862109f618de28a850689f70d6c30f86231256189c54f84c1085314442144457881e0514542803904ee2934207806714ea2a1c1ad88bb1446112c05b8a45143e07e406f80ad0cb21d0c33b86a104f60a0c6ad816701e63672214c6210c46115a207c003133500e61cd80390006103c0a2898a881f117401c80030852103c0a289a08853000c0a2899c881f00e452681450982000c31086231242266201cc067081e27fc4f680df00720e6a207c39b149a019c22e8039055e0cb406b8a1b01be3612196ca8f01be2852157ca7901be284206bc4c11b0d024e06f8a5080cf019c15d82b91475019e0338a4a807309dc01c8a4c80df28fc18f8a6c807327ec22588bb015a19643a186a10cee117405b82c905b60a0c6ac827b001a07e40b68a3f0982290a001c623000601bc6bf806f0006188430f8623007201fc3ed8185005a1b8421440398c42188c157807d0006061400b802b045a024c03780391be21a5454686b5065a365c6c889971356088c17f80d70b1e0a1c4db40d78c42188c03e8003030a03bc6be818700de374404980d70146271439d80350cc90cb606b80391be2372c2c78dcc855f01bc001862309f6269a06bc0d700fe000c310861f0c461f6c0c2802d0852032431b40d780de035c0018d9a81af01bc15780d71c020cb206bc0d901ae01bc01c8def13d90abe03780030c46103c157838e881f103c04980391be2016403286230d2a2a3435a84551b7e16dc526825110ea09e434846958c46000c27d806e881f103c03b8079149d103e01c8df1012601bc2078637059e1ad45468059015a195c3a086430e76163c3a28a3e8c6f188c001838f00dd103e049803913ea27f44f8840f089a27fa207c251007227f403c806f0006016431180ad0cb6269c4f9873d059e1a546d883928127024c037ca75081e00e403784250c6e187c310807f0072000c02c862314ba27ec52680d9030a01dc0168429084e112c21580ad150e195c3a086eb08d118de1a084590c6e08b44fd406f950a01bc01c8df11c7e2a3236bc4551b1118d631a89ea8d6b297c523858f14cd01be207806f0e66103c03787db045a0cb434b8a5d147a18dc36b89e28c6f00e400186210bd217cc31b8340865b000c06b80d9065a1ad239dc6210c4601f4001818501f2291c4e28d95146918de25b850a80df103c01c800300b2188431180bd0186)))) (q (q (ReplayFast.packedGroup 6 0x292c2c78151151a29a4164832305c629e422285d3085e29fc12b886e8227072c6cb815f0d9a08b4089816902be1b343138625088a2a140d1c1a312d905a60b48664822705444b680030c4e18944c8899d13120c94205844511f9019e002811314ee000c4cc827b00be03ac03883e500f228440af89e1037208b401c806714f20abc22680ad0cae1d04375844d08d5044e002822d0bea17a41a2840f02260b0413382390be217d410282df0c4a175c13f42df80be03ac13d8071045a01f42f885f307f6055c1d680f9006109ee022827a84ff03ac11686290c4a070c1724239881e03ac0af86cd045a189c312804704fe175c67c844304722a1213fc07d0c42188c17182df018a376a13dc07d0c52189c31086231bbd08e64b68635081608e447e4267881e053c075805f045a00e40af86cd00fa189c31085f50be217a431285f30a2a09fc102827b008601c430a86f307f60b8c25b83ad088603142818031068203bc1338a3f142a293c1968a0113c9099e4b6863504ce102c6ae88fd0b1e0c9451a427b8c52189c0d9827b1af909fe20786270a2a053c075822d00fa18a431085e90c4a17cc02382df0bae33e425b84430a06117c18082db0136031413f430185ae0a6413d89e885bf18a431382e305ca031414c827f836635f213dc1b502be1b34116807d0c52189c310862302d606cc0c180ef04ce28fc50a89e5139a26dc192818f106d099e01c80790c6a1b5c056865b0e7a19b40978239864a28d42c78a4483b7197c33880ad025e03c44e080df139d070e15581ad9bae055a0d1c40b11f905a619083251471044e164840f01d617a469182e28073016c02e89d8800b27ec6f680390226001201cc1a306b605a400280390bea17a42078151028a0cfc0d6823903861f3c48b41c3872a29c20d6c2cd00c617d42f4833f12da090c2ae8dc1035a06be48b8a5e835b188c26081ad14ca099c43541a3800a17a441d861882d30704002803904ee018c2fa85e903462a040b481af03860a0c0a28151067e37ac0f98e050d461cf433681db0f9e2794720805b1c0d076e0e08a7113d6016c1908e06838703b46fb41af8006267451189a282d3001401c80030c5218842fa85e90c46264c0b48a21028a276c0a8814b00b603d47218e0714920c4c19f89c50cd200fc1808741119a233c3318163021905a60a881688347001400185e9034622b44ce41a38072024c00280ed058a070413b80630bea17a452682bb081e068c03d814502a2052c19f8deb048607cc16d82e312da0a0c6fd8e0501961a8c0e8873d0d6606b4336805b137d06b626086b3064229ba0d1c6270c4a11140a8809301da0b1403186290bea17a4312816905560b7c0d18019002a37ac11f833f1bf6073406541a38be2024c31281690a9a03b403186270bea17a42f9814500e20cfc0a58deb093e0ff401783e082d3018c2fa85e91b56051419f4093858a187c2ae8e18800b024c53b8039149600140b48a8d0b1e284452d8003133218a431386210c4a187c31185db125225ac1cf816314d206b442c41698c4e1884399845d0a2205a453e4093800a024c45740d783f6089a049c0050736024c3ed80d70c4e18842f485f30a2a140c25b8149027608e43e78a1f073e29c206bc7db085223d4532409380720014399845d1512284c2608d76800b024c53b803914960014546858f000626640758a1100c6189c312861f034629e43a285d7008601c41fd8515088629cc216893e81272a1400280d70126288c6ae40938126282a06bc03904ee001406b81c115021894526835b0346175c0d7861f0c46280c05686950f9106be1ad80eb058a018c32c87430d420b6c141827f1c0a07cc0fb823f1242011c2c78a32834703ac16282e281af000c4d18a231325001653a8a8500720b1406b8277081e03ac16d8a4d06b606bc0028a1302db037c543400586b60aec1418699038202b432c87430cee1a8413f8e05001a00140fb816d0816115c0d18a2b053226e20d7c45d0c46016c3a489e303b611b20d1c35b05761a640e080ad0cae19643a087430dd619dc350827f1c0a00340b6840b1a0d05ae0b58a1701aa26a20b5c0df01a226e206bca7501ae358c52740d7838600e4162827701ae141407582e300c618940b585d7008e07ec490823e82d706bc0b58a1b01be11340d141af952e10a452841a38c4e1444518861f0c46068c0b58a9f14a60d6c2c781f70f9219ec140416b8c4e144431081698982259206bc039058a09dc2f4816b01d6359c17185d30c2e09ec0d781c301ae02b432c87430cee2a240e184c112da0cc40b4427b8576354452984c11a8d035e13d8a9701ae294213dc0df1416035c50d41af8c4e14443118a4d06b61f120d1c6210c462884517835b106505ae001899306b616ea01cc9fb007229d2089c00302a22662037c05f008e01c201cc0750072000c0e08697022606bc0b5899d147e297c54a8a8f00ba114407080ad0cb61cf4336814502a227940378e0682d700e408981af034617d42f4816b04f60cf43e78395149109ee31285db09f6068e34b81c100ea299c5228a9b00ba113407080ad0cb21d0c33b86a10006268c07481c100ea295c70a81f904f60a0c14389bd1b02068c0c386e113a113ee0a880030c3e188c4c9835b0b1e24a211cc6b51bc106be01c88af0072044c34b81c100ea) (q (ReplayFast.packedGroup 6 0x18d62778630854f0da435d42a3854e18b4151429f809a039414f8617834a025a2f3c2cf072116ee2a383de807303d40db86530c9e270c01c863302ce0c741ac83888b3f06940d386308b3b13ac0f843a7874e0e942fe42a1809a0a84220809a83530a840d443438d8e1aea19dc33b0bde0d0a22bc07308ad12e609084b88b3701dc70245998ada346a049c1b9012508ce1fa8b1880db0164036406980b201a2035c05900d5059e03a816680bb0174119408b80e6022a047c073011d09f603b827c810f01cc043441380f2104a098c05b026104ce02d8132882b01e420a408980e60222046c07301190a0603b82808b2f1cfc365452d8e7e1c62282c73d0ccd13ee3a089ee89bf1d0436f44dd8dba1b1226dc6dd0d61136636e868489af1c4c382446d8e261bda232c7130dcd118e389868288bf1cdc395442d8e6e1c92214c7370e350da63a38368884f1d1c39344258e8e1c82211c6db0e69108636d8710881b1b6c37843ad8e621bfa1cdc7310d190dbe3a1868e86d31ce42f340118c7600421b3c0f500b63662079c1b701e50d6e3038d42868b182430c434186e234e219ec3711a590cc603f8420813f01ec04f409b80f6026a11ec06304790cb603f8422860301fc21342df8c3e1662122c063048909060318240847f018c11f424380c6090a160c62306d10ad631084d8855f187c2ce427f8c42136a13dc62109b9099e31084d6827b018409e409980f6026204bc07b012d027603d809c8473187c2cd42378c3e167a116c61f0b2d01c602f807083b7188c1b741c38c460d9a0dac07d19d505fe03e817e82fb01f40be418380fa060a0d7c62109bd06b63038d268357011c67d4003800626420d4c29f0c6103ce03a80f30312059a0d1c52d0061061636081818e6e1ab20b6c0d91b2905a62d085de825f06ac31781a88227182430a40dd83a2142a056c70f0db1019e127825515e100e63a08674800b019c01c8005035e29da002ca75000a08b401c80ad0396365c0af85f50bd20cfc36680dd13c61884311807d030a007c0158113047a068c16683211c86163c53840dd800a057c2fa85e9045a00e419f86cd015a072c6cb86270c4a05a422281a2815b019c01c80ad142229a41cf8a5a815b00140338039025e057c2fa85e9045a0cfc36681a301ba35340eb80ad064205b450740dd845a0372097c005007208b40d681138c4e189422240dd81f2055a01cc067000a000c01c8151133a266403c81cb1afa065c0c38d97045a000c4ca89891b8626144c382b500b6071401d80dd010e19443a1865911e6267a06ec003050e264a01cc067000a057c0018425007227844cc8a771422296c02d81b9029e01e406e89c901e229ec0da800502be2784508806714b629dc0dc805b084a044c6be403980ce22bc0338039084a00141cd814f015a016c0e2818103ae359c0b689c11432286c07884ab025d05b62f4822d0be612d4313850f0732298c0b68a64830300140338629084a0e6c05681c500b601f431386210c4635f40c281b301de038c0e1818103b604be097813083b7286425384ab1be6286a0e1c0630896032c16686d683030e640338a5c825f19bc398865d030102b671780048073019c002822d02be000c01c80ad13c2266453b8a3b1422296c0dc814f00f2037415989c901e229ec0978d7d036b075c53e8e29095618fa097ca1114760acc0dc80390227061c53c80dd00f235c447940ad80ce22bc002822d0bea17a41a2806712da1a5c0af86cd007201e42068113038a04bc05980cd036a02b2097c00500ce08b42fa85e9068a25b40af86cd081a0e6c0a7827b00be102c03883e5045a00e434b8113038a060432b87410dd604bc07889c7139e119406e89c0836b08b401c807d0c42188c0c280ef025d060603c8841015a3724530412f838a196c39e866d025e0c944784113845a27541cc89dc812703c4097406780ce0b14031800500fa000c31086230126072c07681850056005c6f5823f1bfe0b8c490899a812729d40338063000a08b431485f50bd21894049833f030236ac0e14093800a019c03181131bd600ac6a681d70bd208b42f9815f0d9a103c00c80b3096a053c0da862300fa18840c1802f1b56189c288809313ca2a44549816d89562572049c187058a08b40498a810c6a016c0b682e2812718a431381b30bd208b42f984b5093e018c03881870be218940498d6713c60ff42a683e1149a025415d8a8900b601e431385110c462a1c0ed8a190956246c13c88b883b7037c6b9411380ce0014116831d081e053c0898dcd149e27944e682bb00b603c4097866f0e62197411689e500b6293c03b8dcd065a2a3c056844f046e075c549416d8c4a175c2b6816d1416163c50e416d8dae01e46b98d5d01be18f2089c40f000a09ec033806301d6189c28a8079058a0604141814f0be601c41f2831d045a057c31085e90d3212dc28183410472044c0b68df513c6016c0ed8a4d0e1e1a9c13e81f7145e256c5164239857629320b6c6210c4e14542f4822d0be612dc281869900f2278c02d82390e7a196c377870b015a05b450c8a17143612ac27c840b08c508e602d866d025e03c44e5416b805a0f82089c22d0c52189c0d9816b13c6016c4fb8e0c80cf001403381cb01da365c0af822d0bea17a41a286cd0006189c312811313c2266453b8a3b1366) (ReplayFast.packedGroup 6 0x18455d80bf003e07140df8b05158228360cd836302f91a26079805f081e042406180bf0c62281c399850a81e7008c00984e91421015e02f8061157606e4078806315b6030405f8057141a079434586891386364c04986ad063a2c141c4835906c603cc5604a0d80be063c55380bf0162017c00f8013030e062450680968cd3063c3344a1f8a9617dc2514a1d8baa33da50dc2b305722b92350c28b011513e628f854a884313e421086728c83030405886a105b511a63208468943302fc00f8d4b142f0dd40bf4a0f80be103c31848af857222ba500c98d0a7d126e5008809141e0f9450b83ef07ea330424d8ca0942f0f946518cd507d6126c6614235857208d2507c80914020f9402f8a0f162a2c4c1f38b090937126c50ac14d0a29126e01180130936284627583da941f017c57d4a0d95820dcc0be4a0b8b5a18c2504c3891609281e011801307be16bc1ed49e780c6316c4f38c58940b30bc1fa8c2c9407280c1fa83f719b5280e66a83f919ad280602f8ab517260fd45ca49ff8bee17ac25b49dd93ba2b822b4c6bd061115962b485eb0ac927f6277871a8b77008c00985ba93f727ec5df818d168d27ee0c78189167527e601180130b5616a41ee49f7841a37724fac9f5155e2a840c58aac93eb27d4552818d157d27d60c78189154527ce107853e93e316a42a549ef8a3214da4f6c5b10c6127ae30583550c3127a6607825d187d279e031805f07ea2b6a4f2c2e7041a146442086031ac1278e23b84b68d6b159c35a856893c30d5c11449df8c1618624eec24715e9276e273863093b32e34559825917092756128824b182d1cee39d831293a3147c2b349cf84a231ea4e6c5f70bf608124e5c0b7016a173a4e4c3a30661271e101823c938b025c04d89c186ea33c20b3c2b102cd26fe0728199012d26f605880af0746014c01849bb81c601c22cac45b0b2a0eac19647018e02064a4dcc3b7136f146c29b457b8a3e15ea4d9c4650e391d062a6854b00aa1d024d8c52105bd1d1e28d87470b2126be179811b06310f3e1df83cf006105ae00b816a935b013c04f49ab986a312c2c78c4e9353146c29c873d8e7a1c7a4d3c6070b02186a4d2c07b134716c410e82aa88070f2c20149a18b1e311a4cfc0bd017601fc2f58607132915ee2bd854a933b009c11e499b817a02e403f807d0bda14240d7499189d626423ffc1630ffd12462368490933316a4318499789e611124cac2af046e16842e6499383c20642249c4930d8526462d58984931f14e44c6c4290d81262e1738304931313a438d498796ea062c592498580fe01ec222495b92b626140c5818d16ed26164ad807b164e06245a1492180fe01f42718920927f0c1437cc4dd0df1248623c827a922f24fc4908025017204f405d8389068a245c3af496d8b06185248bc1470286245a4b5c20b1081256e03d807d166e2eec0c78b6a927f1f4c1c087bc91e723cc5eb491780f601f447ec8fd122d24ae5c7818d16b123f647e8b79031a2d12494c6cf0d91245e48b8bbc892711b42494921804a02e409e8921028e0d12490c025017204f403d807d025e050c1a2491b831e062459e491796da063c59c48fd8312062c59448f5831a2d2a479cb5703162fca445c2c511e1220e027809a90f3222c44183b510f123c60fd823e8dc303d431f465582420c6a26fc0ed03a2032a20ac51b0a79104e02a8666850301f468c4167850e021c32a8dfc801f06fc07a8166801311542c782bd01aa10bc044864f0d3e137c20984150012003c37081650501233e2d282de919b0b1c1c841038206352a31fc05b0c7d22ee078818d037e059c70e81309173015401848af83ee0a246fe48ad8c1e17f20e9c1d301fe04f2437c60b06a61862172c29d01ce026a16ec2e5016a0b721c9c2c7072521ae27485149083146429c4425884a1c5241dc5191b5d20e61ab8833823a0c523edc60b0b06186a3e7c47f05691f2607c817c8f8b11e424e47498b4218c23a3c5370e8b14b439443e38b52177a1ecc3d900360f8a3a1c04f08761d061d183da8e7f18542f5854c8e7b1374181473b8bf2154239cc4ff0a191cde1ab86188e6b160c2a5473389c611e424f473185de3462395c47909451c9e2c2854a8e4b11dc250472181da14340e88d0e8e3711dc24f4719884e1aaa389c3d10aa11c46272841b04cd1c3e2928523006102ae16b80aa8e170dcc31847058216065237fc4db05251bde17483608de301e403b85938a36164a373c473098d1b8603c845509f51b7e03d80e501951b7600b82228db7139413d46d9809e026236bca6b144e0e8c682430f861e014411440cf81b6033c06c8b548d9b09d432746cb80860262362c1d301fe05f235ac5270b951ace08182ef02f91ac60248cf88d5b071419286328cbb168c32e41a38a5e068a353c62d0bad1a8e27886308d430a6c31846998b560b8234bc1a50c611936326840d08d51a562d282ae8d1f09d46b7468d8a42152a33dc38f07220dd433d468585920b6a341c3910cf70bd468c467783ba197a33ac4771a8919be2df80ca8cdb03dc09e466983ca02246d986888ccf0e9c1ef466588ba18da32fc2cf1a19197629082ae8cb71684157465989de127a32bc02f045100460988d150021194605a80b30721191e01783dc8c7b3444113463b826209d4331463989f618e231bc2cf0b99))) (q (ReplayFast.packedGroup 6 0xa4c35586af1a52119426284370ff20ebc1dc87c50fd10b9629a84f70c82135c41085a90ce2089403c807700e62d442d4864109ee135c2158c15074217541728c7300862bac1318678874301dc03c8c1500e62d442d4864109ee135c2158c6b0742038c575825d0cf10e86039807700f22d4403a8bd3013a06641d08bec8cf31dc410787608ce314d4320842b00ea01dc22c8a6b09a62f42335c07300ee060414982090ef5135e315807500f201cc2d885ad10221bc4396846509ae10dc26283af07721fec3e287ec8cd320642d687928cc701cc03b87c70f0e083c149465f8c8218ac03c807300ee200c2d385a30f1e200410782930d561abc6948465086e0ebc1dc87e7093a01d403c846f08f2131c3fb464b82ea08b2320c6410b5216bc3f046418c821f742d588108c8301cc03b86410c9616ac2d288190f2a194e378820f0dfe1cba325c64100e601dc3f0878b0b42083c3ef82930e321bc2320c5ad0b661f8231fc5ed0c3114d63d285a10f4216a43cf86f10e5a119403c80730b561e7421b85ad0f0a01dc39784db0c7e14d4149463f8b5a1e142d4879f0b421e8437887290a5a146c29c820b0ec918ee2f686148c2f0dc40e145c98ae225aa2e3c2c5048516ee38b869a8b3f00ac00b82288b3b090c12082cd058a006401785db0b560f722ccc0e50c2d15060fd82408a6717e42b3452b8a42168c2a6450585de0dc4160449b80a204aa247c3b9082911064958bda811f023c47a8bc2877713a424f43838c1e147c2b142e194061662119ca03163e08cc59042a187720edc43b428b80be038c32f41339ad204ca13ac0e30d9508b623c82b4842717f41d381f58a5600c201fc9e904a200fa0d3c45909a6141a0d2c2db0b5a0b8a0cdc5c7019217220b6c2c5047d0446027809681e700ec33440ad84461542051c76d0e96042c3b1408f831e062459f402380c212cc06180bf0e66141a007c08f001e126c0568023191a0fd4645402387ca03cc047849b001e00d402f840f0162008c00980d9033603c40d28a0313ce0944159816d0c8a192c6b2836f0776044450281f5014610fc22081a707be14cc10982830d2e025a0d3c0b10026122c0878187012e0a0c16a40a38162008c009809907b6061c05141a59406066c07880d9006a0f944f3825102da19146d98d6506de044450281a516ba0fd45af41a583ea008c00981a5051610ac109853307b9069604586a1050e304a088c013004216ec2a3822909160bfc088419b80c22ec41fa8bae81e703cc007410d876e12ec66140ad815a0f940608a1d021a066c1f583f119ad066e66083f71989043606080b10046004c4fc82e10b6616c41ee40ad821202b450180c11c260f9406180230026279c07983db07ba1ccc2a3854106622814116824b0eee1dac3b7840b199e0fd466840f381e60fd41f78cc081e7330c1f58cd4815b02b402f840f0212030c06080230336280c3188e130df611141bd8377052e279c502824b0ec61d2c085876d0e66127c51385f705bd02b6079810d015a066e05f80b109e61672086c0c101620a7434c40f38162004c04c82e50136069c1bd8a0e815b017c20786408147122c087408f811e126a02bc4e5088900fe1258c18801f126c007803e8083063c0688088807f017c58a805f07ca02fc0588023002600fc245848f16120f6c020808f0b3a015a047c05f00c2350202bca0700be103c318805f00c22aec078806315b602fc00f8a11026219c40568057158205f45068359160a0afc192838280af017c0308abb01e204c43358d651b66008c00983db0856018c56d80b100ea015c5538743012e2c44589829b089a2bbc50d80e10dc1015e078803b11760634047810d06b20a0c17f837c80830f9401f848b0046004c02f848f16120f6c2158a0700c22aec07881090182061c2798041154e00ec02b80a3158206c40df837b026219ac6d9808901a6069202bc05f154e042456281b301a2015a051c05f081e066c318404187ca008c00983db09e6281c031805f15b6018455d840f0e8602545888b1300f211343208aef0566038431f81b9037e2b144df8ac0807f017c0308109017e007c07980a3154e00fc560817f0332055201fc05f021203cc0518aa7081e02c4009803f0132025c2d9804104ea0a843f981630e161f02150c5b313fa1f940b1870b0f7d09d602f843f16260f9c58440418ea627f43a8403f80be018455d80f1037e04c43358d6501462a9c0848187021e010401f8b09159e055405882a100be103c2cf40a380be018455d80f101462b040df863b0cf1028e01d805f00c22aec07880c1017e007c0bf8187021e198c28282750ca604c405181b9010e2b145748283050e069637d8aee81e7018439987e3096613fc404400f8936017c0308abb01e2018c56d840f02120f9405f80b10046007c00984a710122c4c58a84ab09760f9c58b8b0901e61454344862d001e2c14356866b1aca06945108ac1143205f439984d306e6271468583da9443017c0308abb01e2018c56d86ad0cd635940d28da9057e02c40098679154e0a7c04b8acf05062ba40fa859a8cf300ec0c6810e834b017c0308abb01e2061c0d2810f00762a9a007c05f018202fc5068ac1071e18b402f8061157603c420780b100260d641b989c5154e00ec0c6800f021e141433c4a0d817e007c5064a1180be) (q (ReplayFast.packedGroup 6 0x100604f84e50a1a1002249c5830a5a1a142ef439b816a03b42ef839b0bb51006262809f09ca15fc0c384010b06239c08989330216257438584710976124c35c470b86aa1f6a356c60912d910061e484491ba610022bfc09f09ca15fc356850d10a51ab631183750c61020628d84150a720ebc2b684490bae177c04085b505a2164438c82948aff027c2bf86ac8dff118c4c946ad89ca14344ba457f898a027c35684e50dfe042c20487030a1a117e107851b11320d3c18486c10852117c20a85c90b220edc4b985b50afe24ca381c50d11811bfe27286e48def15f430d46f58afa1ba61aa861a8d5b139428688e68aff15fc2eb453d85ce0d241814437841e146417383490e7a14f20afc3b9010a057a04fc697086e211c26286ad086e131446e8697127622dc4a98085041e14d4196802f0036027c1158b4e886f131435684c50d2e10dc418882d1086215429a820f07720cb4017801b074608ac615469789ce0dd434b4437898a1ab4262843711da10244a388c9010a25ec1dc815f09c225d2371c4e10c6110de26286ad086d14b62c185d6891f15dc33585650bba0e0c7014437886e102429686e309c22504042848f12e11b8e21b8409098a14b408581870b3e1b8c042848f0dcb14344b846e39286083c29a832d005e006c095822b170510de262843709c22302370c20d10bd10de296859f098a22d40858187118a0ee429a832d00360e8c0958b9082bf042c21b86e50dd21bd426c84950e0a11bc0af82b4891f083c1dc848e8a5b131429686ad815a14d419640ad805e006c0564535819202dc29a452d8a5a1384473452d898a188c204863111d2146c46d83b91152021421b86e50dc614b421385370b2215b42da86a68a6b0b6c29a40ad87560e8c056404d809a0262262c3730c461ab42628631099e0dac68c85f905f60bd437b86e107211bde05980c7065a006c1d1809905561cd41144343864e0d0c4c546d38e3a1c7c26e846d0da60c1a370c0b501920b5c19682a900360262369c5e509291b2e2368496891f123c4d984368d7311944854531875614c2350c54d0b2a175a335c51f0aee15322cfc48702f60ad227cc20d1081131627384c4887b0dcc2cf8679087a10e4154858309f20b5c2eb845b0b9d167e356866b06e619e421e82a905560b5c2cf86a08cd70dcc0e185f90cf210f421c82ab0e6a19aa356c3730c46139431846a18d06031c0ea8a271a3a194a341c17f0d0519ae0e1836b05f619ac1144681859e176a33cc6230e1519c606383908cd7005c00d817f018e289a334c3a30939198e275850c8cbf182c3794653803608a2325c15f0dcd13ce279837b0c4618c2320c46d0e39185e1d583a30a95179e1e4857a8bab15e428f859a89f315e427c44b18c1212c22cdc6070ac516361a7834910e5120e01882fd05c3120c2fe423385c208ca2a8c0e10c7114d622d85da89af0edc69044c58c421c2a232c34913150f561ea8435843e1542200c585079210021cdc5770b9d0d860e581f081e70344079416781a6059a145c07b05150b9612a89d485ab16ac2ef429d8576166a149c4e30c95069e0eb81a6833b0de441940239312008a020c03b00810666304899a81530de441c40a783ba179a049c05b012502963108623030600b430f8d7b018e289c0ea800481430bbc30b409d86ee269204dc0431375000603c807300ee026c5a8809b000216842d188110a6a1904039807900ee169c3ca820f05261aac6dd85d50f9634a42c6842b00ea2f4c60a865f009a13dc04f84c502ea1fea04dc0010b42168c408853500e601e403b85a70f2a083c14986ab1a52163403a809b166e197c27b84d3098a1fea04dc0010b42168c408853500e601e403b85a70f2a083c14986ab1b7617543e58d290b1a18b403a865f09ee13143fd84d3178a3474026822a800301e4039807700022d4429a82e50c8210ac315807500f219a404d87950cd61a0436987030baa1f2c04e875b0d321fec18086e707460ea424e87ec813b01d4039819303c21444402409b800201cc03b853505ca19a42d482250cf22d32000c53505ca18ac0ce800101ca144440280010c560394288865f014e01cc03b85a90f1e194c40040018cbe029c320842b0c5601d403c8883013a026c02580010f2a19ac36987030baa1f2c05487fb098e1b9c23784a30fd9000632085a90856026c0268043013a061c0508001014a01d403c807717a6305457581990ce22fb4034864907360792054c17504fd029e320862b0c4a028405480a700f201cc03b82830b6216b40d4829d1022305463586f1041a1cb416a84650d7210dc21a840d076a11aa0cec53505ca1904215862b00ea01dc26b80b701ca29ac1968511005e006c1d183a9056a1a8404f8699033a128c1b085350c8210ac04f85a90456198a350c5ad1009135e320842b0c5601d403b86691106027404d801b009a135c18086990cc60d863ca87cb0cd60ba436983608d3318b4315869782ea1a2615a85fb1a31198e320862b00ea01dc2d486630cf22f140cc851110020ee43f346798cf219c610682090f21198e03a807900e601dc21b8bcf0dc61ba40ba8dbb09b6175433146698b5a0e84402465f8742197a2eac07500ee1bda26bc01b00961cac18043a18c561432172c5350c8218ac03a807900e601dc27b82e5103219a42d4880d041e) (ReplayFast.packedGroup 6 0x1f405c80bb0cf6146a3fbc523078a152a3b2c765190a0e7c5fd45618ac217f23f9c47309291fb62d485210e821e3a3f4c47908fa352a234c4f1023e11a23f3c525042e15323f2c147096504ee308813b096d192e308864a8fc7170416f428f84f20a3a3e7c4ff0f9d1f8631183750ea50b8630682e08f8b01fc3e241eb86f204740f581b28583077416047df815e1f7605d82da86c70e04469417382e60d8a3edc2c905bd1f2e2de82de8d9701542a5468593961a120fec5f903fa1b2a3e3c2ef06291b7601586dc8f8b0e8c01847c18b52175a098c0f102611d8e07387628f7f163c13e47a194b200123cec3a906611e5657f8c7f04a231323a1c0b30e851e4e165823e8f230b3c2e7478f8a4216a4157416f82de0ad23c5c60f05ee17f2172c873070221d20f3c1e7159a0b94606426f841209ba142cc8518520a1463647898c220b8208cc11900611e1e17882f300610bde17b87868ec7272c2ed41e783ce1d8a3c3c2f900611e162e785dc8ef70b3411f47779a9200123b8c9af06320bc401841e784ba091c56c41b1836606c40f38d4a812b02544cb476f823a0c6a3b5cc9b18fe0e645fb4765872a0e5c5f84763987a0b9457640fb81f603f42fe46e98c161ba23b0c58d10d11a26489838112590d8e24382b482eb0dec29085a705be0d8c0ba84e70d120dac16781dd0cf50d8e1b185210b4e0b7c157845b06620e8c2a5858312ee1d6e2d3837b0c3e1d4e27686308ea313b428a474b82960ffa3a2c4ed1a011c7638e82948e8702dc285473d89e2127a395c72b06051cd630685fd03eb14a40fa472f805e089a2f2c5e5098513ce2d584f28def181c37b472d8c0a257237cc6f9092915fe107857e8e57263420a457f8afe22a237ac6070de91ca630486f28e4f16ac318471d89b61c7a244c02f09111bc62b788408dcb083c20046e18c8214fa36bc2cd138d1b2e2a58055044519ae05b85088cd3161c089464b890217f2204c4090c95179e69484c2898b0b9c10484c48b6f0f3c2a5459d88b20cb22c9c5a90e4d16462d4866a87b7006401783da8a6b147c45645318946070a28dc07d06d512c60b88d1889470bec17e803088d301f403d81b088bf016c415421389e2084a213c2090605105e23b849c86cb16bc2f343638b5e13ca1b0cd1104450a4e1d18300813f11dc2584081813e1a0c0404213823e1292040c08112e907fe2d68678810726344204081813e1a0c04f8081010629ac180845b005e006c1d183a103fe18ac11483a10bae16244b888e7128224cc44c83b5041a30aa0ffc081013e020c0ff8300810716ac2778083144e07fe1d486688103027c23c84e3010219a4196845b0742128c2c48733039318740a78404810719e429a408191ce027c23c84e3056a1b2c31185ab0c620d9433c8d450b3e01fc2048971010615f4303861b068e12741e985d7042616d400780810f11020e2d5809f09c60a4c4298479056a1b2c311863106ca0d8c33c8d45082e05e42cf84b1010614442fe813d03920f4c1b041c989c61f12041c9710a3616ac21584090a6207fc24e83af0dae15b44db87150e3e109c26d86f10b2616442da82bd0bb60b444608973100e117c14a85b71862309c6168083039211a21b0c6d70c2608942ce8733040a26f41b0807102b51b5e35c86a68da7083c37046cb89c611e434cc3d109391a0e274850c8b770fcc1f68cc08a5b17e40e144a389c611e424e87330746014c1ee445f9182082444c443d8b52147c2bb854a870b0bd41c281c28343138c23c805500a2128a056c5bb04dd027e21e81a1015a027c31185ab08be254221ec1a10b5610f21d0c5a90a59068604f8a6b060200b405681a1074214d20d0c0c7019216b41b9867903422542288c62305ea182c2fe4491876e26e4248871c845718bc276815f82fe3462056c09f015a18ac31685ab0456144453580c9060200b406381ed02bd08ae04f80ad0b560c042d6802f003616a411583a311ce25c42d585ad1182083c4a083b9185502b604f8623015a1a0c275867908bd1a0e04f80ad0c4629ac18080c9018e00b422f83730cf20686276815e815b02b40d084f310a513161a583028343027c53583010192031c22d802f003614b4114853506e619e427a82ab03421312279c6231381131633d836a887b13cc21e40ad8d9602b404f862312ea117e29a84c514d502b6365809f08be02b429a8a2688bf1a0c3658699013e188c20484c5021625c422f88c08d97061c04f8373087a29ac18080c9018e00b40af4699830e027c3118683087a239c262c53509891a0e0c3809f14d60c0406480c7005a14d41b9815e8b33116c2eb44c5944e1b5c27585110c62006c2cc415f82fe1a0c1b5409f813e057c1d04465868e18721d0c3a112a1057e04f84090d32119442d85ab0c5623b426286cb02be251a365c5a912f513162d688c888cb027c34c8465098a1b4c372820f07721b2c1d088528e07162430e4497927e125a372c09f0b5218ac37246d3813e16ac1d089408d97042c36984148d2f1b2c38e44c5898a027a2bfc20d10c513162d6862b0e05119604f83a111cd020628d820f0b221d1404042a785ce0a9c232449385ce180c1b4439b846230fa04fc39b013e1394286895088030b9c181439b813e139420b84c50afe100434b88530a220e6c24947199c1e177a35cce170bbd))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1a126c25904a62ac2125c24b049a163426f824b049a1634565426392020e0448c425f923a0e04482424d8496097c131824d15ad137e1298ac888cb187c2d084650c62175c30a86090c1617bc3af85bf014e1e5c27087530a16075c16088fb122a20fc498838102c62f62232c4650b42175c2df87190bbe18544cf84df0ebe18bc28a89328f2f1d7c499477d997a32a41cb8c088ebf08cc3af8cd70b42177c075877d0ed233123bec3e719b51d7e2d085df04661d7c3bac0eb0ed30124038475f8b761d5e66183e919a91d5600c802f07bd11963ec8465001d111e2d78446811f023c4c9444789de0f4422342bb802a009c114426985761ada12cc25904d22e123a6c5b319e506962f785f90ac5007600e81a48d2701ec0cc82a88d23261c5b4436b96822ee40c68b74833301ec00a80270b6208a4151401d8eea1e0c00e80b9017a02bc05d896b002a009c1c88199048a0a2416d82230b1906661b5856d0d26066430a436b84d2096400e80b9017a02bc05d896b00fe009c03e856d0d2206bc13f85f719d218ac3b48c3f015e02ec05e836a8d23007405c80bd015e02ec4b582590e9a0e4403f807d0d222f1c61c8c3709821f0c1c087ac8d23007405c80bd015e02ec4b5825900fa2f2405d80b90722096400e80bd015e25ac3488c508e9b02ec05c839100fa30ec62a86911799163612c826904c6302a0d2c77503490a0617a828083f301f417a836c834b06942b681f9017a02ec05c801d015e25ac299c60713a107e60d281f90fbe16c44f380bd017602bc2b6836b8d720b8a1a9c9fb12d907e60fc80bb04f702e41c841f9834a15b40fc807b0f7a0e0413d879b013a16c415182a90f52081c1bd858d0c2a1d7c69781990ffd09ee1c089e7103a09e463382d30f0507e62b687d300fa0dac144862d002a009c30e873f06ae088a0d2c1f90eea069211ac5ef0a65069605780150ada08d403886f3133e172c0d24235817602e4057807b002a009c03e839105c60d4c2f78607133e1df40ed8151029e0d5c0978229046a256c3ab87550ae21d320ccc07f00fa17b40cc84e104f51df62b6861c8eeb15b437441a5817602bc2ee81a50bad1dce06a842f08cd1da605e80bb00fe26523b3cad50b1e2b8a398c18b03c91a4e05e80b90226142a2abc6070c290d4e2b68614853b044c284428980fa0dcc1b5424580fa0dc4398423580f60a8c3cb881b04f21f320fcc2450ada181c30d83550aaa02ec013823d15b600545018ae9049a07e4349823483f32ba40fc807d158201ec55380bb01720a24457829d06b22822122c775048a155c1a985710ade02ec05c8025004e08fc3b48adb0e520d5409e876715760c941c88b0486a7091405d8015004e1dcc11f8adb049a08c456787b306a608a22abc8130ae21df2122c56d0c3602f405d8027133e182c2e782451636155c56d47758ada187405d8015004e08fc3ba8adb049a280e4f08ace8b9702f405d85cb035a173a42fc5eb0bde217a4fcc5af0a9527a61b9853085fb148401682fd105619741b6845b02f60cc24f3c07f0cb910d62d883d70869039e15580e701311c4e29282170e25238e286862b0bad22fe22d8636914b21541068828912f219c471820b1149195e02a865707bd1b4e36988bf0412225a4eec5e30605276e1068d2e93ab358429b47fb8ff6175a390c5df0e4214522ecc8ad0b8e1762137cde904dd1a8e1bd86a2938f08341a582e7135127162b589c5066a17f24e2c2cb138d270607d80308c8f006432349bf85e20c4a34cc4ef0d311e263c480308ff711743fd42c183ae0b024dec47f0f3926ee11882eb064d092e12589dd15a5092e4dd82510496307a4ddcc1104ba31124dcc05900b62aea4dbc02f004e008400c83750a610c3e0fd830e827711dc09d49b38c42138c31849b189c213b40bf49af8c5618bc15449a58f420e8c00244ad9a3e11c425647cb8a4e1f2a4cec5af0aa5266e07c80fd05690cde0fd8337132f0b2c11e48338c0608c4419496d92da2caa4c9cb2d16e6062c5bf496d96f6062c5b74361808e0d824b5c99d019501a601b8068928f00a41ee493f897e05fa034c25d00d124ee080813c9193005c464492b85d60d7a47ac45116b9232601683dc918307844354323864631241928c9686470c8c1908c50917716c42a548b781be07922a7c835104e08c442743ab875609ec15a854f0746167245ac5a313611b6e20d86da915b0b3412148838216262a18ac7870062045418a485f862618b42a6485b824a12821d5c5f7056a09ec1d5859c908f18844ed4761991e2d841438c6e8d9b339c24e46a9883e099a330c0550f8916e669584c288471d841a7834d11a509f60e5817c800f03842c782bd089a01d400384230b71001e3548661000e09f2049c2030481010602086cd012508b6271822c9087149c41548418702378a41cc3cb0b250da61748368884b10942ac483385d60e04193482d86e6070a415c5a705bd20661d783fe8af70f2c2bd48118452089c1bb82ed1bf11f2e2d087ca8edf0de43b7480d89d614521eac5b307a91c4e2d787128517077414547cf89c21f3a0b9c4e702e51f9e2d887e68f8f0dc43e34807837204c2402c7170a7d200e0858de490030ddc31847fb8592137a35cc6b90bad111e03d807f088d1e2617b8788865f0cbc2fe47f98bda17bc083467b86ea) (ReplayFast.packedGroup 6 0x1a5e0fd804700be0a241b980a10a62070c114802d0a460bd42d885b70b0919fe27087388ccf14540e8850c8c9f1d2c28a45a7855e116c415452f8b4e14bc16f45978ffe076a2b0c063006208fc11e84870a6904ce22d877b1392121c2b0405d838a0c94099805c896b12d441e41e38a3208340f145858f8601c22bfc05f008a27022bbc57f10d2082c4eb43e180920f822a8c4510aa10cbe63b8b65050e325217bc2f7065d12661768d3f0bfa126433345398c56340228bcde904e513f62d885850cfe1f9c1e744c385a6082c38e445387721a5c40e444389562e9a088c4450222110a041c20d032215c4041442d8c5a16442bb82970bbd0c1e317862d0e41078e2b8853a83230d3c4fb408b860e06441bd862f06e610b428786bf0506022c4b1891f1126212c4a5834f10061aec36387e306ea241a045c62f0a1e248c0458845109e11cc0f144318d8e1f8a0f1c2e906ea20d430188270fc61b2435e86a50a7a145c28c8207109a2654428408b82c6022c4a7837511fe210436888890b2e1f8a045c163094e11cc0858a0f0a72200c0f186bb0d8634a4231846d0dce130c382849508a610c401e808b09fa1c2432746bf83220ddc1bd882f06ee0dcc0c888d506ee0c1c35f819102c6237a35fc42d03220ddc1b988d511ca0dd446888670bcb13fc49487e28a1f11dc48c442d83220e760d6897686df055403880eb19250d7e074806e84230dbc1084305802a251a175cc2518fe091c626419186ea0c1c1bd837706e618bc17588f9068a0d1c484883711a6058c1828de503221b0c37f850e860b04244c485e4832313dc46982e9106e24240b18345068e37940c886bb1b760e741af42eb860e0dec1bb842d07020bac41888e110d2058c49586d10b2e1f8c47581ad11dd0bae1758345068e1b3c414889502c6210436886bf060a200c084898911191b3e1c08345068e24940d686ad0d9e1b243f1885712d225e40b189da8d9f0e0435e86cf114a14f2492c85d07020bac1a2834702261b3c36487e312de058c4208d2f0da2083435f8305100604244c489530af22552367c2eb0d7a1b3c182892b0212058c4c4896a885b044c1bb837311ae10b4356892c885b24942b68875041a14f4360842d13f6249c0d6892c93f7180c4fd45598a321562340c38f058e1a02504c62f0a1925ae4a6810b11c119fe33f854a8f9f078428a453982c6200c69285388cff1c3c10f85528b6f1f9c2db45b98b7224aa33ec2d70bb517964698837021624020c8c1910cfe19f435f8d290bca0c121b1c36311ad022e068808a89ff0e0449544b5870220da183c37b06e60c1c304847f0f9e13fc25a43078c5e0dcc1bb837b060e28244a888e710a6248c4a08a0f021625dc3048de50d82185435681ad085215b44b8896b12e50c1e089837306ee0dec31783070afa1ce44bb4a1785d2204a183c62f0e72182423f8919096e1b1436d889911ce15b44ba895112ee214c35689731246042c4b8851d041a0c1a508c5f905f216da507c347068912d636284b4941b1b641514a0988fe246630488338e361fa63f483448247045c0918030899707c40a941b7836e132a02ec2bf00b91f8e1a68832860716cc181468d808e035a0cbc1971231168e2d1868c8aff0bfc2bf422b89c208aa247c5a10fc510862d4848e826310840984a07818e07c2398c0e50db101460288d3c89970344398419f83ae03e40cf84ca8c9b193450383ef07ce2c4a503ccc107ea2c22326c64d198528161658242940735142f686f28c0b15d430289fb8a3208c42ac49bb8c0626ea4eec123079a12824ecc9eb027924ee27489eb0cdb24ec336849e93a70ef424e46798b6619e24e8c57304623172326c64d19a914e60858190860f14e44c68306937b0d4418a81211a7d26a630489bd0bf9267e1e485928ff71fec2ef499d84860b2c0e149958b062652183c2e9060d26562d4854c93270d5c1a24987862625b62f7861892d7146440e47e9828612da31fc63f1a61196e10787170d7a277429c437586aa0d120d9c4f1036604bc1ba87e88347068c32d45d18ba218c2442c55d115921e61e4899c85430a84442887905420ecc43e42a1854221e24adc0af017207c248ec79103850d2e1a588b08ee30ddc10e877082ff03e40bf491981f2072c0bf404b8096026245cc7870f4217f2458c20d10360c22113c02b002e089a38ec71d0a711c9e2778726915f16ac67747498c3e1d22337c5c10cdd217e2c3885f0c3520761dc85369037263429d4813841a26a23ffca1703851f7e307833e8fa717b42fd833e8c9b0fac58a44e580c61932181c62109ca20020c2c28d030a0c0a1d5c52b075510262f585ef055e102468c42af8b4e0aba34ac41b0d2902562d980948f9b066c2e6845b055d1f0e05a823c80bb0c9402e464d83f60e9a265c4cb02fd01b61fa864d00d9080e101823e8f7f289c19684e5056915862af85608587114416189d281b30af43df406981b201a23dec1d902791ece1648e108f5b017c07580ca874f0e9c45c47a9816a02dc2e6406d81b601b204bc09708911e6e4938381121d1e5e486838112491dae45583811161137e1b984de82df139c0b7475f8eca1daa3a9c0f10d6d09a603b82688b7f014c095458d826e12da26fc36d03aa070a12cc1e90a25094e0eb84cb1af507f60fe8224849b27641268ab704a2)) (q (ReplayFast.packedGroup 6 0x3bc0788bdf03ca2e4c0c38131029e0cd4197400b80be011c0038071016a23c405781fb0b0a02540e38089013606ac307855b01ae0ac418e80cd06be00345998b4716c62d6c02d81b911ea0f9c01c86ef0dd6270c27d800b020d003602f8047000e01c405a88f1015e07ec2c28095038e022404d81ab0c1e156c06b82b106be00345d683e708662e745db803d00e603642a887d70faa037e2d585da8113011c00381fb0b0a01c405a88f10282022206ccba3190e050421980f3171500f60068047000e07ec2c28071016a23c402f80af012a00f4044c579102100f6023800703f6161403880b511e2183c02f80af012a156c05b80b306be05040a7823b173a06f40b68bb3066a05ac285400d80e6071c0238007013607ec2c281ab00e202d4478860f00be02bc04a855b01ae0ac418e80cd06be016c096800d180e284c5fe845107ce10cc01e84670c72037c37681c5177e36cc5fc808908220cd44e28187058a055a006c047000e026c0fd8585035601c405a88f10c1e017c05780950ab6035c158831d019a0be40068c911732053c1cf8ca6801b001c04d804700e203340fd8585063a0ac40d580b511e2183c02f80af012a156c06b82f9038e06e4096805b00e6114435b832109f6379c077800d0d0e1bac70d88b7030e03645c883e7007103660238007013607ec2c281ab00e202d4478860f00be02bc04a855b01ae0364111849b135e1b3206cc007029e011c03880b511e2017c05781fb0b0a02542ad860f03560d7c04d82ed03320cbc6c682bd17a203f45ee828701b1071e00381ab06be071c0a78c8d18020e7c65141c7800e026c5af8cd506160ac4023800700e202d4478805f015e07ec2c280950ab6183c18e80cd06be01cc1998b7b180e284c07884510d6e07140e38bf903ea300a199ccd50616016c0238007013607ec2c281ab00e202d4478860f00be02bc04a855b01ae0ac418e80cd03720be45cc8b9117161144219803d08ae0a1c5c442f9837201cc07880410d6e114417c41f5866a05ac0fa8742861f0d7c0ab40d783f6151c06b822910220c3c1bb8d8f09310c2e5d8800703560d7c19b81490ebd0ac600381ab05610af60fd8047000e161403880b511e2183c1af833708220cd4185815685630ac464882bd18d10ac615882b718e10cbe6b582c513890c8603a845e861701fc2fe83a90afd0c0e26884590f390be6663843316c50b1603e8ced02d605fa06fc45100b601d40df80f50aa21adc06f8bee851702e4122838e84d30b4c465423b8c2212dc4ff85f30bf607d63258788836f32d42558cb28333183c0fa40078332001c1fe41998b02150430581fb008e16042a08793033206da0fac2ed06a20cfa0dbc3550b0e0cfc1768228833307ec2c08541008e05042c3881082db2e945ce8397174d05ae31085fd0267121c2428030820f06e4319400787f604cc1fd86e9000d03f65f78bd5036e2d4a04ac60f03f60e0c2b180d7045214a41bb89bc800f0fec003801d008e07ec02f823d059a02540fa859a812b0fec6a9804702da035c34b81fb047a0b3470180fd008e08a41bb83fb034a031402f8ce9022a041c0cc816b0b660aa421d80c5022a06640b58095060635ea0cccd310e6635ea0b6c1fb047a0b342ea40fd87f6052407e41338dd21502098ccb10732322a07ec6e91a121502046c3a3079222d41964007800e2ed40a283370292301465b8397194900e6228846a800f001c0fd8039011a380c11e8d53059a335c6028b9719be323c6378cb702a203c422880e1038a32941908268811b335c18e800703f6011c02f808d02da08fc3c9877b017620441e780ef19be323c6378cb708a203840e28268811b03f42af823b063a00e400383e5008e07ec02f8a8b180a2e5c40883bf0a920f240988be3033206fc1b38673081a334c22680f119b6017c04684ab0265066603f845b066228442b0408d81e2017c669808d0267337422e819903a21b7c09980d516c10666145877316c104c61df807d079e04143c5408d898204c201cccd70da2023447880fd063a037c0dc81e1025a001c023805f0d7a0efc1e4815708222e5c07881330072116c3108330826731bc65b8cd3089a09a207ec0070d7d023616582c50d9d00e60fd87c505f220440ab854307920ccc09985fd116a121c149400783f6011c0a586ff000e0be401c8a99029e03f43c9877c8073001c07c80ef005a0094364871d03721bfc18e81fb008e017c31989c30d162f8c45b81b7030e2d846e980e3009612e41e48228800f2a2c02f81fb0cc21bfc0238709000e0c2c0cc8cd7017602e403d807d029e1c7436480df0fba0a0c6528b6119a62f8c1cb842f031632dc01c808c8333017c02381fb000e0c2c05d88f10cc21b240cc8311023a049419c868d06ca0cbc03d876116c2334c217878c865f01ec03e832f16ca1d3c5f2433980f600a410e82a90b660f820ccc22304521a4c0cc857b06f616fa003c6ff008e053c02f81fb0cc21b2438e81b9029617bc30783390d4a08fc3bd80bb018a0f3c06b822905061a5c08e87c90efa323c66f8c6f19a6001c5f14709808e07ec02f80af016a1c2418540fd81fa045429a82288e3b05045da47098c1e23c237fc6c90da3380c6a986cf991e0e6465b46c982963012185c3a7079e0c2c11446bf87061af60fd804710211a9644581410fbd) (q (ReplayFast.packedGroup 6 0xfc56d824715dd111e08a8121006111162d6867c883f09042a089be85bf0a1c16f41a38062107c0d1410389ce040a0cfc19f1a3110ce0e1839103ab070c0ea8d1884230844322442f839a19b21cfcbf919060e7c64b442d86a612d220cccb319560f9c658440d819219c21c0c9230702242a15ac40d0b760ad4662440d8eae336a15ac3e719ad073e0e7815c81cf039c15241af856a06bc31585990f7d0fe665c8c6d0b1e32fa1f9c6210dc50fc631386210c4a187c00289a5085d0fb620c865c806b00d421689ab04ca1032170c5150a2614044d8424f87e2093c1fc83ed07e62c2a158c2e1056200c21f8c24f07e20fbc1f38b1e87e32c3c1fa8cca87d300b41ef424f849e0fc41f483eb16410fc658e83f119c1013614980051b22355c02643f7910a176a1c6c7cd05bd093e6668cc907ee2c3201cc547086500d601a824f04a20e3201ac03518ca00e4640403584aa00d221dc7950876093c12a8af288772b7c1328c4288671cbc1ef442f889229aa11dc23b074608641ef406784ca098412a8c0a806b019c57b858f15c900ce01a8033165510b661989a1188110363b38adc881711c44b04409876e1b8426b42738d3609ca201c4e90c9e1292036c033089e01b2147c395051d0f8603d80af01760b8c15443d78bc212521c6cafd1602163c5734337888e1c4c19b869882ff0dcc17d8d1909be05fa0ebc4d303ae0e321e7c20d0801071e0e383128787171c45685da87831884270816a823702742d887f70fce154c1eb811a81830dcc06041b19abe005c05286290c4e188c3108043008a06c20fac62303e901b606d806c87530dcc2044289851208e20f8c51b03e10cce2d5899106650a2e05d828a82bb056c0ae87bc865312a4194401d8b5e00720aec15d01ee056a1d3c2e711ed0bc617782f08737127c4e98122863305e400742f189be02aa0dec5f905e20bcc0de859280c7018c18c41d983ba0764259430f861e0a921c7c10b092d039607282a886cb16cc31a429985321772176c37b13d90af62d882ec8237046c15e433589d2117428642d58b520cd416a84eb06ca0e3c22d86b90a560a5c3a4438f9a161ddc14d88ae86cb0cd421e85910b8610b41e188af06ca1e821c1c9b50d710c3e02682a881b30c3c0ac401d803a15b43fb83d101b2152c292812286d702dc50343658b52188c3138a590d020f8c222829914a9003e00781ae86a31f4c101434b816619aa19fc5fd0c4e127a094c5bf02a9046e094811a867313bc19b849f093a0f04091433789de11ec0c5812307a6129219ac5ab0bad0cce33182c51019046e08d803085631204158412789d6049a197c915070223ea191c701098d0c860c5849e863f02d468140c390fa21dc43f80c310f50c5617182a2861713c46804133931a078a007c00f0265014600780508247003c0914307801e13f217bc00f05ed0be6007830685db003c2db42c5801e1fea0d1c00f03450af600787708563003c39a4295801e22e2143c00f0cdd093600783a68477003c3304239801e27a2111c00f0f1507ee007870e83eb003c24141f1801e14c20f2c00f0629071e0078786838b003c25141bd801e0f3a055c00f015506de0078d0e834b003c67a40cb801e032a018c00f0061062e0078ce68313179c38a41278b66200208cc1630bc9030e2058746812300ac2444057801e1b6c0bd8711083616840d182390cee024402b40c18a5a0aba05fc5a508361a5411c85270cc902c638885f70d29028e00781330d5200c2042c5ab1a09018e0078127023101860428294804715c44f240218ae227ba00fc6150bda0eea009c4bf0661003e0c5835503160d1c00787d901461fbc00985870045004e00f818b002600844f0405f836e2eaa011c05f0805007e00f81a50146030405882e30046018c02f824b08061db2011c587003f069406080b100c6017c171801f0ada092c3bc401f80be20640e281a50046062c00f880f034a008c02f806102aa04940c48109017e06f200fc06100be007c00983570256055205fc7790f46205428c834a804707140c5814d017e02c40f881e50e66008c06181c683cb069405187ea838f142c34141c58e8a20220c4c5810311028e05181c501461d4440441c583da2022051c1a5091606f40c581c506ae028c0e3875902161e8a0e3c48b0026007c0c583570256030405882e300c6017c010877904620934558858704ba08a45c040a3818202c41718013003e04ac0318b8b0736028a0e2c1a506b620520d2c05f034906f602f87b5034b16242024199823a1f1a0c5c9eb03161ee43ec877f069a003a0c5c61d0b12207a0c4c0c30182018c30386b482db093c565416b8b5a2002098c323174e0c7c5cf4107836e2ea207ec479036903be2fc85ef0bea17ec2b386d7034903662d783d109de287a06bc3c913f102560748769094902262c1873e808f1b4c44b400d801a1a4201ec03d031a062c5be403d965606245a440398b1e31f2006c36b031e062459a400b86e23462003c007008e01c400580b511e215740fd86e90b09002e023800700e2002c66c835f17fe2a1c0d58c8b00be02d447880af03f6161404a855b001a115466782bd073232c2006c05f008e001c03880b511e202bc0fd8585012a02240058baf06be2ffc0dc809b16ba01cc02d82b10ab6183c18e80cd035613ec35b83210d0e) (ReplayFast.packedGroup 6 0xf94341851306be0874110823300721932044c2ef058d01b61f283d90c99019e094850d09da18bc31586830cc6144c033835f011201b42c185d301c9022632683d90a8e08ca036c50d0c5e18ac28987190c2a187408981470bde182c0364067811204a4331868307b21434317862b0a26019c38c86150c3a044c2f7860b028e0544326806d925e09641c8805f08660cba033c1290a2605dc033892f0fca0d12033c1290ba614343138177020e06b4270862b0d06129c03382cf012200fc44040678252174c289850d02ee041c2b686630d061384317806d00cd02461fb860b012101b60d685b513d622b4197851b089a00fc15080c280cf129c09485d30a2605dc08381ad00be07344ec802b002e1dec28684ed0cc6144c0f7814713d60264033806d10ca0d2443641078a1a1384276862f0a2603a40388151028a27ac00b8619068a17bc497815f07160cbc02fc05f020d05de289850d0252174c2b686630d060f6427084ed0c5e18ac32680e904ea01c4156825902a227ac00a8017050e18641a285ef02be0e2c20c825f0f2e098c248833b08110226286862b011104a6289850d0c5604a42c485de8253174c09440e581ca08920b9c4bf0a0505be311809b00e202dc6aa83f0826b00a407782b081ef0ddc4c340578a420f541b9805710560abc1f681f1038a22fc1b684df079e06d417840dd84620d2426282d304dd02ae32882e280ff0e7423b847900fe02ac27484a50d0617b430c8357068e18541d781e908fa27ac2b681ad0bf617dc2f980dd08b20cd426884e7081a139415182370b2e03dc48888ab121a234c10788f881ef0a8c07b8577026903de07b871f0a7e04d62638797190503de26e8401083a0d4460c40ab8bda064203fc07f015619742e585d4815702f423b847901ba1a0c00a802712b611a4109862d06b6113c182408d843e0a2203ec07f0b52185c03e8301066202dc063848880fb0f8c31085a90c2e01fc05584d501ee01f421e851f00aa088c701808d0b7a1592046c32d08b6159203ec07d01ee02ac26a828f034e16a430b807f011a05cc0b78153136a0cb429087db026a1fb20a9c21f042e00c2046c0f70156133c31085a9011a032e14b8630811b01f407b80ab099e18840658a550b52185c04687ed02a502362d4861702ee1b140be87c9011905de2d18153936a0cb2046c6dd0a8616a430b89b5065a02343ed85d10df60c340ab40cb80fa03dc05584cf051e069c2d4861700fe167c0bc81a5010209fc29087db0f5a10143a0407d81ee02ac267828f034e01fc0d0807d0b3e07ec4f888390eea08cc499407d81ee02ac26784d5051e069c03f85a9035e1a9c38c845b0b2a173c41c81ab0b521c6414b81a1037a068c03e899b02ee03fc1be80cb061a03b40a941bd852e0864698837c835f02ac2678621133103de2d486a0815716a407b854d01ee16a403f80ab0d4e07f422d822d0e821c6414b8a55026b1eb420240f78b52185c2fb85210b3a06ba036caf9193a2d5c64c806d193502ae3e085a908b626cc3a081fd00fe03dc15e80ab026a077c094c40502a2187207bc7c10b52185c22d89b30e8218842e884cd108e0b244f8805500fe0b6c37d8a5501d604a401586dd052a06f407b84470ff103de07b8d3682530154310807f034a00c468881290c16044c09e41fd8c42134c18184c9075616a438c89990bae165414b807f051e11644f883a300aa0be46bc81fc85f30a5c14a8311034a0b6c3fc84af06950ba60e281da83fb0a5c22c828f0b5214240fe89a8851f16a42eb859508b627c44e4807f05f20fca13cc4b7096611fc68b416982d21e12128cc8518a6094458341e78c0e06462bc861480cf019c0f3413382660642107c20f05d209e420a872b0e2a1c7c6dd84db051e0d72278c5710ab1110e69989fd0db1017e221805e833f10cc16580a0832f13840cf8513032e3462273c0c90e190fde2e383f689432274250888c858f10cc16380a087d3005c1f4415f83aa057a26bc3a10d0a0f8a268c45d0ad5131e44d82d3118500f601e8bc1007a246c5b844358f26070a1e2c49d078a048a1c6c5f7086a062a072c0e5061d080e290838c812308fc0488202845708ac28a44898b421222260c34f113112e60f1864109ad1286448889f094222821a8c2d3114d0cee476820d11da083c430416d8c160d4419d40678972019c0b68ac88973096c124826115ad12a638b86f0894315bc24843dd8cb20f74250449188e212ec24844a385ea20b224dc3350bb50bc630f82f08933031406385ce892f01241ef4489850e175a03ec4e702e601f21e3c051005e194a060c3c70805015e20d82af018217dc02b43cf9086171421943a785d20e9a18cc3cd09490bc6293822285bf168406282de848b09d436c83fe82370d241e740bf843a046a058c24505e1028e05c831880fb01f4051405780ae02fc058409582960252243c2af0b4e0cc2242c2c10a11120e4c689f289030ee429f446b829e129220ec863113a1b94434427f883a020203ec07d00fe09fa224c62f0a2900fe01f8449159d119e08586f91105117e6128aff04ba31fa22bc60d03e911562ed844d83d207bc14342e3858e0b8a031c3790bf2148c292806280132d6465f8c6d19722f6c220800919750c5622685fc80f701ec05780bb0629113e277898503151136102818a8893)))) (q (q (ReplayFast.packedGroup 6 0x259c072896480f301e40d6896e80f301e44f5890880f3225407b896712d202b447080ed0e4601e2056c89512d208c407b8967022e22f41a680ac822f22544b48231063a0d5c1bb834d039d01e6302807912b103de4b4889512de16a42c186e90bb22744484407980f22534304873711c203dc0de893c81cb03144b7407392de1624039808b86ae187203cc96f00e622540d6886f12d22424118834d015a22f403bc37706ae073a039c8e1112a01cc49883b700ee242437a837512d212e44ac4077912a046c3608429035a078c4b440738e5216244ac84710dd21bcc4848607004625a202bc57109f1014602b80e4800300043cc878100e601dc169805102520a42028c80b00a2081c10481e1041601d4045879e80eb0d5c224898680a30b4c4f5807900ea01cc03b828d0d5e118c09481e100a21c1408b87af10d61eaa094c0790d5e118c03a8073032501463d382d300e601dc14689eb06ae04a402886ab1b7601dc67288210fa21bdc1b88203102d01460398050825301cc1a3834d00a31ebc3db80c50c3a1bdc02887b0822f0d24173807300ee0b4c104818480f3045c3ae4051902e15b428c84c28003000408b807500f201cc3fe875d00a21fc4373870709b21c140ca87a702120ddc1ab896d1a6d014640581170eba00043fe807500f201cc274850f0fea11d446083228003202c00087a707822082000c80b02521f441b982ff022e014400086e28253045c3ae807500e6202c27081290daa118c3e78192825301d427f89eb0f75045e3a2880a814b162428a82c5035d022e06287a480a3029413b404d85de067a025c4430e49001602584170c5611dc4ee8d330cea022c073804b0e4a045c23b885b000a18243348128809711dc69986750096277404580e70c56143a025c08b02760014025804d077a11dc4ee86091a221634018404d8a36245c30489e28097012c0ec8d330cea04ec32888cd1419012e0ec813b013e01344c48733009501361e5847713ba34cc09d804d071604940bf8228809b045c1de800508ee248430480508097103428340058cea04ec04584770c3e18942f485f10bea1884313833f082e0a4c0028d571a66013402582aa809b187c3108293000a188c02681d90725088e63d8c9707322fd2110c4a500920c8210fc5c70549086624186e48363151c209416f8a920892096c2e70c061b1c249832b08de04b425b4003800606c40b74025804a2322108c1ef10d5083e0598768840708c40e741fd846202b2072c5211056080c3d480e481c333fc30e40d3819e03840698aa8804b00ac012833907d107de173834283bf146408d820d0ae2263a056c57105a6082c05641cf883e31220e6c10b0123083418488b101221b0a0e0c20d100906f6277850e836b13b417641af80ce238a02ac9eb08450136310804c8073015401c41a780aa08ea09ac6230a3e16c43f380db08ae0ac417a81348347068c2e08444834b160c0d0892311ce18542f58607132a0e0410389731216377435d86c7137622620d1c373086506860d089eb10e20d2443341a193d60d341a788d083230dcc16b82a882630d1c098417d84d2228a0bcc2090a2e109a0bbc3570edd05d610682d30cb609ca07bc3b50aea0834500811a81eb267c2f586f281db083425440d589d619e2062c0c509c2035428a40db8d961532062c0c501aa144a062c5830d5a036c06285a901da06b424c83a081db1d0c0db40db8d5a02f405c850a81ab16a42c180c50742172c1628066818b16a44f380d508aa031406a8521091e1bea062c0c50a420b542e988ce81ab2034062c583051e1e3a02cc577113a231410488e8802f005c0628069002e00dc1a380590876052c3af4059802e01640a58cb3072e300202cc0c5002e00dc07b8397022a05d409f811d072e05d413e839702ea03b402c824904ae09545688ac3164236b43d980d5155501661cb817501da0d3462f8adf17962e8406d805904d601d40e0836718c2270c3d982c318c503560e08075069a0afc12a8b23157a2c7422880f501aa1ada0bacbeb04aa2b1a07bcc5304aa2c1a062c0a1002f0d1c1c584230f8e00dc3288089018a10ec0a58017069a244a062c423068e0e2c19e8d130516228c1a38651068a06b430e86190b12160c2f5806f110205d425082df072102261b88088802f18741a2858900e2005c02287bd02ad00de1a380370ca228144cb82cb072234242c0801903b201c40ba4037868e05f40bc817708460bfc05082e518520a1407b875f006e1dbc58388250322374c0a5823d062e110406286b282ef0d1c0bb406985ca32ca01bc03718da07dc6428285042201a20c8c34704020c5c0a5876482f30d1c0be817904ca09840bb8c1c82fb33f42e34179868e05e467e8007068e090450282010ebe052c18b842282f30d1c579825b15a205de67e854082eb27ac1a381ce82bf13a41ec41458ed2056a029c05300e104a615d83c68233063c347880680c7018c4ca40ad815a172202bc17500ad041e239810b054d03963ed830e812311b41eb406d8a8e0f62033c50d00ce01b409481ad10de13b441f84e10122220447d8931126e046448a40918c5e0bbc0cb8d3680db019c286862f0d06198c28983e5012201b4061c35f0296054418d409187ca019c286862f0c56144c04880c30b0608ca061c0e90ed2054439d409180ce) (q (ReplayFast.packedGroup 6 0x74c008403d868e21bc17783710626013401e806f0ca204c409b403d807a028a036c0b5063e01bc0ad403d868e1f1c08a8d3b00f20bbc1b883130c4606c42a3803900da069c2f58607055e049c2d98cff007a02c448e85da826f005c437887281f30e2c07c412389d201e447389eb02e200140de81ad000e25cc4b8812308ea223c0ef89028247242c011889881f30e0402f895c818b17ec0ea80fd1a31025e23d818b02460c62039c073012d027e07d85470145025e06d80c4801b003406d8d108127042c04b407780ee3282047c6070c32189c2f9849f029e103a03bcc9f033a2bea025c16b03fd011e0e5893e807b02dc1b58144801b00ac17d8d1d03aa24fa002c9eb08ee182404780790386262438d8113068a1c9439e89fd0c4e05c401e80050b020f3403b89ad012612dc09b8139028e24fc023800d0a9e303a01ec1c30e3605c44c4860913c604e401e817b013d00f604781c3068a18244f181390e3605c423b873d13fa1c94464893f029203e44c480b7009600f442941c79836064456541c38c1211dc3f4408f88ee18240e18832807b023c4fa81910079070e00381bd89d225da0dbc45b002504461608182812f11c424a401b8222006c1d18096818b05c406241ab81b605c424f41a587ca12f2007c3b1001d067e230800e833b0fac007419987de003a0cac573001d064e2ba800e83230fd40074183897e142a0bdc4bf0a0d05e625f830082eb12fc0c14073883601ca0b8c4e300e505ae270807282bf005c4094119802e05e2068c0d10231057600b8a1682b3005c1384153802e09b2069c2d101a5016e00b84268003016c0004135869e05d2094c01708bd043600b82ea8173223443980b910d10416007825f04c604343cb4101876a003a07fc3fd056a003a07dc233001d03e60a389e281eb1b1c19440c7880e031a077c56f001d036e23c8072818f093c007407b857601ea062c26700e503061d9800e817f12ec00740bd801e13a443580950c9902ee454886911a607f447540b985fe0154414846708e611c4039867f1121028e32683ff001d0276326800e811b20340af851481030d6c4af407d8182280c4bb4077800a11dc31e406b875e0ed4201800e80c70edc007403787ce003a014c3e500d500460ae8504801f003c49b86070c2a15f449c400f801e001c49c400f926a003c440801710de155447d81fd046201dc459400f91b2220449a81df006d001e2c1801101ea06b4003800f08ca135a008c00f0b06031400883a108ba0a72008c1ad001e160c2d481dd00fa197424c85d6801f160c3748583022600a4007800714aa23342d48011018a1cfc30a861d0bde17ac1ab86dd027a018c32e807d04661a5449785970702017a031c00f000e160c2d481ad070500a62c185a9035a003c0038a55119a26d407a807d0cba1ae200ac39f04460e541cb8bee801f160c1f140078b0603142d88015000e00a42a6821d001d00a62c185b10a42147c0148081013a0ddc10e8063025206744d140818b0617ac30d80c5002a001c0404029802a001c2c185eb0c3617c4062802901030d540d240298b0616c41bb812902d610fc4d140078b0607fc01485eb0a42186c1ab80068053160c2d8854d1176087400389e7033210e415740158b0616c405f87f7002a188c1b9800713661c9c2908486802b160c05f80c5001f1c2c0d24007801e023400a80290bf2001a014c3730b061f9c062848508ba108421a4015818a160c3f38373002a00a42fc851f086900a61b987e70b62153409a823f070a150200ac015005202ec1408081017202f4284408d818a160c1b9800f0d5a028c2d886b9017a0232051c2350aca1174242408d801e0314356834b0b0616c435c80c7036d020621985f90bde07d413d81f0801f160c0d580070a66160c1b9800f032a070a007c00f081a1e441d0400f801e160c0d588bb094602041d2851081030e1c17a81f90b62160c06d854d06e6188c062815306da05c408280ff01f20bdc0cf82d913960a6415440078b060dcc3f3800704820bd421a40078b060dcc3f38007132e03bc0e140078b0616c42a680071176188c3f381f905ea183c29a824d01f6041408081db08220562007c583035622ec1df85b101b60dcc007867b060e0714258400f8b0606ac45d8839133e16c406d80810fce023400786510db206441c880a30325003e0d58839133e16c42c180db01021f9c0fc8307032605ec007408d8b0622ec1df85b1011a15320d5c5f9105a06ac385840c8357147c2c185b10d71067e03784ca833b1d8c36c41998b62148417e865d057a1d020cac5ef0c29064e1b986231416031427a401183561dd42a94001800200420c2c0010ea505fe00084fa827702bc3b44129843a154a092c3d30315045e05b8d8d07e1040e2a0821e81ef0e341e2849e81db14541c040e5816606740cc810303d5036606c8377038e08540f240d986ee086c32a40a992da0c5a044c0890715005e1a689eb068e005c3818912802f005c01bc9eb11f5005e05683e513d60d1c07283450c3201e448285ef120212ec0548037002e20dc18b8d3701b218bc0e98515172a316c5f0829f06be09540c68aaa81cb27ac1a788d2815b27ac48540798e6e04942f685ef093e18bc69b407392ca01cc03c89310b1225ba039c07309d2007c50a861c80e701e4498894d00e6) (ReplayFast.packedGroup 6 0x714115800f175e06e406840bf811a01240718b5c809302cc0468049015b00ac09e86090292186202ec02b011a0064016812b0ca226da024c05d00921944058404980560234009802f0032009c0e280ad014a125c2a381fb0092081202ec02b016602840468013005e006401381c5045602b405280eb005a07cc05f80c3006e2ff4024805c8187028460040bf811a03ac071802b01660284009802f0032009c0e2822b014a02e41cc8c8c817300dc1bf802d0056006400789b7025606ec05c80bf07322e2a05fc1bb01a20e645a940b9975a2ccc5b383db085603ca020cbb118b606ec15f832516be2e54020819f03090256600805d806e003c5fe8bef173a2fa402e8095048e2f9a000c0a117fe023407180eb00020e645aa40019726000466a800f817e2542000c03b0376023407581f3017210ac1ed8baf01e200040078399191102e60dd80f2815304140584013816602d41c480ad014a023407180a1005e00ac054814f002615e424b809b8162098c04d8cc3017e0e0412f874505c210b2058c0c31965004e04680a9029202b4309802b014a053c05980b50712038c05080b7005e17342c580b1101a14543a283db136205ac1a98013096a197405c80c3996200dc65540b987f22162058c0b7016609e428480f88153023400c80a501c6045c01680a1016e02cc01583450c3204f4303815702561d1428480a8815b029405080ff07b620344bb40a9816a353c0b680f8814b048c050851512ed0236046800712ee028443580a1101a0f6c051408d8142028c046806c814307bc036409d8d0625da04dc26300c61e5a04bc245054502060898080812b151c32b40498d6202d40248585048615e43aa40919942002c02a408b855e066a034c12306e616c419b83e101ee006410b8068811306544c04085805e08e203cc195032625f4035c1ad12f101a61b980e680b3089402c817d05ba071c01ac22500b205f416e8c1c804b226401a889d004a221c01e88690e8a01a2012c06b004a228c042809b014501ae035878309d60294451406b8b56228a012c9eb007a0ebc0128745017100961d7803d10d227ac439805509d6001403e821106160f4444880250ed220a444e806b0432218c06a887507160b94044810900f2262a044c005077606ac333846f02c605d449d85b917b612ac5cd4079842201f43c18339003201c405e86c108520ebc03589ef113e01de0d688a280d715b407d406990520bfc02a806b00d222341dc810b01720e3c30585e30c2a15b4229406b85fe01ac44683b913d602e2035c4e9000a2244451806b035a227c4f586010a321e0c17f805510e60b9c21b886303fe16b417280a501de14dc4ea80f50e2901a627489eb10e6228c03581ad113e10dc43181ff071601a2036c977000e25c40368193113101b64bb800712e200f4473806d00ee0ebc080894109de27ac0d6849d1132242c4b9846f004501de0368005007a239c4bb800712e227ac0d68899121625cc0e0872d046201d639184f080db00f447384c112ee001c4b8895100c601b444c820d039a214c279894109021c7c26e8401015901b64bb800712e22544031803d11ce248c44c800712e204cc0ae89730f9625d2026c19115f5011604b839a804323bc473800711d213a40d6804511b601ac475800711d227ac469805510d202ec01081ff0e2a10c446b4045835a23ac274807d0b56203404a886913d60f0c469823118b2316c0c88ada803722344f58901007a23744ab8007035a006c4a9403d86ae002a01ac0071145006e0ef8954802f005c0318090801721bc00d80170016226200dc00b12ee1c0c00d8c9700220e2a00dc86f0036002c1c0401b80221c0c4bb800b80160dfc050803510de006c1ad85410e06002c172879b002e312401cc231122500d6005886f00220b9400b834504be01e413180bf1945002e437801b0c3a002c008802d071600e42a38035160a06646594039801600b430c886f00220e2c64b80170bd2187403c801b007a049c01c809c807b0f641508035995e2c0c0c88cac80171c0c451800b002e325a005c70310de006c30c86070a8217bc2f5834501120e2c2068637068200f428a814b001614340eb8237008a00d44c140458e06228a01ec86f07160d041b886190bde065a00dc01b130e0ddc42f89df1a260e2c381804505ba18642f78317007a052c03a404585ba344c17287970ed6005c10582d3182d006e4378d13005a0d143b780a900ea01e430c812103de261c2ff862d0c5e0ddc02284f701460ebc026806d000e0f7c00d83d880db21bc689838b005a0b7401ec03d1145013612f8263017e12b2022ca09130d00f600b8af91842097463c402d86ae026c016837902ee0474061806f01ca04ba016c02d00de01c402280a8805b0d1407480b7016600b41a5818302d61452016c0e90166026c0088513005a05043e4886f00220e2c1c0805f1092223c00b88f2805b03a428980b3015e026c43780110716055c362813d005a0bcc06c8317044e001c21688fd10a10046045886f007a0d5c008403d86e20bbc43783571a760c4c01e8545009a0dc41778d370c46065c318403d86e20bbc69b806d032e01e4311837106ae038445783d905de34dc01e8515029601da036c37105de0d5c189886f1a7601360368432807b00f41a3886f0023264c3e38141027e))) (q (ReplayFast.packedGroup 6 0x440f481ab077601042fd8d190c5a00b424d81830d0500b64f588cd03b5003e091801f0b16003c4358976803f004c3118007003a0bb403440018246013c11084a500021da2009c9eb00260e044358013070213a4017802d001e004c1c0800509d21434333801f002206ac0c180c919ee0134172858b0486027c01f401f81f6013c00f402d800a004c1c0800f0f36001c3cb80ef0a3200f41b1825f0c020b9400880bd041a06ac1d7800b0a7611d438a836911f1004e1c58031002621ac002802d12b900c6002802d006221ac4ae4031824600be0048011094900b61c58031005a07bc026802f0012028a016c031071600b401980090027013400940338246001424e80db02e6017a018c38b10d625dc018812300da1bcc2f6849f00aa017a018c977071600140b9834b01b605c40d5849d0052014c00940298b120722005c81b0a7900261de807d002206ac091849f0bda1bcc00e83cd08fa00f41e5807b006201fc0f98283001601344f5846f000a122c1d7800f001218542b68029071600cc27b81d102e6060c0f680c90896139c39882430546081c04589b91906228c03c82b70566315a03cc0d304a2069437e817f12fa14fc0c481bf02c2059403c8ab88067048c24f85ed0de60272014c123093e17b431686f3018a14e44bb4009877a01f400881ab0246127c2f686f3003a0f3423e803d079601ec018807f0a5e05e44f585fb0bee17cc23780050916003c04380830c620dcc1bd861507161cc40ba856d0546033c0198207005219241d6808b034a0022045c79b0f2e097c4778601074e20ea043c1230b8e032c18a408380fa0044091849f0bda1bcc00e85f301061a8c39840838022048c24f85ed0de6007423e804d13d60aa41b9837b04fa020c55a8aa7031a2b02041c38b096a2c1203fc1230022127c1de85ed0de600742fb81ab00fa003c0db808a80f3033c01980290c86191434f8db31aca021c595810f01e22cbc59882b91bf900e601c821880e700e405d4071807204b2037c03903ed019e01c856880bb00e423340598072220a005c147001501560a1800a809f053c005404d82a2002a024c6130015011e01c8308804300e4193400f801605342ab85810af2003c0238647060a0084091849f00920c82023c00b0042048c0a684a48043002c00785570b0205442bc83d9014500460a6800a801f00f400580110aae16041ce800f06aa07bc1c58363005d003e005839d001e0d542ab80110b020e2c17281ef005d003e00580390aae15e4007802100220e7400d84eb0b0205442b683550716011c00983af096a07343cb4011873a002c2ab8581002205442bc857d01aa0162010c5570afa1d144bb400f80160d54005803d0aae023c09185810af215f42b6814d003a008424f84a50cf20d9403d807f024a0ebc14d81a9139a08bc1c5802f05ca0d8c3cb820d03821a6c0ac8c2d0322003a024c04f00fd011e005851502a2028a021c00b02460fec23540418016048c24f847d094a06ac002835503a6011c07e820f02a9008603e80af00020ce200ec01d061625da00ec00b06aa244c4658041114600f40108209098a1b0442e818100c2252403e8035003a01e201ac03911461314360869d00820824173803d0232338c4c081e7006a25f40cc821880830b4c451403b8b0e035a01cc347001500de1b98111009500be00987690161009e091849e802b038c02187450131002e0138703002a269c0058055004a277c2e38c4900722602013c00b00aa328c04880150016015401b802f0eea327a00accfd002a009c0038980804f009c30e856d001600544758055004a162c4bc86190bde182c48789c712fe019c16988c703460e2c3cd8c96804f00543818980802b187400a8025001601540138c490462017200ac025001601540138c490462010405a8703002a012401d4027808202d40058055004a0b3402680070e06186430580df04821504323801900e2009c094404d801601540268c7a80cf002c02a8c7a809b010416589df048208042a0800b004a05f4416804d0b0e25f447780831259013600c80b5001601540128071025201260268090808301040248025001601546248231002a01764ef8912802b01940058055004a001c381861900f201b430588d3121a083409a88ab0b5a176c0338c23014e0d7c00a4049804a002c02a8c49139e2bea020c9df048500ee21d806f021900be0268ca2805b048c002842e804f2bec0cc8c9e802732c465981911609003e646825d185d00060f9802f0056009c00c80b5016602dc06680a1011a00b407580e3001e001c0d6816913d619441218013029e052401d8497013602c40e2822b0002025405c80408077023400c800f016e004c0a4814f13d61944017800701c60284059802b004e00141ee886b035606cc284893f06a60ba425a805f1091004e00781ad016e023407580b513d6090c328800701c600b405080b300560d1430c85ed0bde17ac00981230c7e21ac24e85090c8e16ac2ed85cf040a01cc112893f03fe03b40d08c4911e6153a009c08d001e028401580b313d60d1409e81570ca200bc003849700ba02a2007c9eb014201245ff808d014a004c02e8049172602fc01d801901660284056835903e6063c007836f02ce31d2007c0bf011a0294009805d00922e4c00c80b3014202b4015802f004e) (q (ReplayFast.packedGroup 5 0x27ac4bc890f004a018c173811b041a064c0af86c1007225fc21488c70c3e12043a68944800b00540058005002200240018856800300044aa4011801600442ab857d10b9004600a800982160024012400b92fa01ac001c003002e002c003885c8007004401289eb001616c4009855506f6040c00c8231000606d40364019801627ac00389128017006400b800b0e8a215200cc00b12e1005e00b8015004a00444f58019122600042d8800f0092061c00d810b0aaa180c118805900de1aec411868906e601444c1851d092601c42054019802e002c4be40178002006c00a810b004a0044005800713d62434301823100b201bc35d86c30f2e34a4236897101aa012c4a181070fe6030428e86f3075225ea008c0250032005c007856d002a037400e801113d620da00ec001002a0064104801b0216011c360869d13d6005c007856d05a6338c48940199196005e0058007118a002c0088007002a27ac00b8589121a0b4c1048007098a1b0442a818100c225c41998942802f27ac0058015032a001c06e890c802327ac0128015002e244c007856d0021005e00580070e8a25c2005c00513d6005400b810b001620dc00587451215005e00a802500ae0054012820d0e3e1374023400b802a009428c8571041a002c0118231041a180c246806700e900560128015000e23ba00ac8e911de00040d688eb0a32005446e8063032614dc0d688eb002a27ac4698603046214640c98424802b00540d6865f00e500562c487290b5a239c32f86151a6a0ccc0d785ef0e8a1014053845d0052013400a80370a2a0d8c12988fd1061004e0038587001f00f4477800112ae18543038113001e00340128961130225f42388022801f0004006800f0b6225dc08986150e7e17a42f58207036a22ec00d83af0a7a1b0c236896101262172007c97702fa0034173802503ce232c104805b0d821a7400b800f00ca054a007c02511960824063802513d6079c01e800d0c2a17fc2f782dd05ce14f435d86c7002e0084007862d02de092c4ce8688801f003429e86bb0d8e00f430a85ff05ce079c2f48013004a0224007801700422524006853d0d8206040be89eb1196018434487e110b9005e01282311301004e0f38025001a2604008c0dd1195003e01d8879079217dc2f58361018d00364f589128013064c00b4005803600060028001009e009a000c001080a000407d40058c76000609180050086013c000813b09490016091801f13d600f402480130c460014007807d0de6007403d8373008a006401580850f7a002400680108013047c109800902a900464f586510156025a007c06d001e0c2c009800510d6) (ReplayFast.packedGroup 2 0x2835b0006001c002800112f225cc01e80151302162432f80810666243c2388945077201743a28856800700f400140078026001601e8003000a001c00785791301001600481ad12fa002403b8005002a002c007856d12ee1d6c46580350019002e007856d1306271c00640098006000400280150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22623 : (runProg 6 (evenMask 217) (s22623,get4 s22623 0) p22623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h35 h64 h76 h84 h85 h96 h99 h104 h108 h124 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s22623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4651 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z6284,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R (R Z7470 u35 35) u99 99) u108 108),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u57 Z3032 57)⟩,⟨⟨Z247,(R (R (R Z5137 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1049,Z6600,Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z7696,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3455⟩,⟨⟨(R u65 Z428 65),(R (R Z5472 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z6847,Z1302,Z1302⟩,Z2434,Z3733⟩,⟨⟨Z649,(R (R (R Z5867 u56 56) u63 63) u127 127),Z649,Z649⟩,⟨(R u32 Z1554 32),Z7082,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u124 Z2700 124),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4727 u56 56) u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z6356 u85 85),Z910,Z910⟩,⟨Z1919,Z7522,Z1919,Z1919⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1121,Z6713,Z1121,Z1121⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z7749 u35 35) u99 99) u104 104),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3519⟩,⟨⟨(R u76 Z480 76),(R (R Z5565 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1347,(R Z6879 u108 108),Z1347,Z1347⟩,(R u121 Z2538 121),Z3784⟩,⟨⟨Z687,Z6020,Z687,Z687⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z7223 u108 108),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u126 Z2800 126),Z4299⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z6432 u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z7582,Z1969,Z1969⟩,Z3328⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z6772 u35 35) u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R (R (R Z7798 u35 35) u99 99) u104 104),Z2310,Z2310⟩,Z3568⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,Z6932,Z1391,Z1391⟩,Z2589,Z3866⟩,⟨⟨(R u7 Z719 7),Z6112,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z7302 u104 104),Z1743,Z1743⟩,Z2855,Z4386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5069 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,(R Z6516 u104 104),Z984,Z984⟩,⟨Z2031,(R Z7628 u108 108),Z2031,Z2031⟩,Z3390⟩,⟨⟨(R u7 Z344 7),(R (R Z5396 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u96 96),Z6816,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2377 126),(R (R Z7844 u104 104) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3666⟩,⟨⟨Z603,(R (R (R Z5815 u56 56) u63 63) u127 127),Z603,Z603⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7020 u35 35) u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2657,(R Z4123 u84 84)⟩,⟨⟨Z758,Z6200,Z758,Z758⟩,⟨Z1763,(R (R (R Z7379 u35 35) u99 99) u108 108),Z1763,Z1763⟩,(R u57 Z2945 57),(R Z4543 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4670 u48 48) u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z6300,Z875,Z875⟩,⟨Z1871,(R Z7481 u104 104),Z1871,Z1871⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨Z269,(R (R Z5150 u48 48) u84 84),Z269,Z269⟩,⟨Z1082,(R (R Z6644 u35 35) u99 99),Z1082,Z1082⟩,⟨Z2131,(R Z7707 u104 104),Z2131,Z2131⟩,Z3470⟩,⟨⟨Z440,(R (R Z5487 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z6856 u35 35) u99 99),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2452 u127 127),Z3750⟩,⟨⟨Z653,Z5964,Z653,Z653⟩,⟨(R Z1600 u96 96),(R (R (R Z7111 u35 35) u85 85) u99 99),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u124 Z2709 124),Z4206⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),Z6380,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1923,(R Z7535 u108 108),Z1923,Z1923⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z310 7),(R (R Z5207 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1126 u85 85),(R Z6726 u104 104),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2193,(R Z7761 u104 104),Z2193,Z2193⟩,Z3525⟩,⟨⟨Z486,(R Z5581 u56 56),Z486,Z486⟩,⟨Z1364,Z6892,Z1364,Z1364⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨Z699,Z6044,Z699,Z699⟩,⟨(R u65 Z1703 65),(R Z7261 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2809 126),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5022 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,(R Z6456 u85 85),Z972,Z972⟩,⟨(R Z1976 u104 104),(R (R Z7590 u35 35) u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3355⟩,⟨⟨(R u71 Z332 71),(R (R Z5309 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6793,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2323,(R (R Z7808 u104 104) u108 108),Z2323,Z2323⟩,Z3574⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5751 u56 56) u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u32 Z1395 32),(R Z6941 u104 104),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2605,Z3918⟩,⟨⟨(R u7 Z725 7),Z6136,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z7325 u35 35) u99 99),Z1750,Z1750⟩,(R Z2873 u127 127),Z4405⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z989,Z6536,Z989,Z989⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R (R Z7636 u35 35) u85 85) u99 99),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),(R (R Z5407 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z6822 u35 35) u85 85) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2386 126),Z3679⟩,⟨⟨Z621,(R (R Z5831 u63 63) u127 127),Z621,Z621⟩,⟨Z1496,Z7054,Z1496,Z1496⟩,(R Z2664 u99 99),(R Z4144 u84 84)⟩,⟨⟨(R u76 Z791 76),Z6224,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1830,(R (R Z7416 u35 35) u99 99),Z1830,Z1830⟩,(R u121 Z2954 121),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4683 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,Z6316,Z885,Z885⟩,⟨Z1893,Z7499,Z1893,Z1893⟩,(R u121 Z3060 121)⟩,⟨⟨Z286,(R (R (R Z5164 u63 63) u84 84) u127 127),Z286,Z286⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6660 u108 108),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7717 u35 35) u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R Z464 u12 12),(R (R Z5505 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1331,(R (R Z6863 u35 35) u99 99),Z1331,Z1331⟩,(R (R Z2504 u104 104) u128 128),Z3757⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5980,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z7145 u35 35) u99 99),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R Z2740 u54 54) u61 61),Z4231⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4951 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z6396,Z926,Z926⟩,⟨Z1931,(R (R Z7549 u35 35) u99 99),Z1931,Z1931⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨(R u71 Z319 71),(R (R Z5234 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z6735,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z7777 u35 35) u99 99) u104 104),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3534⟩,⟨⟨(R Z515 u12 12),(R (R Z5686 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R Z6905 u85 85),Z1375,Z1375⟩,Z2556,Z3823⟩,⟨⟨Z703,Z6060,Z703,Z703⟩,⟨Z1713,(R (R (R Z7274 u35 35) u99 99) u108 108),Z1713,Z1713⟩,(R u126 Z2816 126),Z4347⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5039 u48 48) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z6476 u85 85) u104 104),Z976,Z976⟩,⟨(R u7 Z1987 7),(R (R Z7598 u35 35) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R Z5320 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z6802 u108 108),Z1182,Z1182⟩,⟨Z2332,(R (R (R Z7819 u35 35) u99 99) u108 108),Z2332,Z2332⟩,Z3593⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1423 76),(R Z6976 u85 85),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2611 u122 122),Z4082⟩,⟨⟨(R u71 Z740 71),Z6168,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R (R (R Z7336 u35 35) u85 85) u99 99),Z1755,Z1755⟩,Z2908,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5095 u48 48) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z994,Z6568,Z994,Z994⟩,⟨(R u57 Z2086 57),(R (R (R Z7672 u35 35) u85 85) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428⟩,⟨⟨(R u1 Z389 1),Z5420,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z6833,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2393 126),Z3696⟩,⟨⟨Z631,(R (R (R Z5842 u48 48) u63 63) u127 127),Z631,Z631⟩,⟨(R u126 Z1533 126),(R Z7063 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2670,(R Z4167 u84 84)⟩,⟨⟨(R Z808 u96 96),Z6244,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1834,(R Z7440 u108 108),Z1834,Z1834⟩,(R u121 Z2958 121),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4711 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R Z6336 u108 108),Z899,Z899⟩,⟨Z1903,(R (R Z7515 u35 35) u99 99),Z1903,Z1903⟩,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩,⟨⟨Z295,(R (R (R (R Z5177 u48 48) u63 63) u84 84) u127 127),Z295,Z295⟩,⟨Z1114,(R Z6684 u104 104),Z1114,Z1114⟩,⟨Z2171,(R Z7736 u104 104),Z2171,Z2171⟩,Z3505⟩,⟨⟨Z472,(R (R Z5550 u63 63) u127 127),Z472,Z472⟩,⟨(R Z1339 u122 122),(R (R Z6867 u35 35) u99 99),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z680,Z5996,Z680,Z680⟩,⟨(R u32 Z1614 32),(R (R Z7157 u35 35) u99 99),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2767 u85 85),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4968,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z6412,Z943,Z943⟩,⟨Z1955,(R Z7572 u85 85),Z1955,Z1955⟩,Z3322⟩,⟨⟨(R u71 Z324 71),(R Z5278 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z6755,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7783 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3551⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5706 u56 56) u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1385,Z6923,Z1385,Z1385⟩,(R (R Z2582 u54 54) u58 58),Z3833⟩,⟨⟨(R u7 Z710 7),(R Z6084 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z7293,Z1729,Z1729⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5051 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z6496,Z980,Z980⟩,⟨(R u71 Z2018 71),(R (R (R Z7613 u35 35) u99 99) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R (R Z5362 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z6808,Z1224,Z1224⟩,⟨Z2344,(R (R (R Z7826 u35 35) u99 99) u104 104),Z2344,Z2344⟩,Z3611⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5795 u63 63) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1447,(R Z7005 u108 108),Z1447,Z1447⟩,(R Z2637 u35 35),(R Z4110 u56 56)⟩,⟨⟨(R u71 Z748 71),Z6184,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R (R Z7363 u35 35) u99 99),Z1759,Z1759⟩,(R Z2926 u128 128),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5128 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z6584 u104 104),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z7688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R u65 Z418 65),(R (R Z5430 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6839,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2423 u48 48),Z3715⟩,⟨⟨Z641,(R (R Z5856 u63 63) u127 127),Z641,Z641⟩,⟨(R u126 Z1545 126),Z7073,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u124 Z2694 124),(R (R Z4178 u56 56) u84 84)⟩,⟨⟨(R u1 Z823 1),Z6260,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R (R Z7454 u35 35) u99 99),Z1838,Z1838⟩,(R u121 Z2962 121),Z4635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4659 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z6288,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z7471 u35 35) u99 99),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u57 Z3033 57)⟩,⟨⟨Z261,(R Z5138 u84 84),Z261,Z261⟩,⟨Z1076,(R (R Z6604 u35 35) u99 99),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z7698 u35 35) u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456⟩,⟨⟨(R u65 Z430 65),(R Z5474 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6848,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2448 u127 127),Z3738⟩,⟨⟨Z650,(R (R (R Z5870 u56 56) u63 63) u127 127),Z650,Z650⟩,⟨(R Z1579 u63 63),(R (R Z7088 u35 35) u99 99),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u124 Z2703 124),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4728 u56 56) u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z6360,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1920,(R (R Z7524 u35 35) u99 99),Z1920,Z1920⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5191 u56 56) u63 63) u84 84) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u85 85),Z6715,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z2187 u122 122),(R (R (R Z7750 u35 35) u99 99) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3521⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1349,(R Z6880 u108 108),Z1349,Z1349⟩,(R u121 Z2541 121),Z3786⟩,⟨⟨Z689,Z6028,Z689,Z689⟩,⟨(R u65 Z1692 65),(R (R Z7241 u35 35) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2803 126),(R Z4302 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5011 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z6440,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u104 104),(R Z7584 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R Z5300 u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z6775 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7799 u35 35) u99 99) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R u76 Z575 76),(R (R Z5742 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,(R Z6934 u85 85),Z1392,Z1392⟩,Z2596,Z3868⟩,⟨⟨(R u7 Z720 7),Z6116,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z7303 u108 108),Z1744,Z1744⟩,Z2857,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R Z6520 u108 108),Z986,Z986⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z7629 u108 108),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,Z3412⟩,⟨⟨(R u71 Z361 71),(R Z5397 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6817,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u126 Z2380 126),Z3671⟩,⟨⟨Z609,(R Z5818 u48 48),Z609,Z609⟩,⟨Z1476,(R (R Z7021 u35 35) u99 99),Z1476,Z1476⟩,(R Z2660 u99 99),(R Z4126 u84 84)⟩,⟨⟨(R u32 Z761 32),(R (R Z6208 u35 35) u99 99),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1764,(R (R Z7381 u35 35) u99 99),Z1764,Z1764⟩,(R u57 Z2946 57),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4671 u48 48) u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z6304 u85 85),Z877,Z877⟩,⟨Z1879,Z7490,Z1879,Z1879⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨Z270,(R Z5151 u84 84),Z270,Z270⟩,⟨Z1088,(R (R Z6648 u35 35) u99 99),Z1088,Z1088⟩,⟨Z2136,(R (R (R Z7713 u35 35) u99 99) u104 104),Z2136,Z2136⟩,Z3471⟩,⟨⟨Z459,(R (R (R Z5493 u48 48) u63 63) u127 127),Z459,Z459⟩,⟨Z1322,(R Z6858 u104 104),Z1322,Z1322⟩,(R Z2453 u127 127),Z3753⟩,⟨⟨Z654,Z5968,Z654,Z654⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z7121 u35 35) u99 99),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2715 u84 84),Z4211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4929,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z6384 u104 104),Z915,Z915⟩,⟨Z1924,(R (R Z7539 u35 35) u99 99),Z1924,Z1924⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z5221 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u85 85),(R Z6727 u108 108),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2196,(R (R Z7769 u35 35) u99 99),Z2196,Z2196⟩,Z3527⟩,⟨⟨Z491,(R (R Z5583 u63 63) u127 127),Z491,Z491⟩,⟨Z1365,(R (R Z6894 u35 35) u99 99),Z1365,Z1365⟩,(R u121 Z2548 121),Z3806⟩,⟨⟨Z700,Z6048,Z700,Z700⟩,⟨(R u65 Z1704 65),Z7262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2812 126),Z4331⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5029 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z6460 u85 85),Z973,Z973⟩,⟨Z1977,Z7591,Z1977,Z1977⟩,Z3357⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5311 u56 56) u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z6795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2325,(R Z7810 u104 104),Z2325,Z2325⟩,Z3575⟩,⟨⟨(R u76 Z583 76),(R Z5761 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1396,(R Z6942 u108 108),Z1396,Z1396⟩,(R Z2607 u122 122),(R Z4050 u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R Z6144 u35 35) u99 99),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,(R Z7328 u108 108),Z1752,Z1752⟩,(R Z2875 u127 127),(R Z4411 u56 56)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5088 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z990,(R (R Z6544 u35 35) u99 99),Z990,Z990⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7637 u85 85),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3424⟩,⟨⟨(R u71 Z366 71),(R (R Z5411 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z6823 u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2388 126),Z3689⟩,⟨⟨Z623,(R Z5832 u56 56),Z623,Z623⟩,⟨(R Z1497 u85 85),(R Z7056 u85 85),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R Z2665 u99 99),(R Z4146 u84 84)⟩,⟨⟨(R u76 Z795 76),Z6232,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1831,(R Z7419 u108 108),Z1831,Z1831⟩,(R u121 Z2955 121),(R Z4578 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4684 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R (R Z6324 u35 35) u99 99),Z887,Z887⟩,⟨Z1894,(R (R (R Z7505 u35 35) u85 85) u99 99),Z1894,Z1894⟩,(R u124 Z3106 124)⟩,⟨⟨Z289,(R (R Z5165 u48 48) u84 84),Z289,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),Z6664,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7723 u104 104) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5507 u56 56) u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u122 122),(R (R (R Z6864 u35 35) u99 99) u104 104),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3763⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5984 u85 85),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R (R (R Z7153 u35 35) u99 99) u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2744 u54 54) u61 61),Z4239⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z6400,Z938,Z938⟩,⟨Z1937,(R Z7567 u85 85),Z1937,Z1937⟩,Z3318⟩,⟨⟨(R u71 Z320 71),(R (R Z5257 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z6737,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z7778 u35 35) u99 99) u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3545⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5692 u48 48) u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R (R Z6910 u35 35) u99 99),Z1376,Z1376⟩,Z2560,Z3824⟩,⟨⟨Z704,Z6068,Z704,Z704⟩,⟨Z1723,(R (R Z7275 u35 35) u99 99),Z1723,Z1723⟩,(R u126 Z2818 126),Z4348⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5041 u48 48) u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R Z6484 u85 85),Z977,Z977⟩,⟨(R u7 Z1992 7),(R Z7601 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),(R (R Z5326 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1193 32),Z6804,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2336,(R (R Z7821 u35 35) u99 99),Z2336,Z2336⟩,Z3594⟩,⟨⟨(R u76 Z593 76),(R (R Z5778 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u124 Z1424 124),(R (R Z6985 u35 35) u99 99),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R Z2612 u122 122),Z4086⟩,⟨⟨(R u71 Z742 71),Z6172,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z7337 u85 85),Z1756,Z1756⟩,Z2911,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z996,Z6572,Z996,Z996⟩,⟨(R u57 Z2089 57),(R Z7676 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430⟩,⟨⟨(R u1 Z392 1),Z5423,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z6835 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2394 126),Z3707⟩,⟨⟨Z632,(R (R (R Z5846 u48 48) u63 63) u127 127),Z632,Z632⟩,⟨(R u126 Z1535 126),(R Z7064 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2676,(R Z4168 u84 84)⟩,⟨⟨Z811,(R Z6248 u85 85),Z811,Z811⟩,⟨Z1835,Z7444,Z1835,Z1835⟩,(R u121 Z2959 121),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z6340,Z907,Z907⟩,⟨Z1905,(R Z7517 u104 104),Z1905,Z1905⟩,(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩,⟨⟨Z296,(R (R Z5180 u56 56) u84 84),Z296,Z296⟩,⟨Z1116,(R Z6688 u104 104),Z1116,Z1116⟩,⟨Z2180,(R Z7737 u108 108),Z2180,Z2180⟩,Z3509⟩,⟨⟨Z476,(R Z5552 u48 48),Z476,Z476⟩,⟨(R Z1340 u122 122),(R (R Z6868 u35 35) u99 99),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z681,(R (R Z6004 u35 35) u99 99),Z681,Z681⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7179,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R Z2769 u85 85),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4971,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z6416,Z961,Z961⟩,⟨Z1957,(R Z7575 u85 85),Z1957,Z1957⟩,Z3323⟩,⟨⟨(R u71 Z325 71),Z5288,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z6757 u35 35) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R (R Z7787 u104 104) u108 108),Z2244,Z2244⟩,Z3563⟩,⟨⟨(R u76 Z529 76),(R (R Z5716 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1388,(R (R Z6925 u35 35) u99 99),Z1388,Z1388⟩,(R Z2584 u58 58),Z3835⟩,⟨⟨(R u7 Z713 7),Z6092,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z7295 u85 85),Z1739,Z1739⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5053 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z6500,Z981,Z981⟩,⟨(R u71 Z2019 71),(R (R (R Z7614 u35 35) u99 99) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R (R Z5372 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z6811 u35 35) u99 99),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2345,(R (R (R Z7828 u35 35) u99 99) u108 108),Z2345,Z2345⟩,Z3613⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5798 u48 48),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1461,(R (R Z7009 u35 35) u99 99),Z1461,Z1461⟩,Z2643,(R Z4111 u56 56)⟩,⟨⟨(R u71 Z749 71),(R Z6188 u85 85),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R Z7366 u108 108),Z1760,Z1760⟩,(R (R Z2928 u104 104) u128 128),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5130 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z6588 u108 108),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R (R Z7690 u35 35) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R (R Z5453 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z6841 u35 35) u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2425 u48 48) u63 63),Z3716⟩,⟨⟨Z644,(R (R Z5859 u63 63) u127 127),Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z7075 u35 35) u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2695,(R (R Z4179 u56 56) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z6268 u35 35) u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,(R Z7457 u108 108),Z1860,Z1860⟩,(R u121 Z2963 121),(R Z4639 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4663 u48 48) u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z859 u85 85),Z6292,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z7472 u35 35) u99 99),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨Z267,(R Z5142 u84 84),Z267,Z267⟩,⟨Z1077,(R (R Z6632 u35 35) u99 99),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z7701 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3458⟩,⟨⟨(R u65 Z431 65),(R (R Z5480 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z6849 u35 35) u99 99),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2450 u127 127),Z3739⟩,⟨⟨Z651,Z5956,Z651,Z651⟩,⟨Z1590,Z7096,Z1590,Z1590⟩,Z2704,Z4191⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4904 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z912 u84 84),Z6368,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1921,(R Z7527 u108 108),Z1921,Z1921⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z308 7),(R Z5201 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u85 85),Z6716,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7752 u35 35) u99 99),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3522⟩,⟨⟨(R u76 Z482 76),(R (R Z5576 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,Z6887,Z1358,Z1358⟩,(R u121 Z2542 121),Z3789⟩,⟨⟨Z692,Z6036,Z692,Z692⟩,⟨(R u65 Z1694 65),(R (R Z7250 u35 35) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2806 126),(R Z4303 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5014 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z6448,Z969,Z969⟩,⟨(R Z1974 u104 104),Z7586,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3352⟩,⟨⟨(R u71 Z330 71),(R (R Z5302 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z6786 u35 35) u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7801 u35 35) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R u76 Z577 76),(R (R Z5746 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,Z6937,Z1393,Z1393⟩,Z2599,Z3875⟩,⟨⟨(R u7 Z722 7),(R Z6124 u85 85),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z7308 u85 85),Z1746,Z1746⟩,Z2864,(R Z4393 u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5076 u84 84),Z141,Z141⟩,⟨Z987,Z6524,Z987,Z987⟩,⟨(R Z2052 u48 48),(R Z7633 u85 85),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3413⟩,⟨⟨(R u71 Z362 71),(R Z5398 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6818 u85 85),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u126 Z2382 126),Z3674⟩,⟨⟨Z615,(R (R (R Z5822 u48 48) u63 63) u127 127),Z615,Z615⟩,⟨Z1479,(R Z7029 u104 104),Z1479,Z1479⟩,(R Z2662 u99 99),(R Z4127 u84 84)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6212,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1818,(R Z7390 u104 104),Z1818,Z1818⟩,(R u57 Z2947 57),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4679,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,Z6308,Z879,Z879⟩,⟨Z1885,Z7491,Z1885,Z1885⟩,(R u121 Z3058 121)⟩,⟨⟨Z271,(R (R (R Z5156 u63 63) u84 84) u127 127),Z271,Z271⟩,⟨(R Z1097 u30 30),(R (R Z6652 u35 35) u99 99),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2145,(R (R (R Z7714 u35 35) u99 99) u108 108),Z2145,Z2145⟩,Z3472⟩,⟨⟨(R Z461 u12 12),(R (R Z5498 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1325,(R Z6859 u108 108),Z1325,Z1325⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3754⟩,⟨⟨Z657,Z5972,Z657,Z657⟩,⟨(R (R Z1602 u96 96) u127 127),Z7126,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2719,Z4212⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4936 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),(R Z6388 u108 108),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1925,(R (R (R Z7547 u35 35) u99 99) u104 104),Z1925,Z1925⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z317 7),Z5224,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,Z6732,Z1128,Z1128⟩,⟨(R Z2210 u35 35),(R Z7771 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3531⟩,⟨⟨Z493,(R (R (R Z5585 u56 56) u63 63) u127 127),Z493,Z493⟩,⟨Z1372,(R Z6897 u108 108),Z1372,Z1372⟩,(R u121 Z2550 121),Z3808⟩,⟨⟨Z701,Z6052,Z701,Z701⟩,⟨(R Z1706 u99 99),(R (R Z7265 u35 35) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 Z2813 126),Z4340⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5036 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R (R Z6468 u35 35) u85 85) u99 99),Z974,Z974⟩,⟨(R u7 Z1981 7),(R Z7593 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3359⟩,⟨⟨Z334,Z5313,Z334,Z334⟩,⟨(R u71 Z1174 71),Z6796,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2326,(R Z7813 u108 108),Z2326,Z2326⟩,Z3589⟩,⟨⟨(R u76 Z584 76),(R (R Z5767 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u32 Z1399 32),(R Z6947 u85 85),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2608 u122 122),(R Z4052 u84 84)⟩,⟨⟨(R u71 Z736 71),Z6148,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,Z7329,Z1753,Z1753⟩,(R Z2876 u127 127),(R Z4412 u56 56)⟩⟩,⟨⟨⟨Z164,(R Z5090 u84 84),Z164,Z164⟩,⟨Z991,Z6548,Z991,Z991⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z7656 u85 85) u108 108),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3425⟩,⟨⟨(R u71 Z368 71),(R (R Z5414 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),Z6829,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2390 126),Z3690⟩,⟨⟨Z625,(R (R Z5834 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1498 u85 85),Z7059,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2666,(R Z4150 u84 84)⟩,⟨⟨(R u76 Z797 76),Z6236,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1832,(R Z7428 u85 85),Z1832,Z1832⟩,(R u121 Z2956 121),(R Z4579 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4698 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,Z6328,Z895,Z895⟩,⟨Z1895,(R Z7506 u85 85),Z1895,Z1895⟩,(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩,⟨⟨Z293,(R (R (R Z5171 u63 63) u84 84) u127 127),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z6672,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7725 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u76 Z469 76),(R (R Z5531 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u122 122),(R (R (R Z6865 u35 35) u99 99) u108 108),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3775⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5988,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R (R (R Z7154 u35 35) u99 99) u108 108),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2757,(R Z4243 u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4959 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z6404 u85 85),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7568 u85 85),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3319⟩,⟨⟨(R u71 Z321 71),(R (R Z5267 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z6741 u35 35) u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u108 108),(R (R Z7779 u35 35) u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3547⟩,⟨⟨(R u76 Z520 76),(R (R Z5697 u63 63) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1378,Z6918,Z1378,Z1378⟩,Z2576,Z3825⟩,⟨⟨Z705,(R (R Z6076 u35 35) u99 99),Z705,Z705⟩,⟨Z1724,(R (R Z7276 u35 35) u99 99),Z1724,Z1724⟩,Z2825,(R Z4358 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5046 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z978,(R Z6488 u85 85),Z978,Z978⟩,⟨(R u7 Z1993 7),Z7602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨(R u7 Z338 7),(R Z5333 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z6806 u85 85),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2339,(R (R (R (R Z7823 u35 35) u99 99) u104 104) u108 108),Z2339,Z2339⟩,Z3595⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5782 u63 63) u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z6987 u104 104),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,Z2613,Z4100⟩,⟨⟨(R u71 Z745 71),Z6176,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R (R Z7346 u35 35) u99 99),Z1757,Z1757⟩,Z2917,Z4469⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R (R Z6576 u35 35) u99 99),Z1025,Z1025⟩,⟨(R u57 Z2095 57),(R (R (R Z7678 u85 85) u104 104) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),Z5427,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z6837,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2396,Z3710⟩,⟨⟨Z635,(R (R (R Z5849 u48 48) u63 63) u127 127),Z635,Z635⟩,⟨(R u126 Z1536 126),Z7068,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2682,(R Z4172 u84 84)⟩,⟨⟨(R u1 Z814 1),Z6252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R (R Z7446 u35 35) u99 99),Z1836,Z1836⟩,(R u121 Z2960 121),(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4720 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z6344,Z908,Z908⟩,⟨Z1911,(R Z7518 u108 108),Z1911,Z1911⟩,(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩,⟨⟨Z297,(R (R (R Z5182 u63 63) u84 84) u127 127),Z297,Z297⟩,⟨Z1118,Z6704,Z1118,Z1118⟩,⟨(R (R Z2183 u108 108) u122 122),Z7738,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3512⟩,⟨⟨(R u76 Z478 76),(R (R Z5558 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1341,(R (R Z6874 u104 104) u108 108),Z1341,Z1341⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨Z683,Z6008,Z683,Z683⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z7195 u35 35) u99 99),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R Z2770 u85 85),Z4271⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4978 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z6424 u35 35) u99 99),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,Z7578,Z1959,Z1959⟩,Z3324⟩,⟨⟨(R u71 Z326 71),(R (R Z5291 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z6760 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7789 u104 104),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3564⟩,⟨⟨Z545,(R (R Z5731 u63 63) u127 127),Z545,Z545⟩,⟨Z1389,(R Z6927 u104 104),Z1389,Z1389⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨(R u7 Z714 7),Z6100,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z7298,Z1740,Z1740⟩,Z2852,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5055 u56 56) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R Z6508 u35 35) u99 99),Z982,Z982⟩,⟨(R u71 Z2023 71),(R (R Z7616 u35 35) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R (R Z5381 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6812,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2346,(R (R Z7830 u35 35) u99 99),Z2346,Z2346⟩,Z3620⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5801 u48 48) u63 63) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z7017 u35 35) u99 99) u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2646,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6192,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R (R Z7377 u35 35) u99 99),Z1761,Z1761⟩,(R (R Z2929 u104 104) u128 128),Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z6592,Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z7691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R (R Z5463 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z6842,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2426 u48 48) u63 63),Z3725⟩,⟨⟨Z646,(R (R (R Z5861 u56 56) u63 63) u127 127),Z646,Z646⟩,⟨(R Z1547 u96 96),(R Z7077 u104 104),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u124 Z2697 124),(R (R Z4180 u56 56) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z7461 u35 35) u99 99),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4647 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4669 u48 48) u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,Z6296,Z864,Z864⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7473 u35 35) u99 99),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨Z268,(R (R (R Z5147 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨Z1079,(R (R (R Z6636 u35 35) u99 99) u104 104),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R (R Z7705 u35 35) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨Z436,(R Z5481 u48 48),Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6852 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2451 u127 127),Z3741⟩,⟨⟨Z652,Z5960,Z652,Z652⟩,⟨Z1591,Z7105,Z1591,Z1591⟩,(R u124 Z2706 124),Z4199⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4914 u48 48) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R Z6376 u35 35) u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1922,(R (R Z7532 u35 35) u99 99),Z1922,Z1922⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z309 7),(R Z5205 u56 56),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1125 u85 85),(R (R Z6724 u35 35) u99 99),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2189,(R (R Z7753 u35 35) u99 99),Z2189,Z2189⟩,Z3524⟩,⟨⟨Z483,(R (R Z5580 u63 63) u127 127),Z483,Z483⟩,⟨Z1363,(R Z6889 u85 85),Z1363,Z1363⟩,(R u121 Z2544 121),Z3801⟩,⟨⟨Z693,Z6040,Z693,Z693⟩,⟨(R u65 Z1695 65),(R (R Z7258 u35 35) u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5020 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z6452 u85 85),Z971,Z971⟩,⟨Z1975,Z7587,Z1975,Z1975⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R Z5306 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z6789 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7802 u35 35) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R u76 Z578 76),(R (R Z5749 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1394,(R (R Z6939 u35 35) u99 99),Z1394,Z1394⟩,Z2602,Z3881⟩,⟨⟨(R u7 Z723 7),Z6128,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z7320 u85 85),Z1749,Z1749⟩,(R Z2872 u127 127),Z4399⟩⟩,⟨⟨⟨Z160,(R (R Z5081 u48 48) u84 84),Z160,Z160⟩,⟨Z988,Z6532,Z988,Z988⟩,⟨(R Z2053 u56 56),(R Z7634 u85 85),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z6819 u85 85),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2384 126),Z3677⟩,⟨⟨Z620,(R (R Z5827 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1495 u85 85),(R (R Z7046 u35 35) u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2663 u99 99),(R Z4132 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z6216 u104 104),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1829,(R (R Z7404 u35 35) u99 99),Z1829,Z1829⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4563 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4682 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z6312,Z882,Z882⟩,⟨Z1888,(R (R Z7494 u35 35) u99 99),Z1888,Z1888⟩,(R u121 Z3059 121)⟩,⟨⟨Z272,(R (R Z5158 u48 48) u84 84),Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6656 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2151,(R (R Z7716 u35 35) u99 99),Z2151,Z2151⟩,Z3489⟩,⟨⟨(R Z462 u12 12),(R (R Z5502 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1328,Z6861,Z1328,Z1328⟩,(R (R Z2503 u108 108) u128 128),Z3756⟩,⟨⟨Z663,Z5976,Z663,Z663⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7141 u108 108),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2735,(R Z4227 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4945 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z6392,Z917,Z917⟩,⟨Z1928,(R (R (R Z7548 u35 35) u99 99) u108 108),Z1928,Z1928⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z318 71),Z5227,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z6733,Z1129,Z1129⟩,⟨Z2234,(R Z7772 u108 108),Z2234,Z2234⟩,Z3533⟩,⟨⟨(R Z514 u12 12),(R (R Z5679 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,Z6904,Z1374,Z1374⟩,(R u121 Z2551 121),Z3809⟩,⟨⟨Z702,(R Z6056 u85 85),Z702,Z702⟩,⟨Z1712,(R (R (R Z7273 u35 35) u99 99) u104 104),Z1712,Z1712⟩,(R u126 Z2815 126),(R Z4343 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5037 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,(R Z6472 u85 85),Z975,Z975⟩,⟨(R u7 Z1986 7),Z7596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),Z5319,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z6799 u35 35) u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2330,(R (R (R Z7818 u35 35) u99 99) u104 104),Z2330,Z2330⟩,Z3591⟩,⟨⟨(R u76 Z586 76),(R Z5769 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u32 Z1405 32),(R (R Z6952 u35 35) u99 99),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R Z2610 u122 122),Z4056⟩,⟨⟨(R u71 Z739 71),(R Z6152 u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z7335 u85 85),Z1754,Z1754⟩,(R Z2877 u127 127),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5091 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z992,Z6560,Z992,Z992⟩,⟨Z2083,(R (R (R Z7671 u35 35) u85 85) u99 99),Z2083,Z2083⟩,Z3427⟩,⟨⟨Z387,(R (R (R Z5416 u56 56) u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z6832 u35 35) u99 99),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2391 126),Z3691⟩,⟨⟨Z629,(R (R (R Z5836 u56 56) u63 63) u127 127),Z629,Z629⟩,⟨(R Z1499 u85 85),(R (R Z7061 u35 35) u99 99),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2669,(R Z4158 u84 84)⟩,⟨⟨(R u76 Z802 76),Z6240,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1833,(R (R Z7437 u35 35) u99 99),Z1833,Z1833⟩,(R u121 Z2957 121),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4707 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z6332 u104 104),Z897,Z897⟩,⟨Z1899,Z7512,Z1899,Z1899⟩,(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩,⟨⟨Z294,(R (R Z5172 u48 48) u84 84),Z294,Z294⟩,⟨Z1113,(R Z6680 u104 104),Z1113,Z1113⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7734 u35 35) u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u76 Z470 76),Z5534,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1338 u122 122),(R (R Z6866 u35 35) u99 99),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2507,Z3776⟩,⟨⟨Z679,Z5992,Z679,Z679⟩,⟨(R u32 Z1612 32),(R (R Z7156 u35 35) u99 99),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2766,(R Z4244 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4965 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,Z6408,Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7569 u85 85),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3320⟩,⟨⟨(R u71 Z322 71),(R (R Z5276 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z6746,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7780 u35 35) u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3550⟩,⟨⟨(R u76 Z523 76),(R (R Z5701 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,(R Z6920 u85 85),Z1384,Z1384⟩,(R (R Z2581 u54 54) u58 58),Z3830⟩,⟨⟨(R u7 Z707 7),Z6080,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R (R Z7277 u35 35) u99 99),Z1726,Z1726⟩,Z2837,(R Z4359 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z5050 u63 63) u127 127),Z88,Z88⟩,⟨Z979,(R Z6492 u85 85),Z979,Z979⟩,⟨(R u7 Z1997 7),Z7604,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R (R Z5339 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z6807,Z1212,Z1212⟩,⟨Z2342,(R (R (R Z7825 u35 35) u99 99) u104 104),Z2342,Z2342⟩,Z3610⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5787 u56 56) u63 63) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z6992,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,Z2620,Z4104⟩,⟨⟨(R u71 Z746 71),Z6180,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z7353,Z1758,Z1758⟩,(R (R Z2925 u104 104) u128 128),(R Z4501 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5127 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,Z6580,Z1027,Z1027⟩,⟨(R u121 Z2112 121),(R (R Z7680 u85 85) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R Z5428 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6838,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2401,Z3713⟩,⟨⟨Z638,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),Z638,Z638⟩,⟨(R u126 Z1544 126),(R Z7070 u85 85),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2693,(R Z4174 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6256,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z7449 u108 108),Z1837,Z1837⟩,(R u121 Z2961 121),(R Z4623 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4726 u56 56) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z6348,Z909,Z909⟩,⟨Z1914,Z7520,Z1914,Z1914⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z298,(R (R (R Z5186 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨Z1119,Z6708,Z1119,Z1119⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7741 u35 35) u99 99),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3517⟩,⟨⟨(R u76 Z479 76),(R Z5559 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1346,(R Z6876 u104 104),Z1346,Z1346⟩,(R u121 Z2535 121),Z3783⟩,⟨⟨Z685,(R Z6012 u104 104),Z685,Z685⟩,⟨(R u32 Z1623 32),(R (R Z7220 u35 35) u99 99),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2771 u85 85),Z4291⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5001 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z6428,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R (R Z7581 u35 35) u99 99),Z1968,Z1968⟩,Z3326⟩,⟨⟨(R u71 Z327 71),(R Z5292 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z6764,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R Z7793 u108 108),Z2295,Z2295⟩,Z3566⟩,⟨⟨(R u76 Z573 76),(R Z5734 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1390,(R Z6928 u108 108),Z1390,Z1390⟩,(R (R Z2586 u54 54) u58 58),Z3861⟩,⟨⟨(R u7 Z716 7),Z6108,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R (R Z7300 u35 35) u99 99),Z1741,Z1741⟩,Z2854,Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5066 u48 48) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z6512,Z983,Z983⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7623 u104 104) u108 108),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3388⟩,⟨⟨(R u7 Z343 7),(R Z5390 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u84 84),(R Z6814 u108 108),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2347,(R (R Z7832 u35 35) u99 99),Z2347,Z2347⟩,Z3661⟩,⟨⟨Z599,(R (R Z5810 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z7018 u35 35) u99 99) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2652,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z754,Z6196,Z754,Z754⟩,⟨Z1762,(R (R (R Z7378 u35 35) u99 99) u104 104),Z1762,Z1762⟩,(R (R Z2930 u104 104) u128 128),Z4539⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5134 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z6596,Z1047,Z1047⟩,⟨(R u121 Z2121 121),(R Z7693 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R Z5466 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z6844 u108 108),Z1288,Z1288⟩,Z2428,Z3729⟩,⟨⟨Z647,(R (R Z5865 u63 63) u127 127),Z647,Z647⟩,⟨Z1553,(R Z7078 u108 108),Z1553,Z1553⟩,Z2698,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6276 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z7469 u35 35) u99 99) u104 104),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,Z3018,(R (R Z4648 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22623 ok22623)
