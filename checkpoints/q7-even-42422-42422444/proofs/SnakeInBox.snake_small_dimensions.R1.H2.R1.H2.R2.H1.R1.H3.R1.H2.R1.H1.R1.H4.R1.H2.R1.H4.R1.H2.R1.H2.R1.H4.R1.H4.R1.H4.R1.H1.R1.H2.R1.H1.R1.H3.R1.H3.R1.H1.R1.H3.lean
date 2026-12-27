import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23461 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 7822338313941447966760) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 14630469704) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564376788) (lf 7674737355146901635140) (lf 14564376788) (lf 14564376788)) (lf 3514795)) (node (node (lf 14026940553) (lf 954857684640268332) (lf 14026940553) (lf 14026940553)) (node (lf 3691421721) (lf 1035944470581657684) (lf 3691421721) (lf 3691421721)) (lf 128108474179749) (lf 8043483061248158040088)) (node (node (lf 33537051025429) (lf 954862082686779444) (lf 33537051025429) (lf 33537051025429)) (node (lf 126458200178887) (lf 972886379418288198) (lf 126458200178887) (lf 126458200178887)) (lf 974965) (lf 83570937561112)) (node (node (lf 125906229502117) (lf 918834387058524214) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912791199888) (lf 8191327227616722354196) (lf 114912791199888) (lf 114912791199888)) (lf 3277077) (lf 8043699236229295472668))) (node (node (node (lf 79790579942186610048679940) (lf 963862686750916648) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 954875277631717452) (lf 16040452263) (lf 16040452263)) (node (lf 6241869909) (lf 8191291228506517274698) (lf 6241869909) (lf 6241869909)) (lf 3441009)) (node (node (lf 99516339658901) (lf 8634031084182186917932) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911276699) (lf 1035945569556414550) (lf 105015911276699) (lf 105015911276699)) (lf 135805324288167) (lf 774702705234247704)) (node (node (lf 12819112095) (lf 7896161325630509187124) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 8191075019440519381000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795) (lf 7822176177757792567324)) (node (node (lf 1035927981531660455) (lf 100063075106870) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102762974726248130400632900) (lf 127556636950550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3391789) (lf 8412697168098940895260))) (node (node (node (lf 81000834017446539126980612) (lf 1035920280788975656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 112158239883340) (lf 3959873587) (lf 3959873587)) (lf 122610177982622) (lf 3391869)) (node (node (lf 5972893719) (lf 1026915280557473836) (lf 5972893719) (lf 5972893719)) (node (lf 12819325087) (lf 14630649946) (lf 12819325087) (lf 12819325087)) (lf 109412288176133265261609002) (lf 7527091320773662916632)) (node (node (lf 10805813401) (lf 98963563479092) (lf 10805813401) (lf 10805813401)) (node (lf 100344827939109294114897932) (lf 8781587002582412951560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577781943) (lf 94568469331996)) (node (node (lf 128104447385737) (lf 117660227125306) (lf 128104447385737) (lf 128104447385737)) (node (lf 103367511432038939215151126) (lf 7674638258362913259556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803) (lf 6862963506918730334248))) (node (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 963886876006727764) (lf 99517816152213) (lf 99517816152213)) (lf 15504023779) (lf 11274616843)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 15301804132) (lf 55531042054213) (lf 55531042054213)) (lf 7315497005) (lf 918817894384107544)) (node (node (lf 55528357437477) (lf 837769594302578742) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448519) (lf 1044949472155140108) (lf 14027448519) (lf 14027448519)) (lf 3195139) (lf 8633895967397272535068)) (node (node (lf 129205167055019) (lf 13690830920) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769431) (lf 1044957170481479718) (lf 66526963769431) (lf 66526963769431)) (lf 3391829) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 918826691014000680) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 786504) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794139) (lf 1044949475913236548) (lf 1794139) (lf 1794139)) (lf 3457381)) (node (node (lf 1543675923) (lf 94565516771372) (lf 1543675923) (lf 1543675923)) (node (lf 8120623129) (lf 116556286525524) (lf 8120623129) (lf 8120623129)) (lf 125909249589412) (lf 6862945483724127797272)) (node (node (lf 88521223397525) (lf 1035926877187407924) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852103) (lf 127557308473424) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 125354526933016)) (node (node (lf 56628540203047) (lf 954863184077553718) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 1071984264596013076) (lf 5839167571) (lf 5839167571)) (lf 3277083) (lf 918820093944234012))) (node (node (node (lf 10201727113) (lf 8412697174696010661928) (lf 10201727113) (lf 10201727113)) (node (lf 62125695672361) (lf 8412679180088710447180) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510321741) (lf 1044953874765119568) (lf 6510321741) (lf 6510321741)) (lf 3424627)) (node (node (lf 98966516727957) (lf 963864886311043116) (lf 98966516727957) (lf 98966516727957)) (node (lf 104466155389082) (lf 14362214486) (lf 104466155389082) (lf 104466155389082)) (lf 8781695141208057757862) (lf 94568200896536)) (node (node (lf 14966841503) (lf 954862085102796852) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 1044926382142177288) (lf 129207314784459) (lf 129207314784459)) (lf 991349) (lf 756690506821730332)) (node (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400518164) (lf 7969714100451206758426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211569) (lf 1035913683048071196))) (node (node (node (lf 112711552966797) (lf 92367030714408) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482931) (lf 125358016593996) (lf 1482931) (lf 1482931)) (lf 53332690018337) (lf 3506557)) (node (node (lf 2214797321) (lf 126455380754476) (lf 2214797321) (lf 2214797321)) (node (lf 12819243169) (lf 126451891093600) (lf 12819243169) (lf 12819243169)) (lf 130857655943338) (lf 837753101628162072)) (node (node (lf 1368229) (lf 1026919678603984948) (lf 1368229) (lf 1368229)) (node (lf 114362968260804) (lf 1071984263790706696) (lf 114362968260804) (lf 114362968260804)) (lf 1007723) (lf 7527082315773431414812)) (node (node (lf 1044928033423917192) (lf 12483035194) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804250415303) (lf 1044953871812329508) (lf 135804250415303) (lf 135804250415303)) (lf 3162439) (lf 774711502937882664))) (node (node (node (lf 1140957193) (lf 819749696624312364) (lf 1140957193) (lf 1140957193)) (node (lf 12148048020) (lf 981901274516242516) (lf 12148048020) (lf 12148048020)) (lf 1892579) (lf 954863182198259719)) (node (node (lf 120407194837147) (lf 819754096281436212) (lf 120407194837147) (lf 120407194837147)) (node (lf 14228750533) (lf 15436021862) (lf 14228750533) (lf 14228750533)) (lf 62129856897103) (lf 8043735262827291246616)) (node (node (lf 55528357404677) (lf 963870381587365942) (lf 55528357404677) (lf 55528357404677)) (node (lf 14966972619) (lf 1071984264059142156) (lf 14966972619) (lf 14966972619)) (lf 3285391) (lf 837755299040804892)) (node (node (lf 26941055131685) (lf 1026937269984591944) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882073) (lf 1071984266072408106) (lf 66526426882073) (lf 66526426882073)) (lf 3539285) (lf 7896026211044618059816)))) (node (node (node (node (lf 4630618117) (lf 8412670153098246389800) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 126451891093576) (lf 7449485359) (lf 7449485359)) (node (lf 104576584816600607743361050) (lf 7969930297422576746566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457383)) (node (node (lf 46731190509587) (lf 8043699245025388494892) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120508441) (lf 981902374564741206) (lf 8120508441) (lf 8120508441)) (lf 61029808136231) (lf 8412471985918548705304)) (node (node (lf 87971467575436) (lf 7822338320538517733428) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535120437257) (lf 1044912088490803208) (lf 44535120437257) (lf 44535120437257)) (lf 1007667) (lf 128653061865496)) (node (node (lf 88859811120685952419553286) (lf 8486466144289054965814) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839151123) (lf 765702099425329174) (lf 5839151123) (lf 5839151123)) (lf 3277089) (lf 8486457122796149047324))) (node (node (node (lf 221195) (lf 1053934678895755304) (lf 221195) (lf 221195)) (node (lf 11879702697) (lf 981896875395989580) (lf 11879702697) (lf 11879702697)) (node (lf 6241755165) (lf 1071984268622544976) (lf 6241755165) (lf 6241755165)) (lf 3408249)) (node (node (lf 47832447000599) (lf 981879284283686956) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 14630518874) (lf 4094124061) (lf 4094124061)) (lf 128108608659625) (lf 7896017195049270280216)) (node (node (lf 53328528777233) (lf 963869283820683316) (lf 53328528777233) (lf 53328528777233)) (node (lf 128657491853515) (lf 7674728314962298044424) (lf 128657491853515) (lf 128657491853515)) (lf 2023543) (lf 6715389547731715719196)) (node (node (lf 3288670245) (lf 12214796342) (lf 3288670245) (lf 3288670245)) (node (lf 118761551708356) (lf 1044949473497317408) (lf 118761551708356) (lf 118761551708356)) (lf 3473717) (lf 125354795368476))) (node (node (node (lf 918828892453732493) (lf 6862999537914772619308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 1053954470507790412) (lf 1482805) (lf 1482805)) (lf 12986944728738600517664) (lf 10200743947)) (node (node (lf 119307817394325) (lf 94566053969964) (lf 119307817394325) (lf 119307817394325)) (node (lf 12752126112) (lf 8053981280) (lf 12752126112) (lf 12752126112)) (lf 7315742821) (lf 963853888912949272)) (node (node (lf 1400999) (lf 1035926878395613236) (lf 1400999) (lf 1400999)) (node (lf 114362968211596) (lf 792710503452557324) (lf 114362968211596) (lf 114362968211596)) (lf 1007709) (lf 8486313007608072929308)) (node (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108004270019068102) (lf 7969786164642314584102) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195211) (lf 7527082322370501181480))) (node (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 1035944469373648980) (lf 4228309015) (lf 4228309015)) (lf 59930162274341) (lf 14362001415)) (node (node (lf 981886983952629915) (lf 837768493180338228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 983152) (lf 1630279) (lf 1630279)) (lf 131407344877774) (lf 963853889584152600)) (node (node (lf 12148088997) (lf 1053942375476953142) (lf 12148088997) (lf 12148088997)) (node (lf 16040845519) (lf 8781388850795878055956) (lf 16040845519) (lf 16040845519)) (lf 3227913) (lf 918820090991411228)) (node (node (lf 24741897609229) (lf 981902372551442504) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 1044949474571059248) (lf 66526426865737) (lf 66526426865737)) (lf 3391835) (lf 837761897721184296)))) (node (node (node (node (lf 188423) (lf 954855488033030184) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 8053981256) (lf 11879702695) (lf 11879702695)) (node (lf 122060489244826) (lf 1044953874094030918) (lf 122060489244826) (lf 122060489244826)) (lf 3457387)) (node (node (lf 46732801155093) (lf 918828889500385324) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 117655798022230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 135805726957799) (lf 6641602569237720039448)) (node (node (lf 6375596059) (lf 8633995059783214399540) (lf 6375596059) (lf 6375596059)) (node (lf 12101460473106039095304) (lf 972852292208476168) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 111830139851395718072385586) (lf 6346436651858344083484)) (node (node (lf 15503532199) (lf 981884782378696758) (lf 15503532199) (lf 15503532199)) (node (lf 119861130461395) (lf 792726996127137814) (lf 119861130461395) (lf 119861130461395)) (lf 3227943) (lf 963856089681149980))) (node (node (node (lf 42334217674757) (lf 8634103139577201721384) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879653521) (lf 119860458373196) (lf 11879653521) (lf 11879653521)) (lf 53332690001951) (lf 3506553)) (node (node (lf 1253401) (lf 1053936877919010860) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (lf 15638249640) (lf 810731503327019032)) (node (node (lf 88521357631641) (lf 981883682330198068) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535388872717) (lf 7969885227341442498568) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 774704904257503260)) (node (node (lf 97318121824393) (lf 918836586081779770) (lf 97318121824393) (lf 97318121824393)) (node (lf 118761551593620) (lf 8191102056431446442020) (lf 118761551593620) (lf 118761551593620)) (lf 3211577) (lf 85769960947740))) (node (node (node (lf 1302673) (lf 8412526040109193527340) (lf 1302673) (lf 1302673)) (node (lf 4094074901) (lf 13691125836) (lf 4094074901) (lf 4094074901)) (lf 6913040483) (lf 810740295393411083)) (node (node (lf 118757994471572) (lf 819754093060210740) (lf 118757994471572) (lf 118757994471572)) (node (lf 55530236715075) (lf 1053967665184194660) (lf 55530236715075) (lf 55530236715075)) (lf 7584194637) (lf 83570937364504)) (node (node (lf 1859755) (lf 98964100481076) (lf 1859755) (lf 1859755)) (node (lf 7449731147) (lf 7674611223571009454092) (lf 7449731147) (lf 7449731147)) (lf 893021) (lf 6863008536317934354460)) (node (node (lf 12550774955) (lf 981896874993221704) (lf 12550774955) (lf 12550774955)) (node (lf 48934106603593) (lf 8191291208715307974694) (lf 48934106603593) (lf 48934106603593)) (lf 3440973) (lf 810740298346299432))) (node (node (node (lf 11879456909) (lf 837764096207568940) (lf 11879456909) (lf 11879456909)) (node (lf 135252682399922) (lf 1026937271326900308) (lf 135252682399922) (lf 135252682399922)) (lf 107598678076771388835266596) (lf 6346382606463792283672)) (node (node (lf 18143888236565) (lf 837768494254080052) (lf 18143888236565) (lf 18143888236565)) (node (lf 14362984647) (lf 972858891627593748) (lf 14362984647) (lf 14362984647)) (lf 62129856716849) (lf 8634058094784834912280)) (node (node (lf 15369412773) (lf 7822338321638029361206) (lf 15369412773) (lf 15369412773)) (node (lf 62127843418185) (lf 7969786154746709934100) (lf 62127843418185) (lf 62127843418185)) (lf 3162383) (lf 85769960620060)) (node (node (lf 90673421238059478307651596) (lf 117655797940296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287234073) (lf 1044942878440718398) (lf 53332287234073) (lf 53332287234073)) (lf 3375457) (lf 1026913080728682536))))) (node (node (node (node (node (lf 548883) (lf 918826689403387944) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 125351037239368) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311374647448) (lf 7969885260326791331908) (lf 119311374647448) (lf 119311374647448)) (lf 3375461)) (node (node (lf 11879587985) (lf 963864884029227052) (lf 11879587985) (lf 11879587985)) (node (lf 8120623157) (lf 126458065109076) (lf 8120623157) (lf 8120623157)) (lf 127558718603460) (lf 702645111196188696)) (node (node (lf 18143888187405) (lf 963869282075738164) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 127556637384774) (lf 44535120453701) (lf 44535120453701)) (lf 958563) (lf 10201333784)) (node (node (lf 1026919682631073957) (lf 918834387595395126) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027440272) (lf 1044953870738587668) (lf 14027440272) (lf 14027440272)) (lf 3162391) (lf 918820092333621276))) (node (node (node (lf 79791760533807327459983364) (lf 963862687287787560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 954875279242330188) (lf 16040583343) (lf 16040583343)) (node (lf 6241869901) (lf 8781587038866296668234) (lf 6241869901) (lf 6241869901)) (lf 3457393)) (node (node (lf 117108525703317) (lf 954857687056285740) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (lf 128108608413863) (lf 8412490000317058220056)) (node (node (lf 14966595743) (lf 8043735278220454035508) (lf 14966595743) (lf 14966595743)) (node (lf 99740291179273090748661770) (lf 1044923083607244808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763) (lf 8043537106642709839900)) (node (node (lf 1384489) (lf 100063611977782) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632852) (lf 127557308121110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457325) (lf 981870488727535644))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 13690994764) (lf 3691405331) (lf 3691405331)) (lf 122610177917086) (lf 3416479)) (node (node (lf 2214797333) (lf 1026915281094344748) (lf 2214797333) (lf 2214797333)) (node (lf 12819292335) (lf 14630715482) (lf 12819292335) (lf 12819292335)) (lf 109412288167125515646877738) (lf 819738701508034584)) (node (node (lf 10805813393) (lf 98964100350004) (lf 10805813393) (lf 10805813393)) (node (lf 114912724082885) (lf 8191327221019652587528) (lf 114912724082885) (lf 114912724082885)) (lf 16577650871) (lf 6715425576528734748700)) (node (node (lf 128104984289417) (lf 981886981401952314) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311441748167) (lf 1044931881579446308) (lf 119311441748167) (lf 119311441748167)) (lf 3440955) (lf 774711499716657192))) (node (node (node (lf 1695919) (lf 6863008545114027376684) (lf 1695919) (lf 1695919)) (node (lf 12148162724) (lf 963886876543598676) (lf 12148162724) (lf 12148162724)) (lf 15772459235) (lf 98964099989515)) (node (node (lf 50031738724379) (lf 819754094670823476) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 128658296356966) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 918817894920978456)) (node (node (lf 55528894308389) (lf 102266795671606) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 8191327223218675843084) (lf 14966989007) (lf 14966989007)) (lf 3219847) (lf 819740901605031964)) (node (node (lf 15772115115) (lf 963886874261880904) (lf 15772115115) (lf 15772115115)) (node (lf 53332287348761) (lf 1071984265803972646) (lf 53332287348761) (lf 53332287348761)) (lf 3424597) (lf 819747495990444072)))) (node (node (node (node (lf 2483101701) (lf 112161460944936) (lf 2483101701) (lf 2483101701)) (node (lf 96768634421388) (lf 125352379449416) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232909840411) (lf 1044953873959813188) (lf 52232909840411) (lf 52232909840411)) (lf 3506533)) (node (node (lf 3422740499) (lf 94566053642284) (lf 3422740499) (lf 3422740499)) (node (lf 3557105689) (lf 14227996756) (lf 3557105689) (lf 3557105689)) (lf 127558718357668) (lf 756688305114120216)) (node (node (lf 88521223397517) (lf 98963563282484) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453641) (lf 1071971068376105040) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 1035911485232824344)) (node (node (lf 10846928735012546469894) (lf 954863184614424630) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6107603027) (lf 972865486348091414) (lf 6107603027) (lf 6107603027)) (lf 3522845) (lf 112160655638556))) (node (node (node (lf 11275468937) (lf 981877085797302312) (lf 11275468937) (lf 11275468937)) (node (lf 62125695672337) (lf 963882477960216652) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510321693) (lf 8781623070961850581072) (lf 6510321693) (lf 6510321693)) (lf 3506547)) (node (node (lf 116558702772373) (lf 117659287601196) (lf 116558702772373) (lf 116558702772373)) (node (lf 102816283967642) (lf 14362280022) (lf 102816283967642) (lf 102816283967642)) (lf 9076843046387410583718) (lf 6715425574329711493144)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 7969786148149640167432) (lf 129207314800843) (lf 129207314800843)) (lf 958565) (lf 756690507358601244)) (node (node (lf 3288670247) (lf 128655075131446) (lf 3288670247) (lf 3288670247)) (node (lf 119311307530437) (lf 8781587012478017601562) (lf 119311307530437) (lf 119311307530437)) (lf 3244337) (lf 85769423945756))) (node (node (node (lf 94568470151309) (lf 11275206696) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550856883) (lf 8634112166567665778764) (lf 12550856883) (lf 12550856883)) (lf 53332689952801) (lf 3539325)) (node (node (lf 5972959257) (lf 1053936878321745964) (lf 5972959257) (lf 5972959257)) (node (lf 1564849) (lf 15435874400) (lf 1564849) (lf 1564849)) (lf 129207784521898) (lf 102264782405656)) (node (node (lf 1400997) (lf 1026919679140855860) (lf 1400997) (lf 1400997)) (node (lf 936861435992506508) (lf 7969660049559096819724) (lf 936861435992506508) (lf 936861435992506508)) (lf 1007707) (lf 7822230220953321111580)) (node (node (lf 1044931881915957384) (lf 125356808634426) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122609976631495) (lf 1044957170347261988) (lf 122609976631495) (lf 122609976631495)) (lf 3408201) (lf 94569274638376))) (node (node (node (lf 3288473613) (lf 8633895976193365557292) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 981901275053113428) (lf 1499191) (lf 1499191)) (lf 1925347) (lf 12214255623)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (node (lf 15302492357) (lf 128650914431082) (lf 15302492357) (lf 15302492357)) (lf 62129856897071) (lf 954846690329395224)) (node (node (lf 10773132750418941878276) (lf 981884780365283382) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16040714443) (lf 720657306387398676) (lf 16040714443) (lf 16040714443)) (lf 3482023) (lf 837755300114546716)) (node (node (lf 33538393350187) (lf 116555749425224) (lf 33538393350187) (lf 33538393350187)) (node (lf 53332287332425) (lf 7305793455477668479024) (lf 53332287332425) (lf 53332287332425)) (lf 3359063) (lf 819747497601056808)))) (node (node (node (node (lf 2483200005) (lf 8486457129393218813992) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 15435874376) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 1044949476047454278) (lf 122610245001371) (lf 122610245001371)) (lf 3359083)) (node (node (lf 46732801122323) (lf 918828888426643500) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405152774043533336) (lf 119861129461846) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 13208400242012121219142) (lf 756688307798474776)) (node (node (lf 86321998758028) (lf 8043699249423435006004) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166948361) (lf 666607513118081032) (lf 48933166948361) (lf 48933166948361)) (lf 811091) (lf 83570937692184)) (node (node (lf 10847144912193109417990) (lf 963870383869182006) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430150867) (lf 792723697592205334) (lf 14430150867) (lf 14430150867)) (lf 3195173) (lf 954848890426392604))) (node (node (node (lf 352267) (lf 92366493712424) (lf 352267) (lf 352267)) (node (lf 11879686313) (lf 8486484170782192386124) (lf 11879686313) (lf 11879686313)) (node (lf 1826911) (lf 1044957173836922968) (lf 1826911) (lf 1826911)) (lf 3424633)) (node (node (lf 84022336846697872777953286) (lf 981879284820557868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074925) (lf 1026940569861783642) (lf 4094074925) (lf 4094074925)) (lf 15638249700) (lf 8043591147639215128600)) (node (node (lf 10625473221738958618640) (lf 963869284357554228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 128657491869899) (lf 7969876220142187741192) (lf 128657491869899) (lf 128657491869899)) (lf 8121147495) (lf 6862963500321660567580)) (node (node (lf 26940786647049) (lf 963872580610621498) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761551708308) (lf 8191327234213792120864) (lf 118761551708308) (lf 118761551708308)) (lf 3506485) (lf 126454307012636))) (node (node (node (lf 112161730035853) (lf 810742495758942252) (lf 112161730035853) (lf 112161730035853)) (node (lf 3557187621) (lf 1053954471044661324) (lf 3557187621) (lf 3557187621)) (lf 12986944728738600452128) (lf 10469212167)) (node (node (lf 119307280490633) (lf 11543642156) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033746499) (lf 917600) (lf 5033746499) (lf 5033746499)) (lf 7315742797) (lf 981868287690866712)) (node (node (lf 1466535) (lf 126455917625396) (lf 1466535) (lf 1466535)) (node (lf 6376005711) (lf 7969687071156861091852) (lf 6376005711) (lf 6376005711)) (lf 1007677) (lf 810733702350274588)) (node (node (lf 10994736874783114616842) (lf 102262635364410) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1108007568621101254) (lf 1044931881713664038) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3244363) (lf 7822230227550390878248))) (node (node (node (lf 3288604689) (lf 7527109346167288709164) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 116555749523540) (lf 3691307031) (lf 3691307031)) (lf 13134604257418382426180) (lf 983047)) (node (node (lf 119859250954395) (lf 8412553066105004310580) (lf 119859250954395) (lf 119859250954395)) (node (lf 56630687899719) (lf 738667312957390860) (lf 56630687899719) (lf 56630687899719)) (lf 131407344877742) (lf 963853891194765336)) (node (node (lf 15369314469) (lf 100063074910262) (lf 15369314469) (lf 15369314469)) (node (lf 8781650092566125297862) (lf 7969741118750436147220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260681) (lf 963856087936204828)) (node (node (lf 33538393350181) (lf 117654187327560) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972287513) (lf 1044953872617635888) (lf 48933972287513) (lf 48933972287513)) (lf 3440987) (lf 102265856147496)))) (node (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 917576) (lf 16040468655) (lf 16040468655)) (node (lf 122060489179290) (lf 1044957172628963398) (lf 122060489179290) (lf 122060489179290)) (lf 3285391)) (node (node (lf 46732801187861) (lf 918828890037256236) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 14362083414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131407277777095) (lf 6715389545532692463640)) (node (node (lf 4228112407) (lf 918833287546896436) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039078920) (lf 999873890375352328) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2023651) (lf 6641584557038233780252)) (node (node (lf 127005875314855) (lf 119858981978166) (lf 127005875314855) (lf 127005875314855)) (node (lf 1744981) (lf 972881979022753814) (lf 1744981) (lf 1744981)) (lf 3260711) (lf 963856090218020892))) (node (node (node (lf 42334217805837) (lf 1026913081534218280) (lf 42334217805837) (lf 42334217805837)) (node (lf 797232803100295312) (lf 1026932871938179148) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610245099727) (lf 3187075)) (node (node (lf 1677910037) (lf 94565516967980) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 1053962167089184858) (lf 34638576148511) (lf 34638576148511)) (lf 15638233256) (lf 810731503863889944)) (node (node (lf 10805829789) (lf 981883682867068980) (lf 10805829789) (lf 10805829789)) (node (lf 100344827939109294114947140) (lf 1044943974328483848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986798647) (lf 8633850931400998748188)) (node (node (lf 128104984289447) (lf 112162668904506) (lf 128104984289447) (lf 128104984289447)) (node (lf 1761367) (lf 1044926384021225508) (lf 1761367) (lf 1761367)) (lf 3227961) (lf 10469900316))) (node (node (node (lf 1433745) (lf 8633886968994110799916) (lf 1433745) (lf 1433745)) (node (lf 3557072917) (lf 13691191372) (lf 3557072917) (lf 3557072917)) (lf 7181475939) (lf 92367030124551)) (node (node (lf 118757524668552) (lf 7527091336166825705524) (lf 118757524668552) (lf 118757524668552)) (node (lf 55531042021443) (lf 128658162139236) (lf 55531042021443) (lf 55531042021443)) (lf 7584194605) (lf 10201137176)) (node (node (lf 1017911383730471076) (lf 12080513076) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 6375989319) (lf 7674737324360576057356) (lf 6375989319) (lf 6375989319)) (lf 892989) (lf 7527091322972686172188)) (node (node (lf 15772000427) (lf 112156629106760) (lf 15772000427) (lf 15772000427)) (node (lf 66526426882133) (lf 1044949473899970598) (lf 66526426882133) (lf 66526426882133)) (lf 3457357) (lf 8412526037910170271784))) (node (node (node (lf 14026940557) (lf 837764096744439852) (lf 14026940557) (lf 14026940557)) (node (lf 135252212596902) (lf 125358553464916) (lf 135252212596902) (lf 135252212596902)) (lf 13134604257418382180388) (lf 6641530511643681980440)) (node (node (lf 18143888236557) (lf 837768494790950964) (lf 18143888236557) (lf 18143888236557)) (node (lf 15436726471) (lf 999883787524096026) (lf 15436726471) (lf 15436726471)) (lf 1657386792662171728) (lf 981868289704280088)) (node (node (lf 99517413531813) (lf 8043699250522946633782) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192781) (lf 7674755343157132083220) (lf 62128917192781) (lf 62128917192781)) (lf 3211535) (lf 10469572636)) (node (node (lf 90673421238057828838834188) (lf 14362001480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526963769369) (lf 1044943977952362558) (lf 66526963769369) (lf 66526963769369)) (lf 3408225) (lf 92366493515816))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 8412634124301227360296) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 96768634470564) (lf 126450683084872) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564376728) (lf 1044943978355015748) (lf 14564376728) (lf 14564376728)) (lf 3391845)) (node (node (lf 14027071633) (lf 981879282807144492) (lf 14027071633) (lf 14027071633)) (node (lf 3691323417) (lf 1053958869091172436) (lf 3691323417) (lf 3691323417)) (lf 127558718603428) (lf 702645112806801432)) (node (node (lf 33537319477269) (lf 981883680853655604) (lf 33537319477269) (lf 33537319477269)) (node (lf 48933166964805) (lf 972891876976427088) (lf 48933166964805) (lf 48933166964805)) (lf 958547) (lf 1026904285441196056)) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 14027423888) (lf 8781623037976501747732) (lf 14027423888) (lf 14027423888)) (lf 3277079) (lf 8412634117704157593628))) (node (node (node (lf 92919001391241) (lf 117659019165736) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 1071984268219891786) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 117110136316053) (lf 116559775957036) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466155454634) (lf 128657222615126) (lf 104466155454634) (lf 104466155454634)) (lf 135805189808295) (lf 774702706307989528)) (node (node (lf 12819095707) (lf 954862083492184116) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 1044925282630533128) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 756690505747988508)) (node (node (lf 26940786663461) (lf 12214599734) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974708232082422267924) (lf 999917870841004054) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522861) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 1053934679298490408) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 1026932872743518284) (lf 12282405043) (lf 12282405043)) (lf 122609909481630) (lf 3441021)) (node (node (lf 1677893641) (lf 125355869110316) (lf 1677893641) (lf 1677893641)) (node (lf 12819292319) (lf 125352379449440) (lf 12819292319) (lf 12819292319)) (lf 130857656139978) (lf 8412535036313332006936)) (node (node (lf 10805780625) (lf 12080382004) (lf 10805780625) (lf 10805780625)) (node (lf 112713566560397) (lf 1044953869933281288) (lf 112713566560397) (lf 112713566560397)) (lf 135805122822326) (lf 6862999529118679597084)) (node (node (lf 792726454291169416) (lf 119859250413626) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122610110881991) (lf 1044949473765752868) (lf 122610110881991) (lf 122610110881991)) (lf 3522875) (lf 7527046293573482151976))) (node (node (node (lf 113261375897744) (lf 7527091331768779194412) (lf 113261375897744) (lf 113261375897744)) (node (lf 12148162708) (lf 117661971955796) (lf 12148162708) (lf 12148162708)) (lf 1876195) (lf 12080021511)) (node (node (lf 85232590831888008332066826) (lf 8412535051706494795828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021381) (lf 126451891175526) (lf 55531042021381) (lf 55531042021381)) (lf 62129856929895) (lf 112160387203096)) (node (node (lf 29140078338053) (lf 918834384642572342) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040730831) (lf 1044953870201716748) (lf 16040730831) (lf 16040730831)) (lf 3227907) (lf 819740902141902876)) (node (node (lf 1053944579064430763) (lf 981901273039798344) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 66526426882121) (lf 1044949474168406058) (lf 66526426882121) (lf 66526426882121)) (lf 3473749) (lf 7527091329569755938856)))) (node (node (node (node (lf 4630585349) (lf 7896161319033439420456) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 15301640264) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961290) (lf 1044957172494745668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3539301)) (node (node (lf 1220629) (lf 11543314476) (lf 1220629) (lf 1220629)) (node (lf 8120606761) (lf 14228062292) (lf 8120606761) (lf 8120606761)) (lf 1892455) (lf 7822176175558769311768)) (node (node (lf 86322065875085) (lf 98964100153396) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 999917872787210328) (lf 48933166964745) (lf 48933166964745)) (lf 1007715) (lf 126454038577176)) (node (node (lf 10847144907794660253702) (lf 116560447045686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5704933395) (lf 999887084514967574) (lf 5704933395) (lf 5704933395)) (lf 3178785) (lf 954848889352650780))) (node (node (node (lf 11275534473) (lf 119858042454056) (lf 11275534473) (lf 11275534473)) (node (lf 11215841098488869093392) (lf 963882478497087564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241820749) (lf 1044957173300052048) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 116560313385109) (lf 8486484153190006341676) (lf 116560313385109) (lf 116560313385109)) (node (lf 4094124085) (lf 1026940568519573594) (lf 4094124085) (lf 4094124085)) (lf 9076870068535266164902) (lf 810731500642664472)) (node (node (lf 53328528793629) (lf 963869282746941492) (lf 53328528793629) (lf 53328528793629)) (node (lf 119860593524939) (lf 1044931879700398088) (lf 119860593524939) (lf 119860593524939)) (lf 958549) (lf 92369446043676)) (node (node (lf 26940786663433) (lf 100063612108854) (lf 26940786663433) (lf 26940786663433)) (node (lf 117112149942421) (lf 7674728328156437577760) (lf 117112149942421) (lf 117112149942421)) (lf 3391797) (lf 85769960816668))) (node (node (node (lf 112160656195725) (lf 11275272232) (lf 112160656195725) (lf 112160656195725)) (node (lf 1499315) (lf 1035940072535146572) (lf 1499315) (lf 1499315)) (lf 53332287299617) (lf 3383707)) (node (node (lf 5972893705) (lf 1053936878858616876) (lf 5972893705) (lf 5972893705)) (node (lf 1564833) (lf 128650914381920) (lf 1564833) (lf 1564833)) (lf 1071985919098699946) (lf 918817891968155672)) (node (node (lf 1466533) (lf 125356405981236) (lf 1466533) (lf 1466533)) (node (lf 114362968260748) (lf 738667307118805004) (lf 114362968260748) (lf 114362968260748)) (lf 1007675) (lf 8043591149838238384156)) (node (node (lf 1044931881915941000) (lf 126456320278586) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 999917878962176198) (lf 1071984265669754916) (lf 999917878962176198) (lf 999917878962176198)) (lf 3457353) (lf 6862999535715749363752))) (node (node (node (lf 5435957261) (lf 819749697698054188) (lf 5435957261) (lf 5435957261)) (node (lf 3691405335) (lf 119860995244116) (lf 3691405335) (lf 3691405335)) (lf 1876069) (lf 12214255627)) (node (node (lf 102265185861787) (lf 7527109350565335220276) (lf 102265185861787) (lf 102265185861787)) (node (lf 15302557893) (lf 15704391786) (lf 15302557893) (lf 15302557893)) (lf 131407411994831) (lf 954846691940007960)) (node (node (lf 10773348927599102173188) (lf 100062001168438) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14966972615) (lf 7969687075554907602964) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 837755300651417628)) (node (node (lf 26941055131661) (lf 116556286296136) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 7969876242132420296752) (lf 66526963769429) (lf 66526963769429)) (lf 3424599) (lf 819747498674798632)))) (node (node (node (node (lf 4630683653) (lf 8634031081983163662376) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 128650914381896) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 8781587036667273412678) (lf 120410684874907) (lf 120410684874907)) (lf 3391851)) (node (node (lf 29139004497941) (lf 8412634126500250615852) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405189058061467672) (lf 1026938369496318038) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 13208400242012121219110) (lf 756688308335345688)) (node (node (lf 87971467526284) (lf 918833286473154612) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852041) (lf 7969660047360073564168) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 10201464856)) (node (node (lf 11745435815) (lf 117659958689846) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 999889283538255894) (lf 14698586323) (lf 14698586323)) (lf 3162407) (lf 954848890963263516))) (node (node (node (lf 614411) (lf 92367030583336) (lf 614411) (lf 614411)) (node (lf 97318390276241) (lf 981896876469731404) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332690034775) (lf 1071984269159415896) (lf 53332690034775) (lf 53332690034775)) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 119858310889516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074909) (lf 125358956118106) (lf 4094074909) (lf 4094074909)) (lf 128108541542568) (lf 810731502253277208)) (node (node (lf 10625756950164884652056) (lf 117659824472116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1679437) (lf 1044942874816839688) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 774704902646890524)) (node (node (lf 3288670217) (lf 102262635036730) (lf 3288670217) (lf 3288670217)) (node (lf 972894631594852500) (lf 1044953871543894048) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522869) (lf 1053928082765594652))) (node (node (node (lf 253969) (lf 7527082324569524437036) (lf 253969) (lf 253969)) (node (lf 3557187605) (lf 128656551526476) (lf 3557187605) (lf 3557187605)) (lf 12986944727638820388896) (lf 10469212171)) (node (node (lf 119307817394313) (lf 11543707692) (lf 119307817394313) (lf 119307817394313)) (node (lf 1613893) (lf 983136) (lf 1613893) (lf 1613893)) (lf 7315742765) (lf 83569326751768)) (node (node (lf 1859751) (lf 1053941276368257076) (lf 1859751) (lf 1859751)) (node (lf 7449747535) (lf 7969714092754625363980) (lf 7449747535) (lf 7449747535)) (lf 958557) (lf 810733702887145500)) (node (node (lf 102816082665643) (lf 12483166266) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 7969849215037097885734) (lf 1777753) (lf 1777753)) (lf 3260747) (lf 7896017203845363302440))) (node (node (node (lf 9731940489) (lf 8043618180232095678508) (lf 9731940489) (lf 9731940489)) (node (lf 104465887019174) (lf 116556286394452) (lf 104465887019174) (lf 104465887019174)) (lf 13134604257418382426148) (lf 983051)) (node (node (lf 119859250970779) (lf 8486340042399976734772) (lf 119859250970779) (lf 119859250970779)) (node (lf 98531217821735768159698950) (lf 936825696159399948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407344681134) (lf 117657945423896)) (node (node (lf 12148121765) (lf 100063611781174) (lf 12148121765) (lf 12148121765)) (node (lf 1712209) (lf 8191102047635353419796) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 981870486714122268)) (node (node (lf 26941055082509) (lf 1026938369496236104) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 1044957171152568368) (lf 66526426865689) (lf 66526426865689)) (lf 3473755) (lf 918826688061177896)))) (node (node (node (node (lf 581639) (lf 963862685677174824) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 983112) (lf 12819226795) (lf 12819226795)) (node (lf 120410617757850) (lf 1071984267951456326) (lf 120410617757850) (lf 120410617757850)) (lf 3375473)) (node (node (lf 46732801122309) (lf 112161729380396) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550600218) (lf 125358687682646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131407277777063) (lf 774702703623634968)) (node (node (lf 6375596055) (lf 918833288083767348) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 127552475807752) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 6862945485923151052828)) (node (node (lf 15503581351) (lf 1035927976699232310) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 127556502716438) (lf 46734814781461) (lf 46734814781461)) (lf 3408169) (lf 117658213859356))) (node (node (node (lf 80999653353768227677749252) (lf 1026913082071089192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1053954470105055308) (lf 3691421747) (lf 3691421747)) (lf 122610245099679) (lf 3219847)) (node (node (lf 2214797335) (lf 94566053838892) (lf 2214797335) (lf 2214797335)) (node (lf 12819325111) (lf 1053962167626055770) (lf 12819325111) (lf 12819325111)) (lf 1925227) (lf 98966247473176)) (node (node (lf 10805829785) (lf 119858847760436) (lf 10805829785) (lf 10805829785)) (node (lf 100344827939109294114947084) (lf 7969930263337716285448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986667575) (lf 774704905331245084)) (node (node (lf 128104447402121) (lf 954865383637680186) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232641372183) (lf 7674611236765148987428) (lf 52232641372183) (lf 52232641372183)) (lf 3277113) (lf 10469965852))) (node (node (node (lf 1695889) (lf 810742498443296812) (lf 1695889) (lf 1695889)) (node (lf 33538661720085) (lf 963886874932985940) (lf 33538661720085) (lf 33538661720085)) (lf 6778806339) (lf 92367030124555)) (node (node (lf 118757994471560) (lf 7822239241346715402292) (lf 118757994471560) (lf 118757994471560)) (node (lf 46734412161093) (lf 125352379547748) (lf 46734412161093) (lf 46734412161093)) (lf 7315693645) (lf 8043699234030272217112)) (node (node (lf 1351717) (lf 12080578612) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1044943974596919308) (lf 7449862223) (lf 7449862223)) (lf 761917) (lf 7822239228152575868956)) (node (node (lf 129205167038635) (lf 112157702848584) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106603545) (lf 8191327237512327004198) (lf 48934106603545) (lf 48934106603545)) (lf 3490125) (lf 8486313014205142695976))) (node (node (node (lf 10805715081) (lf 102266124582956) (lf 10805715081) (lf 10805715081)) (node (lf 135252682399910) (lf 8634112170965712289876) (lf 135252682399910) (lf 135252682399910)) (lf 128108474425541) (lf 702645109585575960)) (node (node (lf 33537319477275) (lf 102266661453876) (lf 33537319477275) (lf 33537319477275)) (node (lf 15436792007) (lf 127554355683364) (lf 15436792007) (lf 15436792007)) (lf 1657386792662171696) (lf 119856968712216)) (node (node (lf 125905692598437) (lf 918834385984782390) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192777) (lf 7969930269934786052116) (lf 62128917192777) (lf 62128917192777)) (lf 3244303) (lf 7822338307344378200092)) (node (node (lf 90673421238059478307602444) (lf 119854284357704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426767385) (lf 1044949475510583358) (lf 66526426767385) (lf 66526426767385)) (lf 3440993) (lf 92367030386728))))) (node (node (node (node (node (lf 872488965) (lf 918826690477129768) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 8053850184) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564360344) (lf 7969930296323065118788) (lf 14564360344) (lf 14564360344)) (lf 3424613)) (node (node (lf 14027202705) (lf 94564443029548) (lf 14027202705) (lf 14027202705)) (node (lf 8120623145) (lf 128657088397396) (lf 8120623145) (lf 8120623145)) (lf 1044961022799544484) (lf 85772107743256)) (node (node (lf 85837127663780156267462668) (lf 98962489540660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 127557308424272) (lf 40136939708425) (lf 40136939708425)) (lf 1007735) (lf 1026904285978066968)) (node (node (lf 56628540153895) (lf 954863183003811894) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 1044957169273520148) (lf 1728595) (lf 1728595)) (lf 3195163) (lf 918820093407363100))) (node (node (node (lf 92369178460297) (lf 981877084186689576) (lf 92369178460297) (lf 92369178460297)) (node (lf 62125695688749) (lf 8043744298613848326220) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510321749) (lf 8191327260602071187536) (lf 6510321749) (lf 6510321749)) (lf 3359091)) (node (node (lf 117110136348821) (lf 963864884700430380) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155454618) (lf 117655798153302) (lf 104466155454618) (lf 104466155454618)) (lf 9076870068535266394278) (lf 774702706844860440)) (node (node (lf 14966579355) (lf 954862084565925940) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 7969741112153366380552) (lf 129206509478091) (lf 129206509478091)) (lf 135255098540210) (lf 8486258964412544385052)) (node (node (lf 2751782949) (lf 125356540198966) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726246480931749908) (lf 127557845057558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178801) (lf 1026906483659112476))) (node (node (node (lf 112711552868493) (lf 128654135607336) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 1026932873280389196) (lf 12550840499) (lf 12550840499)) (lf 53332690018385) (lf 3473789)) (node (node (lf 5972893717) (lf 1035922480349102124) (lf 5972893717) (lf 5972893717)) (node (lf 860289795624386718) (lf 15301640288) (lf 860289795624386718) (lf 860289795624386718)) (lf 130857656139946) (lf 100065759117336)) (node (node (lf 725166411895472272) (lf 8634103146174271488052) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912724033677) (lf 1044957168468213768) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264583256) (lf 810733699665920028)) (node (node (lf 1044931881915957412) (lf 102262635233338) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 135804653084887) (lf 8191327236412815376420) (lf 135804653084887) (lf 135804653084887)) (lf 3547567) (lf 774711502401011752))) (node (node (node (lf 1187857) (lf 8043600165833586163756) (lf 1187857) (lf 1187857)) (node (lf 99517749035156) (lf 981901273442500692) (lf 99517749035156) (lf 99517749035156)) (lf 15772475619) (lf 12080021515)) (node (node (lf 102815008792731) (lf 819754095744565300) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 15435956326) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929871) (lf 7896161310237346398232)) (node (node (lf 55528894341157) (lf 954863182198407222) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 1044957168736649228) (lf 13893198023) (lf 13893198023)) (lf 3260675) (lf 100066027552796)) (node (node (lf 1417261) (lf 116554675683400) (lf 1417261) (lf 1417261)) (node (lf 48934106505241) (lf 1044953872214982698) (lf 48934106505241) (lf 48934106505241)) (lf 3490133) (lf 7822239234749645635624)))) (node (node (node (node (lf 2483134469) (lf 954855486422417448) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1053968763756265544) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357961242) (lf 7969903275824812474438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359079)) (node (node (lf 29139004465171) (lf 7896125292435443646508) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120606745) (lf 981902374027870294) (lf 8120606745) (lf 8120606745)) (lf 61029808365639) (lf 8043537104443686584344)) (node (node (lf 87971467575444) (lf 12080185396) (lf 87971467575444) (lf 87971467575444)) (node (lf 48933703852101) (lf 127557845344344) (lf 48933703852101) (lf 48933703852101)) (lf 1007699) (lf 1053925883742339096)) (node (node (lf 10847144912192706764806) (lf 963870382258569270) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107619411) (lf 127554086502422) (lf 6107619411) (lf 6107619411)) (lf 3244321) (lf 8412670146501176623132))) (node (node (node (lf 106507) (lf 1035920280117837864) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 117661435084876) (lf 11879702701) (lf 11879702701)) (node (lf 6241820701) (lf 8781650092559614853200) (lf 6241820701) (lf 6241820701)) (lf 3375481)) (node (node (lf 954862087519273109) (lf 8634058105779951190060) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124077) (lf 119854821277786) (lf 4094124077) (lf 4094124077)) (lf 9076870067985174806694) (lf 7527082313574408159256)) (node (node (lf 53328528777241) (lf 8486466143189543338036) (lf 53328528777241) (lf 53328528777241)) (node (lf 128656686547147) (lf 7305793433487435923464) (lf 128656686547147) (lf 128656686547147)) (lf 958517) (lf 6641602571436743295004)) (node (node (lf 2751782921) (lf 12214730806) (lf 2751782921) (lf 2751782921)) (node (lf 119311307415701) (lf 7969876233336327274528) (lf 119311307415701) (lf 119311307415701)) (lf 3424565) (lf 10469769244))) (node (node (node (lf 112161729937549) (lf 6715425585324827770924) (lf 112161729937549) (lf 112161729937549)) (node (lf 1532083) (lf 126457528238156) (lf 1532083) (lf 1532083)) (lf 12986944728738600517712) (lf 10200743943)) (node (node (lf 88520954912905) (lf 128654404042796) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450145) (lf 15704342624) (lf 1450145) (lf 1450145)) (lf 7584194667) (lf 954846689523990552)) (node (node (lf 1859749) (lf 1035926877858742324) (lf 1859749) (lf 1859749)) (node (lf 112713499443340) (lf 765688905285681164) (lf 112713499443340) (lf 112713499443340)) (lf 1007725) (lf 810733701276532764)) (node (node (lf 1400875) (lf 1053944575440011322) (lf 1400875) (lf 1400875)) (node (lf 1108007568621101266) (lf 7674611237864660615206) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3490121) (lf 810740296735686696))) (node (node (node (lf 2214731785) (lf 819749698234925100) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 1026937269984690260) (lf 4228309031) (lf 4228309031)) (lf 55531981545509) (lf 102262634921995)) (node (node (lf 119857371906203) (lf 8043618184630142189620) (lf 119857371906203) (lf 119857371906203)) (node (lf 125358554316997) (lf 15704457322) (lf 125358554316997) (lf 125358554316997)) (lf 131407411994799) (lf 116558433779736)) (node (node (lf 11611218085) (lf 1035927976699035702) (lf 11611218085) (lf 11611218085)) (node (lf 16040714439) (lf 7969714097152671875092) (lf 16040714439) (lf 16040714439)) (lf 3178761) (lf 102265050841116)) (node (node (lf 33538124898341) (lf 14227767368) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287332377) (lf 7969885249331675054128) (lf 53332287332377) (lf 53332287332377)) (lf 3359067) (lf 100066832859176)))) (node (node (node (node (lf 73735) (lf 954855487496159272) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 15704342600) (lf 11879702699) (lf 11879702699)) (node (lf 122060489244874) (lf 8191327255104513048646) (lf 122060489244874) (lf 122060489244874)) (lf 3441003)) (node (node (lf 46731190542357) (lf 8633995055385167888428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1035945568885276758) (lf 1531963) (lf 1531963)) (lf 13208400238163494748198) (lf 92369177608216)) (node (node (lf 6375612447) (lf 8412634130898297126964) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039095364) (lf 720650709317632008) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 679987) (lf 10201530392)) (node (node (lf 12282306727) (lf 981884780768084022) (lf 12282306727) (lf 12282306727)) (node (lf 14698602707) (lf 972868784883023894) (lf 14698602707) (lf 14698602707)) (lf 3211559) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 11275075624) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 981896877006602316) (lf 11879686289) (lf 11879686289)) (node (lf 53332690001999) (lf 1071984269562069086) (lf 53332690001999) (lf 53332690001999)) (lf 3473785)) (node (node (lf 84023517546408279848181766) (lf 1035922479141093420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094009373) (lf 1035947769116541018) (lf 4094009373) (lf 4094009373)) (lf 128108541542568) (lf 8412526029114077249560)) (node (node (lf 10625756950164750401552) (lf 981883681256456244) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535388921869) (lf 7674737322161552801800) (lf 44535388921869) (lf 44535388921869)) (lf 8121147447) (lf 7527046286976412385308)) (node (node (lf 10920688686960707141640) (lf 12482838586) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 117112082825364) (lf 1044957170078826528) (lf 117112082825364) (lf 117112082825364)) (lf 3178809) (lf 128653330300956))) (node (node (node (lf 81605370723245044590002182) (lf 810742497369554988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094074917) (lf 112158240014412) (lf 4094074917) (lf 4094074917)) (lf 1859683) (lf 810740295393411079)) (node (node (lf 87971199090824) (lf 6863008549512073887796) (lf 87971199090824) (lf 87971199090824)) (node (lf 46734143692867) (lf 126459138850916) (lf 46734143692867) (lf 46734143692867)) (lf 7584194661) (lf 1053925882802536472)) (node (node (lf 1466539) (lf 128654940913716) (lf 1466539) (lf 1466539)) (node (lf 5302214727) (lf 7674584201973245181964) (lf 5302214727) (lf 5302214727)) (lf 958525) (lf 98966515908636)) (node (node (lf 129204361732267) (lf 12483231802) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 7674737338654227218470) (lf 53332287348821) (lf 53332287348821)) (lf 3391821) (lf 8043591156435308150824))) (node (node (node (lf 10805715085) (lf 8412553061706957799468) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 14227865684) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13134604253569890156580) (lf 6198808653873847435288)) (node (node (lf 1286173) (lf 8633913994989921583156) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 936825696562053132) (lf 127008023109831) (lf 127008023109831)) (lf 131407076245678) (lf 981868288093667352)) (node (node (lf 15369347237) (lf 12214403126) (lf 15369347237) (lf 15369347237)) (node (lf 53331750395977) (lf 7969759133148945661972) (lf 53331750395977) (lf 53331750395977)) (lf 3244301) (lf 85768350007324)) (node (node (lf 90673421238059478307651620) (lf 1053959967663112264) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526963769417) (lf 1071984266475061296) (lf 66526963769417) (lf 66526963769417)) (lf 3490139) (lf 954855485617012776)))) (node (node (node (node (lf 40134926082057) (lf 8486466136592473571368) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 6510321755) (lf 7969930299621600002122) (lf 6510321755) (lf 6510321755)) (lf 3408241)) (node (node (lf 83417800140907063963435012) (lf 954857685445673004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178115550791936065562) (lf 8634112172065223917654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 135805324288199) (lf 7527046284777389129752)) (node (node (lf 10805829787) (lf 112162266251316) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 7969714090555602108424) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 7527028272577902870556)) (node (node (lf 15503646887) (lf 1053942375477149750) (lf 15503646887) (lf 15503646887)) (node (lf 48933972254741) (lf 936857579513495574) (lf 48933972254741) (lf 48933972254741)) (lf 3162411) (lf 981870487116922908))) (node (node (node (lf 81000833945388945089052676) (lf 125355600674856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 112157703012428) (lf 3959857203) (lf 3959857203)) (lf 122610177982670) (lf 3375485)) (node (node (lf 1677910025) (lf 11543511084) (lf 1677910025) (lf 1677910025)) (node (lf 12819325103) (lf 128657491050586) (lf 12819325103) (lf 12819325103)) (lf 109412288176133265261609034) (lf 819738699897421848)) (node (node (lf 88521223381137) (lf 1035926877187604532) (lf 88521223381137) (lf 88521223381137)) (node (lf 100344827939107644646129676) (lf 1044949471886704648) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577781975) (lf 774704905868115996)) (node (node (lf 97318121808009) (lf 116560715481146) (lf 97318121808009) (lf 97318121808009)) (node (lf 103367511432038939215151174) (lf 7969759141945038684196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359035) (lf 6641602578033813061672))) (node (node (node (lf 1433759) (lf 810742498980167724) (lf 1433759) (lf 1433759)) (node (lf 93091568025196665124454420) (lf 8412679184486756958292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7181492323) (lf 11274616839)) (node (node (lf 972865490711117960) (lf 7896026217641687826484) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55530505183301) (lf 15301738596) (lf 55530505183301) (lf 55530505183301)) (lf 7315693613) (lf 918817893310365720)) (node (node (lf 29140078370853) (lf 8633913996089433210934) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448523) (lf 7969930265536739541004) (lf 14027448523) (lf 14027448523)) (lf 14020074998952721350716) (lf 819740900531290140)) (node (node (lf 12550791339) (lf 112158239719496) (lf 12550791339) (lf 12550791339)) (node (lf 53332287348809) (lf 1044953871946547238) (lf 53332287348809) (lf 53332287348809)) (lf 3375445) (lf 810740299420041256))) (node (node (node (lf 11879456905) (lf 918828887084433452) (lf 11879456905) (lf 11879456905)) (node (lf 3691421737) (lf 1035944470044786772) (lf 3691421737) (lf 3691421737)) (lf 125909316706469) (lf 7822122132363240767512)) (node (node (lf 15944730714125) (lf 918833285130944564) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200178887) (lf 936857582399258694) (lf 126458200178887) (lf 126458200178887)) (lf 1657386792527724592) (lf 83570400690200)) (node (node (lf 125906229469349) (lf 8633995060882726027318) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027440332) (lf 1044949472692011028) (lf 14027440332) (lf 14027440332)) (lf 3260687) (lf 7896125283639350624284)) (node (node (lf 97318390292645) (lf 119854821228616) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441764505) (lf 8191327250706466537534) (lf 119311441764505) (lf 119311441764505)) (lf 3490145) (lf 11274879016))))))
set_option maxRecDepth 524288 in
private def p23461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33f6194841699f717ec2274cf98a860ffc1e74cf781d6106267ac5e3074533ce309863e99e30fb41d183a1011a0b5408a835102560dd422a4cef872a105a663c421198d33b60ee84c699d7118c2424ce9990e151a673c5db0be9335e11f829e806b00d40178cd699cb18cc30b4cd786f60cf266ac45b097d331e1c5841097df08741518cc697db119c2624beb97da2fbc1898bea97db0c1c1868bec99a310ec1cb8416816709c40594c8380fe335a636c183189f09241324c4387260ec261ec6070be6103219cc38b081900fe12282628047001c18883390046334401f464d88c6120a325c41f0c4d192616080648c8304a4320464789ee13d423384ca8c8701fc014458d8b1a04ca320c22318d918f61b184448c770eb463a41d383a6335231ac23f053118b619c803e878b0f1417c4581844613da002c581000918a623584ca8b370dbc17d41d38b3616f414940338066074a2cac0750055161e32285ff089d130e035800f03ea130a13ec5dd0c8909d613a851f04f9000601a800083a708340e944c3805e165200dc01b0b0d0f361e683ce807b00bc01e44c1862a320a010c0170041008e00b8022897f152426144798a92130223bc549097d10362a5840c864714ac23b42f58a5611e20c5c01b031501060178040832700d4191401d803a0bd20c7c01b031d064600d8192816b006c0c84019803202d205bc019016d02ce00c80b2864300d4190403f805e00fa312c37b1879097e297825e874b14b41d243a98a5a0ea21d3c52d074d0e8e29683a28533153414c44118a961042207c54b081d186e2a58c42853f153414f429d8a9a0a7214dc54d05350e8629683a088f714ac23d44738a5611ca23ac52b08e9181e31a86288bdb18d42f646018c6a181a2ebc6430c81171e32185d68b43190c2d045658c5a15922ddc62d0b7515e631d85788b8b171c2e245b58b8e16d22d2c5c70b49162e2e3858a8bff18042ff45f78c0217da2f3c6010bcd177630085dc8b9f18042e746198c4a1862308c6250c21176e31285da8b9b18942e646098c4a18222b3c64d0acd184e32686128c1f193430745bd8c3616f22c8c61b0b21158631e85608b2718f42c9455f8c96157a322c6490abd1906320855e8c7f18fc2af462b8c8e157a313c6450abd146631585188acf189c28c40058ace00122b2c565000915862b0800480df01bc00b8c4e99ab006c66a4ccf8a96333a671c08518c9338603a8028989f313c01045a38c4a168a66fc4630995167e039822c83a7167c0e94cdd8886111466dc397083915fe03e802880af15fc02b4cd9810e0d840324cd7838600aa2c0c61b0b01161e2c3805699ab084c0c545d18c7a17422bcc57900ad15c62b885aa8b0f161c0c840e5800a015c072856099a7052c1034c4f989e04ca01ec01700d200f40118cd18ae215da667c41f071e10d420745c18c861702666c07f0055332e03c8203009533260a0810e990f157c31886430c8115b62b685e68be3190c2f846338c6a18ca2f0c6430bc1167e2cf8c870459331e09282c6998b0d940324cbf80ea012a2ccc62d0b31313e2c785718c5a15c22dfc64d0b7d175603082c68b9314642af8c4f0c4d16a623a816b8a3205ac30145878b0e16620c6c01b031915f62be80568b2b00f42bac22d0aea18f42d4458980e6169a2c3c62d0af9160e31d85828af7008402b8cbf0add15a631d85948ac718ec2e440e58c7a15ea000c0e50b0e16242b185690af6175402b80010641330e039813300ae32fc2c645858b0a186c2cd416b8c9a189a009c25b002605aa30ac6430c29330610e81e48b4f08b402b85a7197f18ec2bc4cbd80b2188e02d82c68ad715ac3114cbb86ea0d2265cc17f04c532de2a1824d04f132461fb837d192105560a981550a4d15b62b68638996b009406e4cb38a66151a2d6c6430b5932ae0508caa877f14e417983be9957091413244538abe114c65586409963114429683890bfa178c1d14caf814232b612382649957190c2fd4ca9827e329e051810e994b0e4c1ff8ca381460eca650c0a504c918a631485188bc718d42f1401f803e0f9c58c4c9f8bbe17be32685ee993b14642f986350c5117ae32685ea9937093c15345af8c6a16ba64cc143008a044264bc53d07c602c41e04c9585ce0d22649c329069132462a3844f070b18cc31a85fc86ff0dfc02e8384991f14b41ec8389074132360a68c8b82960aaa644c3670665321e31d85a6990b0174030814699070c2459d4c8185f614fc17c4c7f80fa033c0144c7d848e098a63dc4d718f314ac23d8c778abe181c31a864498eb05340a78526879b14fc1e68c7386ce0bea638c36705f131be1b4833298db0dc40324c6b8a3614841e74c6980fa03540144c6781a2101a632c3630705318e03f81bf005531860e0802a87a70f4c28e83cc98bf0f3c1e6853f08830d8417d443f8882018421f4c5d810200aa62dc081005131661a1835f0659315e1b082f898ab14940bc826298a7108c2a5831f09a61034628c55f0bde313e326863e989b18c4302c6430c09312e2af85a30c4a191a624c5250a3a066c13d4c478a4a14740928278988b152c211831f0821310e20f840e9883107c2a58435071e103261fc3df06ee30e261ec4d908520cea4b4cc3d12d20fdc4c74c3d87c20f944b645478a52151a61dc37906fa290261cc2f3062d) (q (ReplayFast.packedGroup 6 0x361c6728cb29cef0a0c14687ec9ceb14dc4ca4e738d7a0a244754e7186660d7c1a84385870a151a737c5290a56252a736c1411a5939ae030833299f717c467d4e6985221af2733ccb312a53996146881a9cc70df427d4e618466082a72fc3a90742096c6ca4cd589a2335272ec08d1a59396e241848902fa12e272cc13900c9395e09f80ac9cab039c0884cf18c6218e42f085ff19e1381e71787571a170ac447e45f5874e14162f3860a8a07342c2818505097e17d42084d0b8c7e342c2f78e069ca70564728c14b0909393e2a082769c9b0ad43de4e4b87da0fc45044e49851a211a28bc5170745021604283829c8f0dac27a4e458bc609641d14e4386fa040a720c2b50f6538fe30a8e3d8c3e13ea71dc23302fa082a058c2b50ef5007e54d88371412269438180b1003d38e604d80990d0d278e1f083f713c5327e1c58c9f198d38de14388e2993f327c1d04e3587da0ea266bc2ad19ad38ce11b820a9c631394541449385e6124a717c2ad056a1dba30bc617097d38b60a584889c5718cc714c5470a6a24d2713c2e1191d38963dc809b1511388e294852d12511da615682b50ed1342e2a48d0a9c43348423a4e1f899e2b7270ec3eb07da282a50ac3eb07da285270dc09b0f6938662f086150742144c25f4e178056035a70ac3eb07da0f5c4fc4e1396261bb41f086e695b32bac26b8ad89c2314dc47548f78a9a152447b4e0f87d60fb44864e0d8a92255a6e5c3ed07de1aea4a3cdcb128e133c4a44dcb89ae13444aa4d8b8862362a6e4c3ff1aa12ea62688ba89b8f0dd46e34d9f9b92372a6b3c4211acd18b62688d9e80db01b43164e0b8246111201ac4d90069008e0368022807b001c01e4413824e104a69fc4d11a7d361e2678d869a6701fc6994d27884e349a700ce01009d382617583b09c0f144c2084e0581d6106a701c0eb083214941554e0180ba0cba6ffc371043e01921e2c36d078937f61bd844e9bf714bc2a682ad0c5537e628f82a49bef059c0fd4df581d6377a6f9c24b04ed0f7604c83dc843308640d04df189ae11ca6f7c52504f537b63ce82b113812ea61718d3e96ab0ad415b885e81f303e45aa8ba8962b031458c80bb162937ae29c853515d12c4e06280c1018e2c4a6eac5430a820bf26e3c30b1ba913066e08b3f09822d126e0cdc71b8137a62a1827a9bcf0b8c17087f49bcb284c16f8a4e941f292c16f8a0e9bc708540c54de180ea01326efc3950831377609380ec9bb711a429345978d8e1af4141871689e70aac163441386d2104c2214009801201c401044f189e2018c279457583ba08120b6c18b02da164c2cb4041841e07d42ba80409bb313742394dd7884234f61c583a096a7135c27d41039a7a115207cc10301f22d4a00cc11d077a00626eacc050622304a00dc20f0035374e2418521076d374620384051b9f0e4c1db404183ea01026e6c56d0a8d36ee6dd83169b9730141898c189b930c1c1868c0a9b8f0c341858c289aa3150c6a84dc596760c1459a4dc3884235926e0cc13062a30626dfc45b09a211d26dec46109092ca6290851b07a106960d28b289b77173c31c4db9897612e42308488895b116423944a9895a146c2544db7882e03ba686c3931a1936d619484c49b6701241a842d385a60c826d8c16709be11ea5b5c38907412c5e0608b16818b032406280bf16d52cb660d8491186d06960d28b2c8427084c64b4daf88c212aa2fccd9719f5084e2f585f882371484292815a81670d1419640898236022405d80b28323084c0c84dad821a03b26d5c32519a136a6315861908ed17d630c85f49b4f18c430284729b4b138419d4da3872636862a185269b3713746cd4d9f85c2367622d84729b370b7c2394d99824234ea6cbc4d7084e0fac1708d129b2b144c1ce82f49b170adc6c54d93809e04426c8c329069d363e2ee860a9b1b0ba42414d8b89c200ec6c4c62b0bb60d0213ec42904fa18926c3c4e508be11da6c2c049040d360e30086209b03175c28783a29af310d46bc4d7f8a76117c2e44d7d86f213ea6bdc4590a5617226bcc0b1171a032458d4d7786f6161a6bacd3d08a135ce2f383a09ae30c7c6204d6f8c62151a6b6c52304c535ae30485b09ad3116c23a440d863e10326b3c3ef1acb0e2c1d143dd87120f741d145e98b6a17a26b1c00700413586315856b09f5357e315860908e5357630c847899e733cc23c4d5b8ada0e8a67accf50c4d356668b83a09aaf14a42a386311aab18142eb850d08e92d5607f8b549aa7204440082df0fed35461c98d4f879e0f446a6c36d05f5352e0ab81590a4d352609282a301d9351e1b782fe9a8b351459681af17a535160d581b51651350e26b8d289a830e5c67b4d3f88b60bd269ec5ff0c8934ee10e80649a7315042934d3780ba016c27a4d3580ba00aa699c219037208ea698c079009d34be15e824b054934b602481149a5723f4159887c996315741eb8cb0972f09c45cb4d2988b211d2693c38907ae0e8a2d4c4590b51349605082649a470e541d84d218c02185a68fc049041534760ae82629a3718ac2b584fe9a330d141744d178bce191268ac3950765344e2f0860508e6144c1d04d11872a0eda687c24704cd343617383b6876b0e4c1da4d0b8c56186425f4d0987260eca683c3290839341617384889a07150c13c4d01830231f267fc4630989) (ReplayFast.packedGroup 6 0x18fc2f786270bda10d4620838f199e35d418f80e102563a5c08789850146325c37244138072104c56185030daf0acc46a4503883e152c297855f0c8a16d42ff8c95086a2aac2328f331a1a34144d8808d02ba3a6201cc4130dae140c1738a9106fe00e415988d3116a22741bd831f183e0ebc12c8b7a80732a441738eff05aa152429780f70c5619142e685db0bfe3cbc45a8a39158228044fb81030682113c68d831b022e00e4114828f00dd3cbe29785490c56176c17382d51e963d7418f827d06760ddc50d4a9187c20fec1fb86db194a27ea281c6d715223cbc77f85030566234c45a889d06f60c7c7a488ab194a3d7e14786a89e9310d467d8c408a072a442a4852f0c4e18cc2818cb3157229447a14503952215247a58f5d063e140c297862b0bb609447a4837b02060cf40958037022a028c2cbc28f0b2d3d765178ca51eb70a3c3724f4b8a9214bc31f85ef086a333c1c78c5301c20a0c74b89849e5f3cbc1598f331d6d3cbe2098f5b0dae152429786270c8a18cc2ff8c951e9610d47974f4b952211947998d05196633a429b8f4a9eb7107c797cf331e852a461ea83e107f60ec41dc839301461bd236bc52f1e622afc467841f0566189c32286330bfe2a441738a5515da0dec36b4abb851e1c4236bc41f0dae32cc2278ae3086a151c2308aa51dee3c7a548cf331d45225e44b84d309aa133c44c49fd8df6329454849f786f60ddc4fe46d787f60fdc4fb8ca50dad22be4578abb09aa22c2457c4cf09b622ba786cf0d1e5d3d667ac84d309aa226a7acc8cd09c2294a64acc95069e0dd422783d507620ee42908525021a322c6824f5789aa133c43646f9851e1be234fc28f0d3d3d561bb8c209d9b028c7664f538a82066c23084b1094d3d462978acf117e2ac42a482b309aa3d4416a82e71dfe290c504862b063e176c6d2837915a53d4656a8f331e753d3e15e8df29e9b0d941c145039d2e34bc07081cf0a053d1e0cf8f458956129c79ac36f05f1104e79a83690826110c79ec12919353c8e79a8e9d114a232c79a8a7709aa0acc2a4852f063a2a2c5368a8d083e18ac31f86190bde361c6208a8314ca118429f8ea5063a092c29383871e453cd679e8df511aa3cd475b4f41850621b279ec8cb1e7a3d0426a82b31bea1524297831d1e8e18ac2af863f0c3216d42f78f4d18823d127a6cdf5063a3d246c3833105ce1194244815d1e9608f412f8283011a34345554f4b932a26a41c9853f18e93d264d78af115520a2465287149e8f107c7a2cac31e870a0c4cd4f419bea3cd279fc997084625f279ecdf51e6a2b5479dc28313493ce614786c29e6f09fc41a4f3586620b9c799ce2d1a5d3a9e15e8d2f0a863a9a798c54b157d3b162a58ec49d3b366474e4f2f95d6136c4664f279e4e2bb2796c03b15e53cae1278dda9e53059c63c4a518a823aa2465caef05063c6c4d54897912e294427088ca9e4f136c467489789b2136c44b4f258bda17ca791c4111e43038474b4f1f8a6e26aa2d3c2110b4d3c7615e82749e3734bc15e815104e93c6646784df15b51cee159873a93ef0f841fb89f69e2f10ac3ab4f1580560372789c5af0a2b145412f4f1185661cfa787c0a308093c3626a88d49e172b0c20f8ad49e1315046ed4f0780f2012a782c7a3155e10943d647a3883e10ac3d14f03922a108c49b4f018a7e101277ac5210a3a3bd23a6c74d0e9e109449b474d883e10ac3a646c5851e1b1277fceff083e10a451c4eff9486108c5584efd86ee113a77dc3f708ea3be662685469ba7028c6e94ef78496368a77ac19f095d33a62948ce89de7148c1524ef18b5e180412f8ee305e93bbe1ca8e089ddb0a0c4be4eeb88ca05cc2424ee98a66293a773c3f711fd3b9629f85269dc70b5404683b69477250c21587548f1328ec3c484290f5928ee218842b14811e1651d842908561e1251dca3b08621e9a76fcedf14863b8621887ae9dbf10a4215878a9dbb2b1c2148a489db73b6c48a84310e9d3b6e214842b0e913b662978a7b0b92229276bc16710d53b561708ed39b3a35ce6b9860a9da30e2c1c48a909d9f0a2435b4ecd82820452765c283134d38b62328e2c9d9313741718d589d8f023412f4ec587163562722ce450bb20cea434c28310d1219e14188669d870b8c6894e95857a066c74a4ec18566059c31386011a7e0b8450e4eb7850621c22e4c2b31d6d095612a85c89d7f108421389369d7b1084216842714613aee14687ca9d73059c4464eb782ce3a1275ac0970d793ace0b187ca9d63109c3af453b847a14ec2b34eaf88ca1212701c283130d24061fb89009b330c940758e03083214842928c8b054e12241a281111cae3662756c54104f53aae20a85269ab314b46ac43dd8a5a0f743224ea99a5e0af47534e57808a044472b81128a2f145c12f43dd8bce0f72753c1511be53a96141898c9d470a0c4d54ea18506219274fc4d509a6215274ece0101d604440898e9b828202b274cc23d04bd3a5e12582bd054d3a562a08df28f1b0ba4244477d9d2a3a5c3be84290f193a5e215843114413a562168427085e1e0a749cd6b04bd3a460be82049d1f07346f0820a9d1b0a0c3ad4e8b9a2e0ea2744c367065d3a1e29282a69d0b152422d84d11d0731dc23a4da98a92116c2688da89d030d7c1c14e7f80ba0cca73ec53f095d39ee11981c69cf3))) (q (ReplayFast.packedGroup 6 0x3a94546436385060d8c4c349558d5a0b5415e801f01d600e425c853f14720e1c4aa839912563afc1d085e70c722574589ce110a8d2556356801f097214fc51c838705aa0b3415e80eb007214bc4aa8b631e1a36942f58aaf162604545d2c08d074e179c36b864496c70a3458ac2830fdd2c4e1ea810d0b2a037c58980da955f3c3452ec6d71ab1255615e80391272262c13f881892730a3414187e68d5b119424481730d59240614183ed04291ab615f80e701d6007c2448149192e011403286ad09720bdc73e47eb85061faa356cf4d1c8e0d222f5c42708422aba23ecaaf071629d21ccc373121a250c1f5892886e70dcc707890086e7241c1f8892486c70fdc4b34215930e0fc44b640db8e021b641f586ec803f007c0758039042a3cf42198445064a0db41b88363083a0b541c3851d0a42149435582ab02a212bc74b80db011a11f41cc83731c5111f63558a8d15aa109c1d285e10bf6113c50e837d15e10e66141898d074a179c31c8cb313510dce3178953121e24d42f583be86c70d8c1928348842b366470240db8072007c075810f0226036c68c841d0a4a05b616682a681b7007c075810f059a38b415440c586d2111205dc0451a320d1c1b98064803f00e4200816d003e3a6c12780ad1d5e03740b980db1cfe00aa00fc16d007203143558401003e394c69780ba82db10fc01c80c50d5610044aa89451ae21ab41cc8e9b09022f1c236847d04d63a5c15e810d0dce2ffc5b18bdd001e08540d3816c8d5b3c6c05dc9451ae210fc35886ad059a1b9c05d46ad970204545d9834719c2030c613893906fa1ab24aac039018a100478d801f07323a6c23e44a186fa2dea24cc4271c6911f6240847d049e28e40568545094212c40ad849905a2320c06e4499815a0a8c72b8f14803f007c7298955059a37e424c4955818a007c21f803908021ac42548115068e33844aa844b98522ed42258c32893300e452e401f818a120478d803908021ac4254849902560b3c0a182cd00521b9c0e28a5d0a3e14c415382a501c2042c0e7801e94bb0e6451c46e782a2127e12782a4893300e4240847d087e043c1cc811501ce011468c83470dce28e428f8499093e12841b989e382b6077c03246e78a8a28e2254cb150951007e01c84011e361ac4016852f003e1b9c1a6837513c617ec2fe85f10c66151c7868da51e4e0acc081842713e7107c53549e388aa232e213841f14d91b9e062843f05aa0c7479188cb084e327c56184270a8e18c46788e190712133c54746b182820362355c4a91c2a278c54644a98952297453a83e513cd12a656a83db07e227ca1f4c2f90951036e645810d069a05cc62e40bb87d210fc4a28d7117022f745d280bb04e61aaa062c43f007210043738c971c5a036c358824f19c23d446b882ab1686043408580c50d792dee20f8cfa962b38543688a6307be27b2374c5370a6626a2373c6b101b600e464b8ce11c5a093c15280ad059a1b9c70a8e128dcf325c716824f0556038415282cd00720e6451c853101b602b467086b108022c545bd834906ea1b9c37d86f30dda108467d46e78a8e18c42f887110a921b9c21384130d520acc67446e78dce333c3744b7b887e0c7479187170a8e18c42f88cc70df9255658a87028d63036c01c8401192e33847168d2f08ca12240b9801e81b700e42008399192e3ccc1278465147238b42418545055612c4086859501b500e67a486b100720e546fa80eb083a0da45bd403980721ac4173833112ba25546528ea71ce53d8e1fd8e2b87ee1ab24aac95d06fe10fc4a28f2f1ae23d444aa8f61089e38ac2fe4f6186f60df447f4f5d8d6a3d561fe89069ea33d441fb83df12653d46486890387c2240a67dcccf086a33ea1f4c3e9128624cc1f186ba9e97117c27284789e1f14dc29a88de9af314dc6744939926224e435c8d7911cd314e1d88f0f076d1ac635883951bea03ac1d8841d1e7a0da462984449e93091c74cc0a704c9255648d893912aa242c18f8f549ae324f4630c43512691ac601c86b1072632941db80a712ba39cc1c9854314711ac601c8e990146029c630895d1ae20fa635886b507d224b26b8c95d128a38a431885f112ae24f448f8d7112691ac61fd83e10d613ce611282d09d330ee474c8404824304840874e9998c235de0a081151d32013a630cc611aee3ce420283b09e7314842928d051916043464b4c61814605041db81150a420114682848318c2035a48cc4e112313cbe214841f12251b461fd83e107ee1b42378c6f107d20ff44f946f18daa0f943784f279166333c4544e9980ea035a738c46502b532a605181131952013a6d2c54b0a922af24bdc429083e25ea6bbcdd10771325e738834e992b0d3c03d8382931f14d429b898e807300e41ca8df501d610741b48f3d088a2dec1d88c53878e28e260fc4291aed2dee173832e95230a0c79c4a39849e119429340398072104e79384d5099e234a01ccf510072104c1738eff158614bc36b854b05ce0b5431585db15de296c46a8a1d063e140e1bb8da4882700e42098eff158614bc28183d507620ee41c980a314722a4415988ab07c61aa2548c3d507620e4c1c38a910dea0fe44fd4a91886a0f8c62986e494732a941f187108a071b5c2a5852f0c561864577850314b60c7c5788aab1b0e3294574871714a20a044d845038a96) (q (ReplayFast.packedGroup 6 0x7cc67dce2117b9331e78c84cf09aa13444604cbb9582333c5544c5198a2333a199c05900c20e0c199834897bb116c23c41fb82ce07ec5ee8d68993f03ac67b841d1e7a031264dc54918ee36725eec5a50c1929a6213841f14d1248e213841f124517e61be85f8830f061c5ed4a6d9b2e38f2535c62b08b635721e0cf250781299e18f833a94bb0fac76a4a3d8a56172251cc52b1d0928de282847a94430f3c1e8836d088525fe1bc833a80730174222401f803e00e449cc0eb127118761fc89ec8427084c22743cb863a32ea133c61d1acd00e61e58247197200e4133882d0522349437e4267958600e61e58247197225fc01c8837052234943814039848e32e401c8a39048e32e451b83f708ca099c2a385311441099e123838b083e18c42f083a3011a05e41334a37848e28da51cc81b052234943774a378ffe0a4469286da92ff091c65c803915aa287446a8a8d1e1a213420f838b07d62bc41be822909fe187c2f0897e944331542934a1f88ca05e42424a158bc625fe30e83a29273091c6458c7c922317bc207461d811a0992307c60f0c39114e2728aca867b0524255401f867a007c4ae42438852109c488401f88a600e41e580eb003e0cf4711824308663a5c49c855d12b623ac29b8c91121d24e670688971256109c1f685d70c622c4a229c945067b007c01c83cb048610cc4bf8ad50dae2464297889701d62a3421386450bba2bc452d837b1272114c1eb812b155604441cb8037083a0c7419e497f80720f2c075824308663a5c00f897f142a0acc75b4a1581d63a5c297889700723a9421383ed142a15243138d750bc604ac087808d0746142c6744a1581d63a5c751497f879603ac74b8f3a9273175c2fd80eb0206113c09584330222380420d49198a922bba480c427089e17ec2f08d8091730da419748af811a043a433c5351b9a323a373c2dd191d090e0758e9d0835027e1ba8433089d001614483a30486001404f46ad8132359a243c461090d191e75e864687970f2c00f80391e3622bc1cc86ad127a3cbc42d891f121e0e2c37388668d5b0f2c35648af8732245448388e31286249449b82dd0a6e37346eb43cb9e36007c1e5486785ba0ddc1d0833b0bb617921e5c03917ba3af41e588af05662354159886707da0acc2ad838b1172223446782dd06ee0c7c72248b985663a82457c4950a5e22bc7ac86450bce22e44ff8a3707d60b741bb83a902063624046812b006e045245cca5b143a0fac16e8ec4915f22bc141886b91721384269886a917325fc26a8864915f0a0c4cd83ed05063b144c282dd12ed0f2e01c8bdd079622bc1598869117922be56a849512023af429786450bce0a0c4be896d132e0b746eb485b9d3e246442d46e7863e255a356c0391255186e1c5861a80ef043c0898077009d191e3238429083e287a323ca210846299a2b6c50b1ab112662308d38892b152479843cb8796134c26a8892879728f427088b8874b327c06d436387da0fc41fa86d4830b136c67440bb88ca05cc244401f830a326400f80bb1a8236ac21e8c9b05430afc03240bb8176061474b803906c612c415083a505aa326c166810f011a0f2c4ae85eb1b4a3c3437343cb8dd20f2c48083988797151c31885e10932375c55843a588ca323424442a185422a321b1c465191a1212150c4b106c624aa05dc18508ca007c01c80bb072e10746468c9b09120b3468c81108177061464c8465003e00e46468489090a0b5425c8c9b0a7e0afc16082cd021e04440468a39070e1494155815113c60f2c17b80bb09c60a847868da5074a14b42f583a70bca179c2b586450dae25644868e6312850e965358928854306142328c8d0912121425c801f0a7e28e41c38c9b059a043c04682d51d2e00e41508b6307322c4c2b683a48543061401c892b1d2e191a0c2c465030a12140b980eb030a11942418e531a5e0b5401c88af003e03ac23281850906394c69784850542052415f849505aa00e43568f0d1b4a2a342f586e794da2b0c1c58cc714b91ab60c28e531a5e2d8a24ac53f0956129c64484948c8f00e449c449585ee191a0c2c0eb003e00e42328185092a0b5435684b11d4e1b9c457c3991256257458986310bc2375c49e46e78a5e1b9c7868da5151a17ac5368ac30716297462e83eb142a08f450888af111529b66d2852f134622f4564847d159a08f4457c2b31afd1b9e1b1890106c61ba42a386310bc2375c55884270742143c457852f0bae0acc433436386c61ba429785470c62380c2098a6d114a152c20f82b30bad1ab60c2801f08ca125437382d501d600e425c853f14720e1c356839912563afc1d085e70c7225746f98b128d5b007c075853f14720e1c16a80390d5a3c346d28a6b14ba32dc62e8f37198f0fac50e4c9f87de0fcc5034a5d8bd62972535c52f10322a2453a8a6b13da228c20f8bff86fa0acc5d2c2291a352abe53b83f713dd255611481f68d5b007c373853f0d590f2e29f844307960dc425746ad9be62d8a24ac4890543052c24f418588ca00e415182a1057a0b3435682d509022554258815b030a06f4557839912ae25743748e670c6e256c4a9861109ca117c24a4aaf857a03ac2978bdd17fe3c346d285eb15860e2c55783d518ba0a0406d8ba501bd31764d183eb12e92ffe48086e90a8e18c42f08283134a266c2138d3c97bb) (ReplayFast.packedGroup 6 0x38f62328177090938d608f80f49c5b02b408a478d88ca1e32628cdeb18a1388e0a48de883ef07440fb4e2185e62aaa4e8c54d0a9227424e2c54b0a9a271270cce1914ea10a45114e19884e10b45204d819b0229dc2168a429c2b03d40884e13884e206a6d0c24d094d085e10b81e4894f0e5c6d043e9894e0fa214cc2170436131a036c1d105310046008806c9c1f25dc702c2890db5259e09280f48bf3259c2fc4e03855e0ab44304967851a0a3c34b4635855a18d210ac21507ee259a700c4e3098d37e62978e22818b031420e4dcd9b9a23526fac0f5021d376e45c841c92db019421ec43d01d210624b3c96712da0fb44ba46f18a82093429346d18da21bc2303c8cb0c0d373657781d113ad35b66b684849b4b221c1f6888093cf118c72884ca8d9f222c45e83eb1145187645f88b5086a22aa1fac3f50d9e0fec4f343f587ea0fb436a43a58216043406f40db874a036c30e8a749b330ab46c44d81884e10a4512413981d204e40874d5d9aba2abe7258aae9aff01241a64d69814209a26b3c52504ed317662e898a9abb287454683eb15a93476374854699f700a40e24cc98dfa10d437a413f827e3962480c52d120100f65a2803d16c9327e47582870fc12c561bb8b149917010c0884c6189b233a2628c53315452e561be89f713b12c5616e83eb180d0a860ee84630996131c1b58b13049e0a82324c2bf0c910a8615582a501ce0a82589c043046e081a55fc2b31e512aee1fe86ee95270e2c21085c8894f14fc2534a8f850625924fec5351551266629b89ae931f03ac20e4911918e059c4a848e582ce058c3e448e188b611da450c28310a921a6170890a8df30e2c1c48a8e8d8b3a94495447d85c611f2249c4e5092517be468816712b11726488863e88fb0b844ef41eb85c60b844ec401f89ca07aa002c005003e17bc23e824b048e1722317c62f0d8a2392317c2831d9d17be78d8005003e11f42e4801f000a11f469289a705121c222e4cecb129912562a18d4a88fb007c0028ae08783109c4954005849e0012136c0a3199100160028acf092a3a9c1e08495194a11f40028a9104d9125600288bf003e0f04663847d04da001424a8d2f02a23d3c2a081cf02ce116c2298cfa892b21a40b3898f1a322a441ea80a30d6111f60028ad487e714fc6ed43c1800a2b3c1e0826d000a14ac45f86070b910f061f9800501d63a5c79d826c854f24b41f2890684db09b400289451a4a1c0c78d8289134909b600289431d320fca002c3c104da0a9c2f7801f000a11f46528aba88fb331c467841f0a9614ac15982830c8a17dc5528ccf1e4226aa1e0c26d054e17bc23e83c11e362c521e0c41f147909b62f7826d07f611f40028f51194a1af2136c47d12ae0a9c2f7847d000a12540a080a3021e03846528f1b18c23c3c22d84d1083e152c49a838f078209b467444959e3612522fcce690fc1125623e8e730bdd0a9e2f78495054e001465285f907ee0fec36945f98bf2001424a8ca5054e17bc37c84951d4e17e424a82a7003e331c2f788b5133614dc31745f9892a3a9c23e8495054e001465286b30bde0a244704495800a12542f785f908fa17bc0028495003e331c49e88b5157e2a4c0b385351a3118be0b38d188bf30f841fb89f08bdf11f41f985ef1d4e32944d88717050225722f7c62f0bde11f42fc8e9701c2107c2a5852b1556257462888d48bf318bc23e88a112ba0384555841f081217bc1c785f89143102464582ab087e2aac4ae88d51362054421a8167177209cc5ca462f87e611f431782a712762284753899891430eec14089fc854f03ac64582ab02a20a9a317c3f3158612561ca8c9e88fb3a64002426789a23462002c3f3003e11f445082671a3a0012172cebb10c1001678d8d39092a0fb4213852901ee116c58a85c9127a199433388eb16260e2c29b86310c5e3b4c2b385e105b60b940024d41921e34f614189769a3b099c1f9847d01d63a5c1558c8b02a20a9c68e8d3993560a0c4ab4d1d993e0e1c0758e97003e22841f984270a52297458a85c9121d2c5675b8860957b256c14189ae92732c543f04267803e228423e83f31272099a450c4d11e31099e78d8d2504ce26ac144871084cf3c6c69283ed114231f40ae8d691a32182c29b85e704ce1b1a4f1c9af05121c52450c6fd0512266a23ec3f3003e2a1c23e88cb11423b6449548a191422a1c6928f1b0dde26341fd85371a3a346223ec3f301d63a5c645898d050631f449543f3803e2b8456a83f311a90a9e07582ab02b20a9c1608d41072e10ec20e89e319320cba1f9ca8d07e617bc213852b123225747608aee87e72a3455e893908fa091c49c85eb1a4a1c0456683f3140d2af6546893915de2b0c1c58427048e349438b83f3143917be26f84d1119907be2f7861a83d7137c29581eb0bae18fc742861f0c2613f40f48bdc83d707ac30f86050c2a35a40f78bdc8bf3369429585f908b6233455e8c51856631422fcc5f905663c9c69c886e8bf3189c32285f90bee333c4cc4d398bf217ca457c0e1115d228626f84d1114134662a38c4d1ad132760b38d1887830f04207433b99ce0cea1f9c4d105c20fcc76946079562108453b445388a62b4a2fcc23d0a7a181a2abc3eb0bf109b62ab8553126a23ac1c78ccf0a7a09b464e4d199d6621820f9c37b020507ae22d84fd03d6)))) (q (q (ReplayFast.packedGroup 6 0x22be67485470a1a369a091c1231bed172626c8f9c8b0b067c0ad4557884e155a2c1c52d19e915ee21280e30b91103e1c58d65115e103a2b7c4611a09158e2168ec2877b0adc26d862686b714ac22c84dd18ee366a0c4cb39182104761198e90816f136c4aa402f81363a82010c37d1871007623a8d6b08a1006656080e30f75001e5748af109ca2bba001c069000e00842b785830ac600bc00b811d06b600641de857b000602dc0c4801c8113069c13980890b0a378a4b6ce4b065625b25a7c2b7007610c462581fc93d314ac29689e8843f13847b841f58996131410f84f683d307d40f48b4e9dcb11847724fb183c6056a228c23f055a097a082c5f70be219142fd810508a13ebe1cb8cfc8a2b137c0b386050b5a145423a4fad884e0fac1708e5e9a330f8468c4fab83a2335a7d4ca1d14120f844fd4efd88523bf27d3c41f07be10d42c34fa5872a3abe19485709d17118c7bb814b1a69379e15b82b110f52e662968e8a972303b40798127082d1fe66f387f9100907d601b81e9172207d45cc4d539d5e0bb23fccd531bce0b743fc4de79bce354a74ec54d1d393e8e0e88f4a996b189c2868472967b2cf413a4b95828a32d24fbcb9513ee28d2059c4cb04120dac0594f0389ae3c0a7d0c3ed19d13e7e2358f769f3b0dec27d4a6b89a229aa7cdc2e31bb13cce2858507085e33d25c6c28f0df92c8621a8aa896372c6c5c680bf16412c6e06480bd16351ae614686b89bef32142224b3986160c4459c4d8388ce118c259440d89ae116427d8d8308e50cee21184d3063e0cec2064497810e3192065c0cb092d03fe11f84d1056a059c79981d11bee03fc12f4f99872606a27cbc3ff1a113d2e2678f4a9d8f05747634f95855e23c27c9c38905c610b41d04f918a82269428f8f93128a34947c84f938a823cea7c8c2890e053e3e09484449f1b07742654f8b88d6078c7bbc329099527ce7bb842f085629d22f5c5eb13e629d203dc349069e01ec0254a938a9614b45494f898a46146c13b4f8782fa3b3a2bec0730af93e1627884f706d6132a1afc32717d90d0e1af8342832316640c84f8388da12ea2bec2110af93bd65f782d09a6b118c2444381890207121a1c34307012e2e0438b8a998b021c1c14b93849a3bd47844b8b843633125a8c06100b20e0a5a6c19900552cce0de8b3286bb01fc1ae4b3d83720b42599c4a31a6a0bea03ec07d0055010e0218114963f028c0764abb994603b2185cabb16660c2c6034abb86060c1c59e43f581b60d8e1fa836315752c5e1e483c30a4d06867c181a0892f125c58f80bf1715125e0668b1683e3116424b41e9969a07c40f48b50969b2d340f68b929f0705240e64eb58dde38e671c8eb50ead1c86213842b0e413e062a689b69eff0c2c1818b349efb0e4c77241f3885207ca7bdc37b08a903ee1c483db074503e607c80fa9b5314ac6d4434180760d026b4c17b1ad13de677c8d9c9eef1e5421387ac8f1f10ac213878e8f4b1e942158ab09eeb05040518d2c80f307742ba820900f201327b9c46502ee34127b8c2b70856175a7b7c4af18e213127b6c4d709f93dae1b585809ed33da449446f5851e1bd2626cc4d1a853da6171891c8fa7237414387d29c6f0a3471b4d8f89ba0d046c7847a8fcf0a343f34f6781d63a5a7b2c28d0d213d660ee8d2e9ea3096c6a1416b82d611ca70ec4591abd037e72c80de9937134464d4ac594f238745624f4f87e23d3a501ca031c3a27a27a7c3f714dd3d263ca80990ea91c2e385809912a13cf62ca80de999333243814f3785ee0f4a799c23f03a20a7a11ac23504153cc61128e3e97a70e542b8c41d1bba105a0fbc2af03ed06ce6898d6e835b076415541a985ce0ec20d2c1a9034a2c920d4c1b3035a06a45e141b3977606cc5e9400b801606cc2b84f298726150c1e84f27896a2fd267cc39319f110361c7840c9d573aac1554d678a3a359a17fc36105fd2d2e0cd81c681f72d2c5b680fb16dd2c660af81611295002e0058f26819702f406480cb163115c62b8822c9e4f06cc0104f2582ce3c3a013c081004d0d9e1af834e86030d9c180435d837200aa1aac35d06aa113a767c4611d9d3c8e67081c49e4309346f4469f8d3e215278cc42b1ae909161228e229e1f135c6abc52b1aae14242838e829e1b149428f83ce9e070b841f88ed99df211ea76ac19b04e93b4e09e8e79858a0b421e5c3cb1cf136ee6dd85469d9f12c42424ec582820b4274ec2b10bad38fe22d86090c323a7423a44779c7e11da535c52b14d53b062a6812f0562040a12ec25d074d3af60f081d50009047e08f80ec82b307940ac84c49d77118c2634a6d86fa135c5364eb78bc2172a759c46719d909f626c827c9d4b050406e4e8781d63a1a6fec4291bf9333e0718cce853708fc156829a9d470c1c6044ea1885e0ea274fc3891ab7356c2a34e9d97ba05740e782049d3733b40ee8ef29d3301241a748e189a223825eec4d117b936762688d9c806b10a401a4e6f8a5e39ba6aac52b1aa93a1611b822f00c939fe0bd826295d7138c5a946e7885a1b9a529ce7f15d613645294e7f899e134c52b4e33808638ca73ec299047539a66cf8b449ba70b9c6e94e6785ce120a72cc075009d395e7978f0298d331a408a4e51832e056a725c417083a3344093806498bb15042554215842a3172722c39501e9) (q (ReplayFast.packedGroup 6 0x17fc504808705aa285c2ae8c93013e186c29083651b6907ae50e81eb1aba1f0a0f5c1eb06af26dc158877a83d728740f583570f8727a44bb8537141a029450d89ef1402151c26b8421190d07ae1ab81eb14390d5e1ea83f50282028406c41eb92ee14dc14385470c6228344db82af03d61f0c3fb868b06ae05040508d2d0fe907ae157855d0ab62f044f288851a2608cc0bd8d1f03d52f064f785e11b8602345e0888c89df13b427780649abf14ac6af4d77814635da707c2d5011a0ed26ecc2d51db10a7615c829c9adf059c22847e3847208c4032468b8fc60a24143868a8fc71afc14887e2850b0a144ba4bdd8c06184c5ee4d0f87260fca67bc425086227623b8c4230ee133b60e88cd493b733b4218842b13b533b63bb84290ee12ce60738e848c8738d408940bf968a02fc5d341c9967236ca092c1c90c86071a090c125024132c615a82b710a5021e6ce8dbf05aa05740434c9588d633b230dc329192a324a2efc167003907be076841a8367157417181010a12142c6b98df0820b10b417181b30a12142c6b98dd882030d5c6b740fd886a04046e18cb10bbe03f40f741018202041430d41f783ee36fa647c049041118362b584d71e6213f2043cdb31d32347c0438e8083ef07dc306406d855e01b250ac1dd1de63e32052c549142e02947c082a5849e078c152498f83c6132a1cdce87131d02962a48a170a9628047c08a1d07360f545048d5d1f520fec68a86db014a11ac4878ef71a790e6e1cd890f1f9a28721cdca1d14363e041cd8a1513de0af46508e0e942b04a42198f81048e282450e8549142e152c50085510a1e285468785fd141a37f423189e1065236d47bb8371054633721cdcf81048e282450d8549142e152c500839b13de0e546ef8cef19fa0a8c4f0837f08d63aac1bd8b05191e05e463e4c8f9f02152c50083950a92285c64783b71612029478084b287373e042a58a010a92285c67b8a1d14360e6c6878a0d08c635247e54fcd9f020a0c15e89769f9705e47e4c2e91a69343e2a885531e1e3f1c0ae808d1a1d33de07585a519ed35261948f771a92106a23ec9ed08fa282a647cf8b05d50f6664783d89c6b38d408a47db907a0a3c3ed449388be124a5c7cb1d01922e3a591c3f708563c3a05ec0bf017a2c8a7e3c5070a1e356a7e2c3890b053f0e16780dc9f8306046b64fbf885e3c3a518c2c705a104de2928a30826b12e42414055826e015409a450585c2116471385051be13ef605383b69f77102419643b9814e0ee20d2c4b503493ee616a8d229f6f152c68d41b389ba06ca207c421081d3c0e29a8f029eff133c27284fa9d4736d42908cfc9917050c64545a58a4a0aae0f182aa81ff180c30685bf0b4a16d407f4dc78e7a0ad442e4d5385be354a6dec2af05621cfa59dcb3b167e3a8c6094d7d8a46147c2928155095535c66a584ca9677371c7bf8b3a9aa70ddc01d8d8e9a43218c15b8758994309246504bb789b235f2599c46502921212470cd9d1a422382252cd71128907de2d281f6889b1124367435d976e11346164153966605247db835d1f7212940a882fd1a9a0bec639806300c2054c6a98b3109e62d367cb80cf05a112965998149094a01745a644a59b7a129417c839302a93ee6016802900ba066417d4dbd9b7a0bb27dbcfb7032e00aa7dbc05d033e0bea7dacc0b18320c0c6144e758a6a39d268cc5351a3120761ed83ed10393ece23186858d0a07d27cecf8d06d633b272dc17d1d9e118c72d4f7b928611444e34f5f85620ab43aa4ee188523b827a4c54d13ad36de0a881c499cb11ac0ed84c698d707741034bc182f609a25dec151198209da5abcdb70f0e10ac51f41ed977a2d5c0f68bc0976310d44fd409f9926027c67e4b7f996633947a546bb8d7631aa224c3f107da221a223c4491762111c225408996fe2e8c5ed8bc501122ff2224c44908951cce15687329e531f840b0816310c12fc67af886097cb2f945b081ed17e13ade02f80590475323e1dd86d1140e0f8c36c43d98da21bcc4fc83f91531012e025834c862f0f646478eb7062d3c2622c8d9a9ca3076c2358e509d8706a42908d049d6b11ac0ad4ea1897233aa748c4d71af523be2a5854d11dd392e29584d71d39326e2958c9a9c7302347cb4df786f613fa6b1c24d08d6368a67ac4dd19e92fb626c84d714912ca62678956812b38e475a8797012a24aa35dcd4d16511a162778bec80d301a46b140978d0a3d2404b809512511a16376868501361aea6f7c28f0e05378e4e3842b0ed936de21484310f55369e3cb842b14ed35ae213874e9acb135c48d4805900a135c4034c9d8a6e2612518c51f07a117a62f4825e91e3147c2928d4a91b3238c1fb88d88ed31da43a78769056223c20b5c45b02d514f629e89b0867710d41bb833a8ac70df41bc8a3086af13742b141f789aa07da0f8c53303e10b4e1ab82d298c30ffc794406b8a663182020c06b008129762138a5c83f7137c0fd401f8a92007a601c251193930061268f08966f14a4297893a96630e4c6528db6965f0d14175430b8a3a37ba0c4c18906160c341848305166106260c48b2f06260c3c59b4b2f98020c5459741898312300a0d9c42905c60fb40d94cf58a52189c67486010a12366a63bc6050a5210a46cd84dd0a1a175a625c4291ef52ce6112837509fd255629984df19d1) (ReplayFast.packedGroup 6 0x83c11685ab0b3206327f9ceb109753fc65d383e997be09cc0e9421b80c6086c1f44fef8476053c02e8d3707d13fb61b08cc49fd7100406e4fe9807e3f9e63e826918fe28c6015807f80b6016403f8a309b8b05e425d4beb836a2faa6cfc2cb04ed2ec60d78be2940328045d88a088e03367c6e2433d8a42147419e46f3875e313a1f3c3e707f20f7c37943e78e020f9c54c4fe585ce0dfa590cb2115a51e6e3798a99025e1e6a7f1c1d111453f861bb8a569fbf13943d94b2196422b022eac0630ba928de1708a371c4d3f7664280848a5b14b4315860905c211cc2898d589a570df46954fdb88ca09346d1477f944e10943bf479f8852108c218879e8e4b200c2188724904f1c9421288269fb3352c6474fd79a3e052c6c24fcf8a0233a27d3c53507c233a279fc2d51559120e258848292f725ec79f4cb58c6218cc3028cb4874f11cc28983a699870dec26c85c9189637f427f83550422045c6614fa1830223ca621c37d0c6e15ac7bf4aad87fe310a3d3caad084a1e9a490c5951906082a1edc3db12420f84492416b8a9205aa26ac54909a9376e1ca8ddb1bbd1bae215842f0dd51bde21286f69f0320e426b88449b7311847be448b9b72122a799c37712353c8e0ba88f28f0705f43c141c98392347a760c37d1efd135626a8f709cff076408d4783840a082c0a88f228f03119468240418f061e02007c00f00811aee23086ba820b0fb4082453d8a6a14f228ac2b30a2939de1578fce9ccf135c2564cf1884e33c22bdc54d0af533ce2a48cf2816702cc2634cb58a5632d26d2c54b1f4d34ae2158ec08a0314047994abb884e3e8223bc4cf08ed01060d8804092db0e5c4b64a6b8a9229aa367ce451575002e038800a8a7714bc29d444988921b3a52ec4d114b907ee15981fa892714e42494c0d82f223ca478c4b11ccd0b6616c845d08e511266d2844907ee227a3b7c76f056234aa3b7c76f055e1d02243c2b10e6108d6258848682f739fc0bd823311e20812023c04704690c1e6068c1b060e2d1a6c9cbd3065e01840768d92875b149c1d682e897cf26647d48ce894e70fdc5694a71872e0fca4afcacf084e2a1a496ca7b084e2b1a3d2c7a5083e10943d74851848e343a1fec3f707fa1c0a3d0c41f08561e820e9cbe703a62f7a3a2c28710a106660cc874491f300147c0876b91f20abc42e473d925a1dac157873c925b0ac415b8878901f15342a4895e9003050406b47cd80b21f323edc7db101e10a440048519cee239a37cc6f907411d160ec815a8e5f214439782af0e891ea6141875e8f231e44213842f0f511e46538842b0f211e0e20f878281f7026c07d43db87da0f6c49647ab825e11523b1c42b0ea71d8c14187528f271eac3c9842b14e51eae213842f0f55380e0a881ca8fef091c3fb41a18342072a4c8c53313211efe14189528e371d7c1418eda8e331c6c15a82b30e311c6e38d82b70f7d34ae15b887c90c7380c695484f90c60abc156884e90c7218c15988d68487090c492842d122925e64bc897d085a261a758c17111e525e6214842712f123ce124826290ef04a41e9485990ee23cc15788588ebf1d7c215843112f91d76758898708561d727e9c42b08521c7a7e6c0ab04c9214615b82b110a11d7e3ad84290ebd29be2a489aa910315243db478f8f1e220453747219fa61c8440749918a6a14dc4c84cad886632b2743c0a514121dec7b8888c803300644ea4e6788c2399a658c42f1d0d1cd6658873505661d1a6e3cdc71f9a0adc3a94fd58a1e0e827e9c42f084e1c927e8c42f084e1eba2f4c2b50bd13ac62178eb09f9f0adc15987449e8b33840e64877855a0acc43b492f8a6a14cc497413f827e04525a7c4611e891d2e5a7874b085624927e6c2510566371a7e5c465094d3ea62a48aec9f030acc1568dc7000a21e2423c549108d253e146894e9ecb14cc464481d9066109c40b480d903a20327a6cd371e993cc6162827496670a344a945238a462cca780c5231e012cce28d8b329e0305342424ef395722a8c21a8aca96672ccc13d4ed985ce11942414eab87fe3e62743c2b50136160a71fcd4b040938d64a9828f0e19364e6ef836917a51f3609d80e91b2510f61cb843c82b3056426447c18f9a0acc15687c0894b332414784a48fb7109c21688028f9b1f3415787be8073016401c46b78d6e0a443ed86908d6f3d9435b4e05872a149a6b5c91f085225126b4c83f1a830a344a6480d901a0f844074d13888a049c20e4cf785da0d22656c31d19dd2f061ca8c74969f10bc6b54a1789c22d3a0f9c4d903e527a62198cf893cb0574442c08d08a117a61c4809b0bd20e8a440c78f085e1e9a3fbc17504c51fd61cc828304291dd60558cac8ee333dc3b887748f870dec6c5461b8c92127a04fc977013e283450d84d712ee14dc04380a50c361dec143828918fa1ffc36d817b194222344f782b7085e3e84504461b810e091c4bb8d251c0911362188e9c874b134471f435780920442043ca1d1a8225dc0438ca11c0907ae1198f231cc1021e50e80871a81027e141890e810f28746ae8087141a286c26b80a512ee27bc29b8ce9084e2822043c357143a07ac4db82af010e0f541fa81410142045408783a5013e1134440409f814235a4021802a810f0abc2ae855b141a25dc50d89ef111a06cc29b89e10a8e18c431c86051a26))) (q (ReplayFast.packedGroup 6 0x1654666820a80ff000c05f8cbf11e6318c758802d029600ac25d807d18da3284069824900b20174040807f05da05c41a8826905f612ac7da80ab08921a345f24083973a0c0c5d0400384323c8c6068083000609246928265014e02f41fa8407019604240b640cb9fe6098c06582510292052c4188ff0817b000c1248265014e349404180bf1fe6101c04380bd0c46021467183610dfd02f617683108107020c00180bf017a349475882ed06ce12ec36c8284819b166c26040bd91e609847588c6c810706bc001c0bf03a6000a03dcdbd1bce1db2001c07b017a000c041844111e631cc1a482ed05f6060402e804a8107313c05f807b05ee020c05e88f304c205e417680cd16a20e0c042805b05a20b1c0b8cc8d14e203ba066c26102e212ec0a48d45029e033458b831082e305c40e684a30389020e6278003017a01ec7f6808318e605fc4798ccb06960bb417d8181047505fe639823104663c1c479817f05da0d2c5a88cd8810701ec05e8003017e0bdc6628eb111e6332c041818105da0d42041c26119960bdc662853f048a3f34176846907e60d2c58b83971912020c06e424598aa31d203dcc4f048a3ac425c8a1f11e602f41228eb10292057425c800305da05d41348b3b0d2a0f5463383671a8a0b4403d8f6b0cee0cf412343678476331219ecd1d0c6218143668dbf107d091e4248819106a20f40038a6c848b02fc29f8eb111e605e412341618a6e2aea05ec003017a23cc05f816118e60bec220805d02ea012a05ecca100063ac412288f302920a1425c80bf07260cf47ee80bd0de6317c0658497078502f67ee84b9017a0f0c665836719890f0e6a28696867b13043798b3a848b02fc122833d097635f4687433d9a1a09846dc424584c61e0425d8d7c843300fc12280be800702fc00181d3848a00fa0c3cb570e7a33a2001ceb10005058623482491ef9000e001816103a623cc1e1821902f20bbc0c34161989e303405f853f03a6000c11284bb11e60984123833d010e1fdc0b0433d817e0dfc36a8469162d091e25d833d18e9074e60682490006074c1318247078705d411d82fa848f1c040e9cc4f017e23cc1308d0e80073ac40018c4e81570a1c10a4003848e0f0c055869104c212e40a48d450956119405f8c551f82014c1bf87ff0daa2c5c29384b91a8a02e41bf80bf0daa074c1e38bdb167e2d845d18c13000630b2255c37f05de1fe425580cc8d2312e463e82630a4a147c0aa8d451ada0dfc17780870ff212ae0e98c088787091c1bf80bf11e6098429f846907e631540a484bb1a8a12ac06683c30da9091e7588ca1017e1ff40318061190a0b442ea8691048e21441c98c750eea146c58b81791c111ff61248263017e343c17d877582f21c060a482eb030d1bfe63383d28dbf14fc23484ae868f0d1c5a88e148db31b6420383108db30e4c7de4161814a033404f8a0b0ef2277c445852b02c108ee031805d04751b5617483108d2b1c04734457f98e6166c67f44b7865a07d20c3c4b706fe2cec04f80cd12ea086c0c38a108627119c7be4311862215fc189830f167d15fe59a831518110ee626884cf1075074e0e9837706fa201a0e9c83306f2200a066c09f0ff902fe1dc80cd017e074c2bf811501b233822bfc1410afd033605f81d301420332348c03f18fa0b1a05fc0bf07731a5420040bf981a02fc0e982ed035f029c62740bf981a074c1dc86ab1fe602fc18881af195632bc04341af9d62074c1dc86ab1fe602fc1888269035e00fa05fc1d31d4a074c1dc86ab1fe61a4473480bf0db51a461bf8c7106c20d3c345c04507050c466058c2906222d1210dca1913be0dec50341af895205245a28bdf035e1ffa0b0c161142d074e0e98ca104360336758802c81830de41be8a42817f02fc06680c1163913360a584ca843723cc0b8821a87d31dd437f83790dbd086e10d88f287cf31c46a38cfe8437086c0e98dc507ce05d40bc8ca114620bac0a58f9f08d6132c1f483d90d2231646e08b4487cf37140e98ca10d2a0f6469180bf19921332142c68b0ffa1a2c36c868b0509086e4798eb10daa074c650821b04a212e41ec814b02922d145ef81af1089086e0b881d319421b541ec821b02f2094425d81490296351442243d987ce0f6210dcf2308d205e425d814904363fba518c3af18d9211605f8ff08d230f64348477586ee0df437046d583a61a56650840487cf1b441f346919402133621f8c3287d331c479a84cc83a73ac40e94269813e28720e9c3e9005a0fa40e983e9097605e401f826918fa1b52346cc3b14ae2a2458a8ad08cef052c41c43e991e619dc1f487748d133e14263449b98e2126c67f467782f219da041c0831cf919de6e283e9095210040ae8b45017e19dc0d7814917bd19de34a86890cee1a34349869105623efa41cc46b098d20c641881ab035e2caa418cb27036a2f42137c83104e609bc5cd4831972e2f5240ac2331d1d074e0e98fe88dab033c51840bd817a2e3a366c831108a20546cb88388c47188c16843e982f2100425d83e901b919f66058b451cd20c4417f8c28843f19f434e86d5043e1b32116c05b0459188e2ea8b510c460e0a116c05f028d074e05c825118c60524355840117be2fcc0d58bdf029608b40e943e988021aac5a280b904a20b3c5f981b5174e05240a583e8845b09cc5d3418d80e2) (q (ReplayFast.packedGroup 6 0xfdc482448792ae0a0c4cf83f712e110963bf83e50ee109be0208897000609bc5ab8dc717cd09be020889700061d241378c9d0a8d09be21286310c66225c294826f0e6e1ea42434749800614a43a48d1d0a8e08d428385370d3e0b543b387c310e11d2677085290c621d243af88810bad1d7e3a082b30ead1cee39d89568e9318c43a486330a5222ea3a4c5290bae1d1e53782831c191cde7068edb077a2152370c2b510ad1b764ab874f0e8e3b043a844878a52175c2a48a54884b3a343a4426f856e0ad442a40419f9209bc67584b1008205e436e848707aa109467586e103863f0a370c46319d612c424b8737038a21dc2c080251a763aea34fcf3b1289140e2e3897f1d0d121e0bc846303ea0c7469a837f05aa14a468e86310b8e121c5ab88ad14b22b4c743850311a5121e68e86310dd2118c00188990e361a7c1ff86e1090e093c7d846e18a5233a474380c116091a7e68e86311a6a0b54001869e8dbb118c0a881950d111a7e34f85c70a523a1c4bf8f5b123d1a7e26c84db0d3d010669a826f08c633ac25882d5000612dc031868902a2010412084250dc21cdc11281e30eda1b743af82831cad1db65398a1a8dbb14a42cb84870bae187c36e4737969a0712370c1e30ba91b7629484fd09fe138c67f831d0c460fdc13e89e08c4728241bc8a428b2f136426d862310fd109600183e98b2e39ca120c54b112a0292020c26f08c633ac25884b700c61a2400180411dbe0ffc68e86310b82073c37484251b8e0fa40f18dc7100a0064120442587fe1ba410f83e903c6121a1f4c37f19d2152c58289f71561087e26c87368083000c10f8ee10082109436e421f99d612c43748003043e371c43a88b10dc21db4147891a843f33ac2588463096e018c344815100ba00a40e282250006347431b856b0c621ba4294889909fe22c42a9821f05120a3c7b088e2843f0fa410f48bb8aa60ef415a8860916333a42a58b8d127922663b6873789b62272243c72f0506121a137cd3519d612c42a2826f05d2118c1ca873710e6017c6a5868890e703b4062426f99d634d400182e9096215142318737113209ba39bc24f10e509be68e86310be212dc031868902a215144c889c50baa352c76f83ab04de121c67488050e6e1ff244cc96905060a9e15383f71205222644c84e111111db626c876c8dbb244c14786dc915f0ca46da8f8d03ea0dc403081ee865b076c6728cdf09da0cb22b1c56313b122b652c84e111a522664ee83f7147d22561fb8ab0911322ec1fb888891230ca46da81f506560d94025488f94fe298417989ea90f33f542eb48739c0a12dc0f180630d11189631285c9063a21ca2b1ca33144e158c61c48759e8221723b6c7fd09c20a0c42e473789b613643b68737111e333c449424199ae0a7c12088e690e7138c67f461b8c36286c5698efd14b1186e30d8dfd176e282230dc9e11922290a0efc1df0c3521b626e84df10c92016402887309b221e2059c1db01650ee61dc8f80876b0ffc1da48518e56202401d87c8908b119c7b74833864e0192418c40109722fca403cbdd1b7d201627084db1371200e1be8ba48f4f1e9c401883a890f348415784869007136440247fd90da13844c047f9893612ea392cfd30e491e864c587a113251fde1c78e908f8b137426b89808f4f137440247018e021f1c27088068e47107c39147a187ae268a3bac54b0a9a21d234bc6971136136446846e189c2136c370476d8a9e156c45688b100d6224239ec7a10f4d1c1651f8a35188228aa380c4db09b21f1237fc7b508562b32379cad909a2387a36cc73f085622f236ace2114391b361f58b9887f30fe4695447d94b628741ad8ae8848f091c23e417182e2295a352c54d0a92273a351c8cd1936230a34bc4e109b6295a348c5470c62181423d82671a52283a0f8c2f303e11a362a386310bc218141338d29153e292c7c98a7c844708442c4421d8446087426344ab8a9a143c4dd84ab137d0496259812487970f2c7bf467f86e207d233bcfd11b4d02f626f886c80ff01fc05e46438a962b0a311c3f7112517d66398d4d19dd13366d5832903e912ae17185f51f35128e2168ec8892f31cc2cd84c4815702ac46884d71185114e6ef832c80ff01fc26b86a28833141c45743c788ce13321a7ce81069d01de03b8643009e016407a43c399762b4a1c1c42715a90c16182842708a6257a1b0ca851fc626f20d7cbfb035e2ff219ec62b173235643048d948657016c02e84f6861f396406a8114850b06240e082848613280c7a78ac4860b2a2c7188a86850b3ed41428c090612301217dc54b13350a161878305182509a626b8af08493135c26e8a56848f091c1248a7884cb37846db426397da2b7a130c52b0c4e180463c8d291bc9092616e82e1148d091e16f82e11445086e61d821a848b109c33f421988561c0a0e9cfc71f9d06be1818bf8834312cc0d0418189ae137452c417f8a563a0a0bdced10b050316062841882f30cac668417589be234a0b8c2e3151105b61678110819715344e540bf817e136c26c84d7112902fe05f88c109c2291205fc4dd09be226205ec07f0d4902ae26d84df15b9029e61b80a195aa2b0c21a8aaa80ff136c26f8704800702fc0e9800300fe3ac401685950282028408a407f80fe029c0bc8fe70005029e1248cb880ff000c03f817b02ea) (ReplayFast.packedGroup 6 0x65c0e24107843e03ce020804f1e3603cc001889713a23b7c08340f3809e225c020878d0006372478d8edf01e50cb676d828d0e490a9e1c983ff0a862882120c2fd098103ce4e88c5101e639dc674421f840a082c0a88de1038a06ee25c8e3c820f14a407986591cee321a079c76f01dd01de02084b900ed03be7b28ce880ef148c242404f8082118c7e4824d009e0f546d186d100ee33ac6418fc280ef010469a8fc908c609346d1804f0da2000c15383d519d614a476980f3048203bc76785410de21fe41d68b930b0a0cb40cf8fb11ace138c0e7858b00ee0ae408386e10bae18fc30f85bf0c6a27544db8e63139103be02084631f9234d4126804f07aa368c3688ed301e633ac07780a30972065c7d880b300ed03be02084631f92093402783d51b461b4476980f30482000c15385291d4212dc031805d0d1201340e78e610dc203bc0cb82750572162c083863f0b7e18d44e083e11391041e3cf842481f30f9454d40f39b460e5429380598d9e0312027cd35008209342318059009e15041d68585065a078c03b804f008234d47e48ecf08c6093437883ab0b0a078c0cf8059065a15041d6800300a603cc6b382cd01f21cb4060c28d0ead013e02c804108c63f241268da319d6000c75084b7020e018c02e8061044a08cc0dd8689009e073c78e80c1030f03d40b640c198a2151c31885c101820cfc10f88050032335a060c9c518a2151c31b856b0c6214a40c384ff01823a1a083c0411d4201642318fc91a6a041c0598463096e018c344806100ba078c07a8197195233ea083c04108c63f2469a824d1b46314475085470c7217fc31b856b0c62016425b805d05aa000c294804d1cc2041c4e28503063a33fc2718edf10c6186c2eb821f1641140e4e28c510a8e18c42f885291dbe218c2eb821f066e1c12083cc510a8e18e42ff86370ad618c42f88e9701c2041c18e8cff09c63b7c1e1861b043e13ec0608a00820f31442a386370b9a18c42f886330a523b7c1e181071176087c2818ce90a96158a02cc69309320162357c2cb04e912660ed811c80b3000c0208ceb1a6a118c7e4824d0a4e0e5424c869300b2381429885471b460b543e68197018a038413a82b9053501661ca8da300b206ec798887280b3065c0e2887300b23b4c01446939f920104126839509323a8214dc6310c6e17042e68693053627044db89cd137630fc4e44693921e254c49a891f187e251232cccb31c69090e14682428caf0f5475283f481df03bc74b452783c634ba24ec54104960af474b8df30a4e127420a84c48c4b0cfc146870087331ae4349433789c2136446941078f661eec3bd879d0f160de41798dba8083000c02081070732085419b862511d50e661cc876b0c4b0a3419b87ee8733000c4758337820e0104001828705060cdc3f08215823a08cc10a8782866f0a0c001839900060a0c12186250082041c14382890a6e03dc2a386370c7215ac2ff83371f0e04740e7895712b62dfc4a94337866e1f643e886570cb2330a10ac1411dea329a083c04100061dc408382150d7e0014427880f10d623ac14786af01ee1b0c4bd8429072a1db436046c38a5218ac322856b0bfe19aa357cd770d85085608382150a5201043b880050006041c427880f12f221ac32285ff0c5615ac357828f01ee19ae4d7869f130a19b43358cc28d5f213c407886b11c623747088aba820f01043b8800305120a0c08386b50a6e0a0c144800501ee256c34f87451e5e10a41ca876d0d5d041e3b8800300820014141885b051214dc07b8243020e0e643a2c8f710b633a42a387450e9218c431b86390b8e15ac2ff80350cca330a3b8c041000618943bb87710d7f23644b4828f194a2a441fb86be8eef189410a8771800634d416a862511d60a344d787710dd23b3c3f747718ee2151a312c04100060a241418fc90c4a1ad61538ca51c561ad2312c003050634d429b82d50a8e256c48f86250d3d1dc64d2862513091db60518ca3061f0c3c40047378e6e1ff23b5c2e901751d7e0ec82050596127a3acc46509111d3e5608dd7151505e621e8e3302f225b474281d704091d2642a82af11d9041e3b581068e8b3e5442b46258c6e15ac31885c70c490cfe19f885d09c2246a39dc7e711b90cde3a283368e6f136c26c88648e6b0ad415687588e630ad415987308dbb38dc3f587d8808301045b180410006327a33dc28711b5165e1bc8f61120d162e2cb888887e7136426d8892867f136426d8854866f1fb414187de84df15343f940418082398408e823304c9058615c8634820f255c493894111ce15240b040418082000c3fa826e808309bc020833700060a0c083433793420fdc4b9410792820fdc485404184de000c39a800304de0f5402088970dc214a4770833f072a34540468ddb1b2603841278107050629bc4b489ab0bae0fcc30f875f09ca3dfc2e48622820f14a47068957054e175c2af862b07e6187c2c586190e921b746c38f7f066e041a33cc67b056a0acc33c467b8d320adc33d47358e6a3bb41fb8a8e8e6b3b9c48a46e18e6a0fdc370873905661d3a370c2b70dc1121e4ab82b50e750cfe3cf8003090e152400185290c56176c30c8737063e361c3af823505aa09f44bf833f110e00ec3bb475f8e920a0c4ce83f712dd1d2648483f7127d1cde39b8283132e0fdc4b54737926e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c5698a090c460b7c64d8acf0aea398477789c5006e3622058c04f0162194476f83d505ee000c02080f9077604b432783f7014a1132327c1811dbe2b4c45f86531412059c28682df18f502c60278223009e19541fb86b90162010432786b9009e19541fb81811dbe0982367c1671e5909860528eb904c11ae6027865507ee19c6001890e8cab06040018041128a2b2c22c864f0ca71ebc15a8edf117e059c01d817f00a62bca328c00307fb0ff432883fb0db519466f789448b133b4c2c4464f89662052226c0bf0a52027c0cd8e951e62113444185899dde0a9a226c6270c02059c6d8817f05aa144c69182a70ee627c4500857b1365088e52183f713c104b64a283f7121d01e60968588809f013c11182b5056638bc3a080790f6e0a0c12b876704ce0af474a824b1a063142111c003009e1d5c15b8861056223f403c89570466247c4ad82051cc2073c6f08b7f038a254c0cd8e111ef20b7c487404f85ee013c76f86cf0466088c7ad818114b211342a68549137601e452a444d948614a4315828319d23e9c30489850a1228bc6f88ed307fe3ee415342238d9e08cc0f38edf009e0bdc020844d0c9e088c28385470e4a18c2111c0b909ba068c294862b0c8a175c67a8fa70bb615ac2ff809f0ca2286c1c286b9006a04b4219822319f219c2328c7bb0ca61954661464f9dbe193c2a68549139201e4567464f99ea2822226c4dd0006068c2948def07d20a3c38a86870ca2193c1c2812b025a0b4411182bd08991b3e76f804f008202fc367889d0e8b059c6ab46cf808202fc76f86cf009d1c9663b80a4844717ec30f8df70b920d5411146cf9aae059c446841999ea0b7c20c404f800614a476d8945123e256c367854d0a0e383447e85470c6218cc63b8079009d1b3e0018cf5121d0e1629481f31896141c1c243098006253217bc2f700820c2417b80410d9e1c9415a87b08e4b1b3c17b877d0082098c3d88a7b0136074a367c2f7000601044a642f7955e1c9417b82b50f761b3c3c542f783021df46ab82f70f16289412d81d28e670b8c02642f785ee013465a89ef0a8e141c67a472f9aae059c19b472580061c764a2892b020a247a367c1b30f2d15b62b686ce8e0b38a44ad875711fa392c31847019806355a370c4ef098d12ae6748d570a1a096c255467b8cf61f42367c94909b2245a361c4df09ba228443646c188d63ec20ccc46903311afe6528c528aa315447e341e588d2079207ec54b01f91ae626c8c1e8d27152c61e457b856215ea32bc4d11a3118d647c8dc68333093c0cc45e9885e17a230dc0631f65111e21984468b4b02a468a458b923e254c784890e8b0b36742568ae28adb13746b24563856a0ab438e44b7851a1fca24ac5751c660dac324846b1f391136343844d0d9510b629b898c87cb1e1c74e89b886d7077450a82a91d360dac59c41a582a206921e1c3950f9a03ac06243ad8b4a031219bc8bf113a0414452432f845237da17bc2e305be27ba15cc3f71df9087e1f88866842f0e546004201872a1bc20c3c42d07e20b7402640f3866e227206fca8b16d62aa2027c88d13b61dec05283bc809b14a402686310a8e141c2b6404d8bc221e200cc01907850106020821f040201dc1ea821f009a010406f86571a661aba026c21f0082013c11b804d030d013e10f807707aa013c02080f3042e1b4478d8d9305720bdc6a842b98a860e4c75b8a20842f013c03b80f3043e010410b82f71b9203e210bc04f00ee03cc10f83d500823adc07c82170d763bda10fc07707aa0104079821f057208143af832f0da20e4c24a432f9da6028c0a086cf021d0ae603b83d50082037e06f8fdb0da1037e051814101be3b3210fc0f3009e010415c82050416087c23084b700990ae6079807707aa013c02082b90da23c6c1f28d50857303cc03b804f00823b4c78d821701f101661ca805881f303e41f083f713f503e607c8a0884770e54439421798c20a9c7448bd281e7357403bc077008203cc100c233030e0804232848503ca12e20c3c2330412158c25c8e5281e703cc15c8077009e010400282170476061a17bc54105ed08ee12683ac830f08ec6988eb7000a061a11dc23b0f9a09347e5832e857301dc15c823305d2122a212c95b055a275215cc077009e0104212854105720bde258819b05ee2d3a15cc0f3009e000c15c800510c50ae602780f3000a360444b82b889eb14d41468824884b03cc027889700ee08940018529000a218c6c089d1084903ce03b804101e613d411b804d0ac708242a0824d02a2367a27ac04101e6118403b804f14a2085c0f242f78a8212c40cd8f53046236bc17b84f48573274400182b881e701dc079823303750cbe222832f19dd1096674862b0a663ba42b58acb1bee2b9a03bc04100ee109410281510a47093475645039da6028c0a08df487cb11841f2424384861f6a25bc24d02a2150402e8d37095e3df417c442580ee0104027846114a20f962a0824d177a079215cc2b905aa122a19fc72f1cee0ad439942b98a52191467485e70a160e84732892a853712c45a541e5849a1612083ccc102a2055c727407780061e340838077040a1d7c10581510eb20b5471e84b9038a338465280a31d8a0504628810f0572151c070829a80ef013c08380410f1a01dc6bb8005049a0cfc014805b03ca0eb60cb8e70867f) (q (ReplayFast.packedGroup 6 0xd61418979017a00d44c381b30e6500d603c80f7020a10b433480350a8d02f61418984813f018403c81410446020e02481110466171c324406187d201e40308d770fea020a044c6271e2605fa041c6b900f2018404181410d86027c04482d1046208e44b680bc8113018404486b900f20afc16080d901d6093c0f184f281b3018436180bd8c8e0cdc38e82b30e5d027e03080890d720a9403080890d7201e405c82c1013e03ac1d6409f9cea151c32386390bfe18dc2b5807901ee1c74141866a81131b0c431871d1b021cba041c6dd0c460414130406187d203a403c80a302823b3408780450666018415280e708d6162c15182bf0aea3e12030c33301d201e46528e750146050408780d907aa151c31b856b0c6217c42d08ecd01ae1654070803708da027c05e834900c2048409c8b5105f20b44235822518c6070c0dc8083165e0eac0fa84c51ae2138c7c88f6d1975020e05180890d7e06bc041811b04e2073c42781f910e10d26022810f08da194c7228b2f08d613146b884ef0a890cce07480790146050465280d907aa39d405e800506920b543298d1106650d262a386310c0a3de423d895705063b5a163c4670ae90876031832702520562074c07901d205041f440e981d21ae4235858b09c611b404f869f157a29b43624129864e0d941a440e980f21ae4236846b01d20b4410e87f502510876163821c825302f432740e98d721fd405e807908d6175465e812901d2193a05ec44d050602f2327c9c510c6181c6bc864e8d7311b466387f5013e01e400289d10d3e218c35c86310a8e142c78f8a5d08591ae629586050bae257c2138dbf114a059c495467b887a36ac3f146559642350c7794653821e39141db4651828604ec1198d8503ae019419382ed1d310dae1b58c6a8c9308cc16845c797de36122c5c1e3098d15d6277857487b7203414683da8b130c9c3244575898e131475e883281d30ca46da80e909de07d2163c3291b6a0dc46628cf6843b0ca46da80e9171633da074c32901d2106a094c129043a0b1a26acb130c910fb62a682ad0bad00d631c85ff0c6e15ac31885c7006a330a1c2c385149d06066268cb280f3000c03c412d90360fb441b407980f20604141812c80f30604141853700f214ac2c487570d3e256c2a384d70c6218dc2b5857512ae1354133886102ba162a2bac5470c6e15ac318895b09ae14ac2368f8b127a152c7b8857510c116260c082830a6e23f43ab895b0a9a0ac426b8ce908561a7a0c0c6510302088c47589a50ece26bc15a842b1e1e193c0ae82330b1106060c08651934a0fdc4bb41818ca60fa40c088eb134a1d9c4b1842b0ca215346fd8fa719d218244ca85091e7e11ca329c75d030223ac3b38963131a153404d8fcf0ca3135c4d7464f91d62af47928870817f02fc6bd46238e760a0c3e945c9856a1d8205ec4d70179165e4a2842b155a04b448786bd06fa1eaa2c5c95b121e0df427f82250b130764102457592b6027c1be84fb09c63392226c4d7089915b62568952889b137c42e44199256389c49a43fd8a56175c6aa88ef02ce1dd20c0c73503010f86413842b0e450e165658105150501e6001807884c7152c416407984c601e4141803f02ba25f43ad8981056a2c8c4b240ff81fe36fa131c91f00f3098c03c8283056a10c44d2841912ed01e611183850346137470886670cca25144ad812d056e10c42a386370c7215ac2ff85c91bee312c1aa821100f10e1621884dd007e05740968d5684c71d5c14187668363093c36040c1832e37a205fc25302fd01ae035890e809f119c378403f817e0104131803f1a8202fc020804f107d02fe02780bf04c600fc06081b1051a247a0d8c7d1056a1c7a060c263007e02fc2ad8385051a0eec1fe80c1057a092c7ac895712b6340c49a853507c2195c2a381b10c6e15ac6fb40c184c602fc1c2803f051a342c131803f01820e121fec28d007e25121c2c263017e013c1c282b50e590e1601f87e0817f098c01f83fd051a247c0278263007e0cb41c283fd051a02fc226857508320a342b6890a8aeb013c05f8263007e0cb41c283fd051a11344a0856d851a010429484bb06fe165c68d81b1178911362a0854b0a9a15244ab84670e3a24f447e824b1c0910661fb806a87fb013c405804f04c600fc19683fd08320fdc3ff441980d61ffa1fec04f106d0e16131803f009e010419740bf809e010405f8263007e0d6e197832d06b60a341c2854d1c1a3d6447e43858a52189c300858a86b71f841ad854d108e3d6425b435b9016210c1ad87fe865f15b414687a684c319ec14682830fc902fe0278041017e098c01f832d065e0a34380883707ee0982197c03f008202fc25a8945065e3ca457e432f85ee0fdc29485d70c3e1f3c429890b065e23fa17bcf291aad098e0278003044724e41468c9e8303235c15887428163059c2a6817e80d7137420c404f8082013c3c282f7158e1ec403583f7141901ae02082630082000c4a682b514922b1c294828f0e122b7c1bd8283134e01ac56b8e95139615347d3858713d22a72035c385025601ac659854d0c6e272c2b582bd1e7237da027c04f030202c411143bb87760ad4159874087771d5c15b88608303000c09682b50f5e0fdc3bd40b1816208cc02783d505ee000c020852901f20ff40c083f70b12027a0c0c2330302) (ReplayFast.packedGroup 6 0x2440778aae812303bc0d181390172002c13580fd1d4e19dc19f8d57024224ac333866510c20a4c3ab88fd009a05a42dc854d05b615840488fce8243355c0d7812104b61d0428088a481fb03bc09c800b01fa3a541dd8c510a8e18c42f0818119d2048420c80a4824306bc09088a483031d2c11787930f22059c0c040fd81de04e40058677048503be077810101f103be005810102720be41dd87a501de251449a80fd127903be005813905f20eec3d2832d1d2a07fc0d7854b01dd0cb609c800b05f21e941dd8101138a0cb445f8fa711550cb609c87a5035d0be608083bb05f2251449a875708563e9c11b8d571c1a057419642f987760be43a088bf115610ac7d38d570a9a15240ae887d119e0cb67c5803e85f30e540da8631035e07c62a385350f3a10ac54d41398272002c0f882f789be135c226828d0f8d0226295808883e307c41ea8139155e05040518f3d1d9907c60f88139001609c413d886305630af4152800484f71c0417b4271831a0a34709883683e3041409cc13900162abc0ba80c103e1080e495852d121d07c6005813903e2090c7b38e9701c2080a121c8631aae08dc0d7825b115622942a88fc4846f251449a88fd0a9a3e9a0f8c18d045e059c06081f0845f22fc21388a483e3360430381f1084e29944f78a8b0a6a195c2a38efb06fa2a1c31b84570ad62bac6da41f195a62a6c5048f0314ed04e600581410146043c0708ca503e2080c09c817589ae05d2101c0f903fe080c0d788ab117e223430e88d30a6a3242101c945126a256c250890e83ff22d40d7893c83e3156409c81598146050408781971e623c7407a4139994a03e40518ecd08da3d9c68881391a2a0b545978cef088a0f14031837102b22e4c6288ef90b09078e26f8abe836b181428a8ee31b6106be26f82b30e89069e30285151b62023416a8dd11a1106361e089448183093406041018732372207ec54b1f4d002e001800a807b0e4c378400b801600f411985f8807b002c2fc803d0416002c0f18f44807b002c0b785f88017002c1cc81e3001615041c2400b801600f407e82cb196d03f610281511e4100f617c800b82020ee4200803d001605040d782371e29002e08086ab03c6100401e8bc9077202e4151803f18a2151c31886370bc21844005822501fa0634117828d034e242c0f8893080171aac2008bc903ce20c410582050b2a05445a28bdf041e002a01ec10108021aac1dc80b903c6079c236815d05fa0bb460c8c0b036a03dc0ff8c63040619f401e41b598a21aac2a386310bc20a8c0da822f111e0a3443441af877204041ed846d1d8a347c15e8243065e06bc38e422f8e521f7c41080fb102d03f662883db0a8e18dc2b586310c0a135c0da8f6d09fe0dd41178e6709ca0b541388f59192603f2117cc5107b6151c31885e105462ccc393881f0fba03ec40941ff88da31440ae8ec50586053c0a586891b0a09ec34641b583020eb2080cdc907720404082c1411d9a028c2ca80d682030ee40808225020a0696425828d12b506364a78840820b314407c85470c6e15ac7b684e3020a13946728270820b254c1468842820304041dc846d041608142ca81a510960ee40808c51040a11b41058595034a03e42a386310c0a135c08282d5095a210a082c1e703c604041dc820b0b2a08140a8846d034a314476980f90a8e18c430284d7031a041415e8e7f05a20ec406883b6820b135c628846d0416165410281a5036a04141f083951a2236b406241b584ae1f82082c2b1020a153425b418d97862c945dd8d29031904061dc846d02ba3144080822f029207fc1018f311a5e3b34076832d0596359c7c480c50d1209ec64b82d508f6182431b80f90a8d04062368ed302023dd40a08ec5194e0af41758e450d7d04061dc8c5102ba0cb407c85470c621814080835105aa02040f1815d18a2151c3188605065a04041a882d508da2b9c0da8d291eb209ea1a8c32308b22b9a0dacc510a8e18c4302846d05fa05745738d2904f63e9421f8b21060e2d1c79381b50ff504060ae81e309ae060423d82d501020d6c080842d1aad02062ca802b01020d421adc1491a8a1c9c215882e865b3144236832f065a0d6c07c869102023d641468562885b0a3415a87268773078c11983aa875b1e447878e4112a50eae0cb816f038d0e660cf8f20870b11a47a3434983b2127a19bc30b07610cce21f865517950be61268e2283c7078c7c142c187320a4414787de81fb03f41ed84d708e227f42a386310bc21d3a07ec9c505460f6c29582b101fa1da2158c70509ea33a2151c721051a1d2a13dc3b9051a251a07ecded1c5e24ac3ab80fd127909c6724895684cf05bc0f54261896605bc0cd81ea848b151c71485350de908c6024816f1cc107e676282bd0146140c0fac2eb1a21078e23681b30965011e0b7804683733d34723834a8367066c29141af98a2151c31886050956095c6948384824333a46ab825b0aa1046e3a5828f0dd60914341410599d21c147ac8e0c8203151c31886051a52355413387510562255c7ac88f481d309340cb827a81b302b469640bd829618a204fc67f098901e675f8923124901860018034808701243288e2c806b0fa40308079028200d40518ca70086035c015823305a22fbc0b78204806b027c38e809f01721fd414187c5006a26644c481011301))) (q (ReplayFast.packedGroup 6 0x256472f8a8881172a0472f895080f7296c1718a8c804b091c35581f1180d00262368009046606cc01240699ebe275a01fc1d91a5d004e2598c2c8013002400580b9034609ac14a85b70ad216e42e880950116004c01f84f1000e372419a808d034611b413584b300d210242fa8c1d05a6309419281971e622f8c3f1818b041e2fda01fce950182085c2348f051daa0b0c03d819b0a82246423680ab011a00fc04880a701a60cda053c19b0006071c0e240919e0e024201fc00305aa00fa048c1b9095e31c47f6834a8117002404a800b002602340d98dc902d201a600183bb0121004e04a800900a6002c05c81a304d60a542de857300261e2423680ab0172000c0d1837f03e212cc0878b6100fe01a419f8b3f057a033c59e4013818207ec1bf81f103fd002600580b9034609ac14a85b70ad216e42c9846d001208cc009802589660eaa009cf9703ce068c135848d0336085c0b7843f0142063c5ba801317710026005846d00121bcc05c81a304d60a542dc85d1012a000c09283351f2e246401284b309e2001c17e8c1d014e102468882d305aa238424386ff0115009648c846d0de614ac74a807b042e3c143158609004a057423d82d5023500962a0824d177a0792004c1e9001611b40928f970172068c13582950b7a15cc2db8569012a000c01284b305fa012c21f80a1170e06045e58009168e06fc0a48275017a2fd45f08f6b041e2cb405a4009801201a45fa8ccb16cd012e1ca8cfd065200e4632804a804b3e5c2a0819b1e6221142778145004a035a092c37f001611b40f8812503fe030425980a1087e30b20ffc0b9034609ac14a85b70ad212340cd8f31054e028421f818f17b107ee0cd8e951e6208ea0fac4f106fe12cc0038c3103e3086c5688fe1143107b618e8da915dd07a60b7824d1ca1074e3de842b15a9029e21f80a683a314ac63c8e1d04b625420e3c15d147202244ab41b5872a06be2358126834f116c0b38559072a15c46f1831d047e07447788616824f33f46da8f771a0e00e40938dfe812311b43218f05015604840ae809111a906060ae825b0122217a0b4c46b112104e636a8ae8807f326c236803f0d4504b651682f314990486295862b0c1234a40448950821f1e2405281210f7a2b5446a8a5b02ba354a03fc08b00fe14ac3158609011634a4087889b05be222a092c46d03e904863de895d11aa1b3c52d411b98920eda045c52b01163874463410f82ce11bc48e8d9b121903be1ca80c4812b11b40518095028208cc7ba810f1cf23b1415e8e4501930bac1db4095814602e40d1800b08da09ac76682950b7217446bb8335049a02540a7814b02b238147bb8201081234446ea800709e212cc5978c1d05a6309204ac46d02b20e54600819709661abc0e34091887e11b405084b31796059c4ae408b8a56078c70e8950807f1a9401f407f94220b7c526406b95aa10a452d400f8a5616a2005c0030016003c226800b0122003c236828f00fd003e007809106c6003c048800b00d6046c045809512561d5c1dd81d280d701ac4a2800f00d6032403c8091001617e449581ff0a9603bc74a865912b618c46cb890e81df002c4318202819303247b3806b001e002c43188fd0a9a080a064c06b001e0632035c00f0122002c035808b835e2fc2035c28f0e06109c377400f8122022c0078f631eb9003e045806b001e0244005828f0cf20324090828f02ce0f5436886fd0a96078c7078088819303bc37b87ae811701ac00780910016022c4a2800b012201ac007808b0e9a1af42958757127a0eec097854b1162175c3138f190a1217ec30084a508e60b542cb895a81170a3c3818bf1035e107c215868080d70244005806b0192022c048800b051e048635083f70d390326035800f01921ad41fd8f548193024414782b302ce0322077c3f7083e1b4a064c3d50da21bf43818d090a96107c0c0406b812217e4048800b17e2002c158800f012201ac49e8945083e152c35e800b0a56218c07783fd12aa172c30f8953121e066c4ad8e4306fa032418c8b5305e2138c36f406b851e06bc37e841f0e05003e04885f9001e0244236806a81171a641fd885680d70e543688da1032e30040a78124807f078c4ab400f812217e4005800f01223c6c5f8803f0d7a25143ab890f11fa14ac1fc895a807f0a3c0d782190d0d003e048800b17e202447b3800b10c60e5401f806b1ac6150c6a58bc10cf60cd409086670cca23f44a28957121e0744045861f0c6219640cd81c512b6338462d837d03da2f3c27f800f16b1022e0e8845b081218142e0861508ea367416c847919aa05a416a831d06b2344466d832101c204342e981e9053e022c2b24121851e069c0b386cb0e2218c422d81d10cb200745df81fb0336023401b8c69038901ae048800b048a18c45f88605072a06d41ca8c5305aa30042b6403f812201ac01f815d178214c40548dd91a2101ae7b380910016218c0908bf1035e01ac48f41219ad60a3c38184290dc903be4318237051e06bc35440918006002c04882f7012203bc090812d051a0dca090c091027203bc151812081df002c04882f7020203e40774181811a02220bac167011103be048813901de03f4090c00b077609ea07ec3e1051a1d32077c00b01220b941ca800b0202024409c83bb04f607c431881b51e2e2512048c00b02ea) (q (ReplayFast.packedGroup 6 0x7c41bf8c068087006c0c7804f0152002c004800308da010c055808500ce2a3438584590c8607441cf839d01222572042ce9508ce021416280f5193213bc370835f1a7502160cd8543049a09da033c04f08da002406180030159006e054804f0012002c00d8003012e02bc23680671d2a030a033c003012e0e5c0578eaf00cd006e0278003001202bc054818f0016025c00d806787ea101c0f8837f16f9006e3218003012e150c75480af00360fd42038b6f024607a4023c52b08da02ac3138b990b5e0b8405f40318006025c057846d0185006e3218003012e02bc023819b07ea101c13385431d52047c5b6803103362dcc642808516fa12340958003034614ac23680ab0c4e16bc0dc8d7502320d4c76a826b058a0b240a38b7900ce006a023c003012e150c75480b1196e0b1402381468163190c295846d015619142f3818b0162036c6e140c387ea101c0e340a98016013c23680250012013c06180a9000611b40c040c38016002402784030006025c05784a901862dbc091879b15f2063c08782491f89048e3768a75025e1e52087c009009e002c2018003012e02bc25480c316de1e6c57c80a9031e048c01c817b058a0b2c320863d16f22e145be84f9021d05ee254846d05a208cc0558fc51519048e67e851d0a4214946a4827881870024642822d009e002c054846d0246009475182cd1daa13da054c04f0012100c254818f001614ac23680a9087e02840d98bb3024a190c0018043015619142f385f7151a103c0bd80c30df506ce054812b09520284321852b08da06cc12481be836704ac2548651015606fa054c4030952000c0578097087e02845c040a79d26350a027c18f0016013c0538d2f1d2a073c0038a6b15dd029e027818f0012002c0e681b3014e000c5778c9b05aa02a2053c003001611b437986a50a56001c3138601014e0e540f68570815302a46e741cd801611b402786f30d4a063c00480030a56189c30081f503660734053820112ce32da100c46d0966326401482010466380c6c240a795aa2bbc4ae8af115562b0c5748dbf04a6029a0fac04f001606cc23681f48407081c0a5820a840323545778af1003e2ba20dfcd7515a906e64a188bd02ce3dea074c40507b230ca027c009001611b402781bf036603a2027c00b0012063c02781b30016190c23e4125887e02841bf81f107b21014613404f872a049402780fe824b0e5423681ff024a150c0dc41ff872a013a0c7c00b031e06ba0fdc43d1b5607fc03282c303f507fe0018143008a38b20fdc19b1f1236820d7c3831519063e005818f1e15069e1c98c00831f063c0d780090006002c23681cd03f6069c11982610755069e2a1800b14761bfc75481a70db107ee20285a4839b07ec33d854301ee0e540d18d4b1782085c278800709662fdc0e68bcd17d2083467084c316d107ee1ca840507b23004278800703cb12cc61a41af801601aa0c7c0090016063c0d741c789662e0a0d7c46d000617ac70c89f30303010c0c040ff81fe06ba0c0cf6705da06020c7c00b0012063c0dfc543072606e6126819718ea352c75a418f836611b40748124831724ec55b89c3116611642ef40e9896610141ec80e908d61474093843f014230ca092c4b3080a0f641bf81f1185103fe23584cc81a70e3c34940a78a72107c3fb405582ce03fa00bc52b18f2189c12d86010bc60e9a004c009002e015204ac257056a201c3da4017824a002c2368095002e3d6475384b309e2001c20086ab1869005e0018016812b04942ae8003001611b406b8ea701a61aac053809505662434499850512a10256463888b012a22a2092c00300163a5400bc1250006035c0f3855b0346062c15686631286243400b89588317156c4e989c7136a19bc00b412592520ab44de401785c2005a06bc0d710be0abc47d40d785660ab443d40b188da02ac5408929114626f422c80b0817f24344da888b0ef2059c04d8450812b0b8406b40558182002c05c81a304d60a542dd858f0012025405c846d08021aac25980a701a62c3c02a8124812b0254005800908da3a547a486ab004a2a3405f810f024b135c2968a1c817f08cc4f9816f1a3d025600580b9034609ac14a85bb0b1e0024001846d012a063c0dc846d08021aac05584b3161e034c05f8125140e141454c40d388da12cc06940bf88da02ac0c5852d143202fc4fc41b981720156217842700aa100435584b313e605045da418f88da029e20086ab0966298c4f680a715010256004800b0172068c13582950b76163c001852b08da3a5420086ab01562a340c78f490c4e178c50e8e2705c224cc7a48094831f02e4236842f13e6109c0a08a0700aa0b841768bae804b0dfc17784010049062e2958ac91422231c48882e107d6137c08d40d788b20e246f58b6b0bca179c06b895c817f109c05284d7071214e405f890e80e301c476041819b2208743458c92817f116405f4169871209547e24125940a24fc54b88b702ce28da06bc60901ad046e19e850d0a1e35cc17a410f80162bc206bc52b08e60c8c2a782530a31034e5728ad114322a241f58401154e029e17982fd183102562958b9904b60cf2048c17f04b6160a038c60f0925005e2ae837d0aae365c53683eb0b9617ec30f83550636115427f801700e2045c2d3408b8a5618ac31386090bc60244733808a8123) (ReplayFast.packedGroup 6 0x13fc271822505a20af405788630bad02be4e889c51d763a8c0a580408123006c04780b904d60a542dc85bb0ba20244054c4db11a9024604883df15550246297837d11aa0acc04880a908662ba455586d500e210e421b8aef015e2a3418b83e708020b5c16e819314b60ca460740af8ce619d4048839519de0c0467e837f14b62bfc0f98d610afa346a054c44f0b0e17f428785ed15d20efc555408f811e136c5f888d4811f0f64297837d011e0a3c32c86310c6e18e41f6856b0bfe13fc22a822502560b4415e86ca811f0f64202808f0dae02a448c8ae90daa0f9c58040a98e2e2aac1ee8a8c812302843218586811f0f64202852f06fa02141bf8125160a348c16a82fd182204b404780d71ece02a2047c587195a09f2042c1731d85006e004894d01820024042801b011224b410b81590e79022654e841f15ae3b7455a807115b603fc1ca892c803739bc54e801b1d2a216406588c509b6022200dca9d07be12cc00d88c50802136c1598b0f01133e9c570401b86fa231426d82b300362b5c25982f315c23e9c2fa8b02810b0024034c709051e2b8201fc5391f522bb422f8168803b2ae46d28aa280372a746d28ab4802f1ec44a6809b14f50046278800717c62ec40d58b4918c613c40038bf68013000c004400b9d6e3b4a004c00b12ba004401f800b04d20214008801b00d20504004800b002e38642f58023009234b40b1808d011e109c4e38f7b003a16c422d860901122b32047c9bd012200742d8845b0c122a14044c47b05aa364200bc0850022006c034800b002a050400480171092274c0b182ad18f2022472e8170802f002c0428017055a275a00bc00b0012050400a801702c611b463c8089011a34b412340178a5620643f882ad07da157c00b861f0b6a0b5417188090392279469640698282329c7ba808f007e01a2047c0a308da0322034cc471c89006e00582691e36002c00d89f30022012c29580690c4e178c3158609011e1eb43ca8fad0ef1023e00589f300d2002442681630112026c546401b80160044025808504d2074c00d404f906a10ac395404b9e923d6448c401b8016006c726852b011205fc63c808d0a260b543de8f1b076a344405089d70af62b0a00dc0090016058c42640118022002c4ae401180960214027801b0016005400488e508da02ac05c826b011e06bc00840939b6a0ca4290851b1a961322011c835084e206200acf491ece190a008cd5501ee14ac044862b02fe31e400a85a308ba11640498af10c3e167411480b709fe07f400880230aee06440db4093852a196c32e88190b72024c2b0408f80162352027c04b010a002c05489f30012239405c826b009e3a9c6978099039e023a054cb551e21023e472846d0156023c46a40998a222b545558a8d0f7a0f5c2f4408f8a5602243158e250b4602dc395809b1031013e4f988e508da02ac29580d71e9202240478a390c5605fc2d1845700fe389405b804f1c360d82027c9f30c5615ac2d180b70452013a03fc8a301361cfa025c00b0096257202ac4bb1785012e78d8009010a0414025800b01ae002404280b904d6023c46a88e500aa035c23680ab030612ec03f40559bc61bfc02a81f704521ee2025c009010a041400580d7001211b40c1808511aa012c472846d097611b4055807f03fe3c1203fcafd02ea078c04682d51a220ed421f80a11795012e23684b511aa23940c180d708da02ac04c808d00fe3c143c48f97009501fe57e80d708da02ac29581e30c5601fc16a8609155a3e94199409995fa022478287891b9206d2047c8e508da02ac14a865b0cba20d43e487f10e5616e42a6842b03c602240bf8015011e11742b0409789760f645e44085810a002c4ae800b012b0a2c38b408b85161c4c5ff86a6810b0024005884c809f073c70084fc808f35642898d5e80870d3c1bf40319e221d52004c0030016257400480310086002c1568047057a275a023c259055a095c119800b05a2275c6978e971d2a073c00384f1012a042413a814916e1010e001800b12ba002415680311eb2002c4eb40318012000c005895d0037002c36b40098062006c027818f0012002c295846d008608cc37989190c4e18040428e95011605740238a8d012e031c1cf8d3f0e1d025e29586270c023654001811b09463f5c7b480990dc5011e0ae852b0c4e16bc0018f7b0122025c1f780471b95025e29586270b5e19142f380031732145c7eb8f68812324a422889bc811708cc68f8066810b006c00580311232063c295846d0de6189c30080430466013c004800301b6022c0488003012e1c2c7eb808502e1025e4948a891ea22a02048ca8d0006022c171812102ba347c52d40438062006c027818f0012000c005809100862a3438b809912b9010e00289d108da331c29586270b5e19142f380030372010c693846d07ea019c1d48dc305c227fc0fd89f8812311b400384f107ea101c0f2404788a21b22021c929137a35bc4514031809e000c00480af0016025c02181e7046600c420383f5033612340d1826b16e62de410780b50b3216ac2cf8b6f059a3b52021c01b009e063c004800b00863a5400184070d4a025c05783f5008e0d840838b768087002c00480308037013c004800b08da006c021806700060602021c04f0012002c236804300cd02167a88f6880cf0fd4203824705de)))) (q (q (ReplayFast.packedGroup 6 0x3bc020814b1a5e01640768b1f061d00b61fb89fd0a8e18e42ff843f16420ae46198a591db21002013c00d004e15040cd802309622d3a013c00d0022008c1fb89fd0a8e18c42e0802701221004573803107ce00b4020837f050a12046148c1906ee0bcc515403195ce18d44ad83f70a522aa45458413084e00fa016c4631eee0ca44488127039e027c20d8f670a3a1494070819704ee109414e89d4804f0034008802307ee27f42a386390bfe18c42f0843f16420ae452c80c314d21004227802705fa305a013c88f06061be2011c00915bd006e22f8cf280232bc4006c00d00220a344a2800d00220a3414881a30036107c011828d034600244a68027034609c2013c3f70bf210ac00e84b91ad6374c3ab402381fa01e408286b280370044006828d07ee0df4294886109b608a427f86210c6638a42a38ea70a0e218c40140158f020102008cad5002a15642ae800d00120df42138023002227cc70c85eb114624a47b3822902be13fc30f85a1016e073c1b084631eed0046006837d002a10a400d8395002200240118559004e08a427f861f0b4216b40168a3b01922472016c2290ab215740af80b703fa073c01b8d2f1d9a1e246f182e7110a0eda013c6d90192226a011c1a30976060c4618b1904522f141b380548023068c0048023004e150c5e080110dc60a2c48e40118ade004200dc41f03461e8c49d828b020a1bea00acad50036003401680a900120df401e801501ae2d547b38030802b37e446a8803011e00544ae815f013100b6006801b0152190c6fc88d510060acc4ae401b95aa003400d802d0202003400d839500120df401e8c0106fa068c25c80110d2e0dfc5848b0700ee035c5aa83c3006101de40188d4807b068c25d81831cde252c05588c3163208a41598afd1a3500b60d1800900463f6c013c395080a06a410b802d06fe12e4120401b801a068c00d800b054e0024006837d004e068c00d800b0c86028421f803d0a82041475480f101ae01dc2978b3715f623ec071875480ef0df403b83df1152136c4014077889e161c2fd84db0be21cfc45488b3199e21ea01ec4b9185a0dfc17f82e701020c1a013ce6f129602ac4618ab304520acc7db401b86fa003400d8009001a008c047802708c200f2013c37d034612e4008869706fe2c1c045895c8023068c25c82e7091619340a480108047252c14587068037002400d83d9080a068c050843f024a309c1738367004e315c5f58b42803710140d1818311862c6404b400d801a006c41b401d872a15042308c751a0a01da00dc0c1001a007401180b10036024c3558607159602242a386370c222a6c6c08493159e03fc0cb830a8127008c00e80918186013e0b9804080470034011401b801a20dc006801d0182251401180b101120a3c02783f309b6006c35088a70a8e18c42f080c30802227c1c48d5b01f602343588738809f22fc159804e811314d42998a96809f02c4027854d0a9227242938ace809f314407c8ce880470024563401d95aa0036004800d003a107c214802307ee109c027881b0a860e4c0448c7500ee0b9c24540898012040435b404f8012003400e841f0852008c138800d003a10a4405800d003a107c0048429004602241ca804f08560b9c629872c81130f843eb8105051e1a3a027c009001a007420f84271052204410b8088804720f40278023105602d4404401d803a00340578009001a007441f8093018e02fc04888431d4e09bc0d380ca818f0024006801d107e024c2a180db0726031c63a804081b7098c0658ea70f81032e1fb852906fa346c2eb8d611c86161c67485f90fc2198432f87cb1036089c11585fb06aa045c28580b90af232c42c640c79d5617e2049c01d001a024c057c4db05c9024e004800d003a20fc0578093017e206c412821f1f4e0b544238e8b030e202a05fc7c11ece1c62049c00d003a0fdc0578009107e024c0208395029630046978c5104de1f0467440af84c61f843e5882505663e9a049c009001a20fc1738093072a119460081348127007400682630bf2041438c8fa710490076006884c80370f540428448801b006c058800d083e10ac00e895d07ee21844a9893d0eae06346b58cb31ece0e5431888fd01fe18547d18956803b10a421380b1017e0a3c00e809315061c347558a4e81270fdc6598637012615ac760401d87ee10a421585590aaa15741be8c510a8e18dc2b584fb012612f42728fdf060a00740578a4e812715641be86370ad613ec214842b018e138c049804114aa052c75d409389c6024c18287110f6e0e54064c2e70d7d031e4658eff01870b9c05d40bf8856107c0d7806b15861ef405ac39505ce314c2328da0815f0e541738c52801b006c058800d015e136c43040af92ba02bc2a1895301223aa443140af87ee14a41be892f1c52324431b86390c6610cc2b585ff09f613fc22a84e3044a04ac16882bd015e218c31340b1896211847a9819b18ba0dbc0588f310fc502c60b9829a81230fdc1be85331966324467486370c7210cc2b585ff09f613fc22a84e3044a04ac16882bd015d0036060800c811f3d2432189190496118c253400d80360df404780b901220fdc6288c910a8e18c431b86390b9a15ac2ff84550256045c05884db082603cc45588c90c3a118c1798c3911220c6407b800d00dd02c6219852f09f6) (q (ReplayFast.packedGroup 6 0x3e640bb807d1d4102ce1c9853f016504260218393076232940848c751a963f64175811d0021042629f83930192002402183b1021604ec1ab8108821703240858ddb1b5601247428202821714fc1c9800900860ec40868c5f079a042a086c393019200240218c8b076231bc632810b9afe04261758e3d042a12e205dc46b03ba3e7426a82a88087010c03ac0c90245010e652804308d2049403a404380120ebc00e8087075e0324645804306fe32941c9802901762cec1e48c7502aa39ec0084075872614fc7be814d1c7d010e02480431b6500a663f802900ea0442064c10b021204346528009024a032416840bb896602ec25c410b87260edc6528009024e04b4175810b02fa0042085c20b040a042c77a412d994a0492095c00903ae0c4c0d04127809234b41678202816731d423580b2824b08cc0084123849e06b2090cb2912b5047e1a48004823714f455540a782ce029a087c38f021d046667480091ce9043e1f18212812300240488992820f0a0c00186bc81e3000c07840f98a5603e2082c009044503d621880f481e7108c079410180120fa207fc4210671035e29980d681fb05bc0cc40fb89da0d7a07cc4d102d503d6270834081e7134c53340f1834a2122077c17d005a0102076c52f0566136c32240df801209fc4d640db9a0a010206cc00913c501a6034880881af14e4555401180060042065c76504fe1caa064cbef040d031e05880c585020a24060c00312b902fe2778eb2816f0024030862e8163000c05840b5930a0dec4d740b1801202c473988e8816302c4004828f136102c600486c6815f075415f82a8815300244c38003124a0a0c53a40179286005c41a40a5888e0d7422540a197b630c42488c128133344c21f409782123cac6ee40958012000c0d7818d0506025201ac009006902564c68427134900b60bb8fa11c7a02540168049191e347c3c082cf06ae03642328489124207640ab84b9012e03d41a38e6b0699025e5388fea812b05dc0ed8c8e812713c411081510d11024614688de811f09fc14389328117208c14187d48113102421f407f80fe217a041c14300c901f608e8e3b046605f410a826480f305040414077801219c469e8a1c80e31e040a080a31d9a01140b98e1680d3247413f898280b30c44220869480ab116c62285f30c0237c2025c52f056a18aa01fc4e50c1900f67c384631eee36d419488af03ae002c6bf402f9de2170a00bc27f1345002e1b284f68013000c0058009002e06ec126819f1d590086174801c802317e4008401d88ca05dc2444009802e00246b48ae0802f030400b4019839e3d2a00bc00b002e3e1c0be801d0d5600640108aa714c22a844988041196608c431887990bc2012c01740218042006400e86ab0016005c7c381e91536314455189fb154a310c2a340219556006600e84010d56002c00b8f8702fa0064020837f03e200845728a1905e60bf4608402182fa01047c3803d080205f402081f10d560dfc7c383e70272304200cc01d0016006401082310f2500860108019003a005c0258a8b043e286a010caf10033005c00e8021007e002c7c3801904623f4201fc1e9001500860058017003a1aac01f85350a8e18c42f086370b9a00847c3801907120e84025c2d5017500867c38e5b05aa2dac53b89ef00422a0a01fc01d035e007400580171f0e00fc01ec03d15d100fe7c38e5b05aa2a3450e8ad502720df418b403d943a2b540388aee803b002c00b817d0f0201040f88f871c76012c01b8af1143a2b545748aab12ba296c03580710a5e13645778f591cb6275c16a8d98803329dc5418a8700e227ba00bc019002e00241bf86ab004a100400e85350a8e283431885e114f61b9c524401d85de2a5452f89f5162a28a200cc0170016007401e823303f1005e00582310016007400482331da600f400b8e9500323a540768c490189005e355878f15c22a7400b8a7b18a23a7a01ec00b03d200f474a8217003300245708ac701f22a7429a8018807b002456f8ac7153a2b5c506807115b50076005801d02fa065c0f5402d809238ea00ec0090039009e0af85e88023213404a895c8017009c00580110ffe0a344874027804e002c5044027805a009c008800b014a02c450d8a13121e2234299828f0566136c36d8abb1b9227ba016c0270022002c0164039800a0eea018c5470c6e15ac1e5402d814a02c462880f91436243c44684db05662aec67489ef0852030c4f040278012002c506401180162872006caef1b9a006c574400b80160034569400b8016004400681a480170304005402388c61a2200ec069129900662a386310be22a743d889cb199e2ad2005c01107ee14a4006800913fa151c31880270582002c011802d08c20064200801d007a00c401c80410c4a36341bf84610a82127424d8481078e06242ca807d18ea10545458111162a0f92018cfa9006100f6213881d051a249a01cc46113fa151c6da8329024e13bc4f38387007212740f78a8b008a33c200ec3f713fa151c31c85ff0c62178421f8b2114d22c34619844f0062126c00e403187ee27f431a841319d1007660b830301bd0066004800d0022009c016802307ee0b0400e89fd0a8e18c42f881051e360062016c83b051a2522011c00d0022009c16084b9004600b4018800b007900c6018846313ce0ca46c6403d9db2) (ReplayFast.packedGroup 6 0x18146a1815d092906fe27d84e3192906ce0ee80491b0a0b2c1b5403f8352051c0108015097a06fc0ac815f000e13c4001803f019217940d2812f00821ab405841a58352004417e81a5036506fe010831f01fd06b60d6814881ff12f400a81a908b2057c096800708ed0086091802d034200b415080db03c600840448011054200b421980db02b204bc08480ff19ce03ca010c2a101b600b4010801106fe06840e98159063e06fc61041e3863e0562010c02d004104b6096815e824703ac09141a7818a069a0c6cd83098d047608e803b03190786064809b023100f608d803d0242159c1c7814883bf038405c41d9816a02e20ebcd8b02d5075605a83b283a7051c21a814883a302d403840558716015203bc31900ed073618d807683970b5c03b41c985e601da0e3c3df00ed07161f580768387102422141bf88120cc205cc41d017106ee19480b8837310ec05c40eb81d602e200bc009002d06de1be8076805f116c0b38fab047e00ba05bc52f016e2bd20dacd3505aa1b3403b41b3896630720d7c14708560462066c0cd00ed048611f823d024105ee062817882d305ec13f81688203031408041ad81b601dc16f833b017203ac6ed4015802a2b82020c015008100f600a803c835700543d04019802a006205bc015016d024600a809080d3005403440cb802a032a047c015011d046e00a811a802f005400b407f802a01fa0d4c01515d104e600a8138834f0054428400d802a003203dc01500f501ae00a806a804b00540124067802a019a0d2c0150da9068600a81f0833f0054123419b802a1a5a055c0150155066600a8f48800f00540034197802a37320cac0151231064e00a86f283230054339418f802a2a620c6c0151305062e00a8a56831300545204187802a1caa0c2c0150f59060600a87b882f7005441a4179802a21320bac015114505c600a88d082d7005445e4169802a268a0afc01515e1056600a8a5a82ab00544eb4149802a2aaa0a3c01515a904ce00a89b0825f00545464121802a258208ec01510dd046600a87bc82230054454410d802a1f22082c0150ec9040600a881881df005452940df800600b47ba804281b7005457740d9802a2352064c01512b903061c081ca816b0e5405c40af8b2a318c669405f88ce016c02f81e10dc1016602c807681533ebc05c401580120052042cd11017101c620b80b880c3377c05c4057891e14ea027c05b03bd013602480b9025e03ac0578c8b06ae01941668325073501060268ae11aba0102026c549012a00b43de8af1099e34044ae804b0c32006406f404181822a34020808d013639b43de404189a2152404a8a8d15aa010430586090bce370c69380b9155636ac02587bd009204bc0864041951a18b403b403d928a1d5447d8ccf126500e623281108063126c1f34015820a000c0308077007a1d1c0268039009e005404a8d39008204846748537006101061418031099e26ba018cce90a161ba44c68d5908c20b542414015800600f469c804d00c2041447886e905ce000c02780150506256c0188952802b00f40268061020a23c4374801505ce000c027807700721d1c7ab8ce9008203644d080710ec5010637480310081013e030804d020a013c03b40398072013e1ea8085015100e601c8f8701de04740e78057009e256c15a875280af255c14185c8809f2dfc020c7bf135100f60308105000601d403b8147008214dc141894507ee0df42a386310c6e18e431985e10ad617fc02680c3012a324422a8433022e24ac332804f10c2396c01e82d51bae02e2027c4550a52136c27f84fb042201cc271835500ae3a8c2c880b902660adc064404d80c2013c082404180ee01041fb89a48083000c082806100ee02d4026804102fa1cdc4c6898511d621c41598186809b01840828499016a025403081470006118c082898d11d621c415984db009a0b54745848305f61ba40c240b580c20414061810500c2000c1bf846301b605f40aa873700ea23ac43889a5130a04040a480b51aee014c3b3803b16be2bdc1ff811882ab1c6c6bb810082931cc41598d770d35051e0018abc820b000c0824061828e0184765414780c20c2209fc0c51272213209ac2df00ed04be09d8e54825b0de403b412b861a01da094c31500ed00d601a85ee824f0b8403b40c786fe14bc58580c712890496051813e82233b646828173097100667c3811d00322ba2086c0eb015e322c032410b849e0aaa054c3f10151042616e8076820f05cc0ca81c481e3070c16840e580ea02c206fc0c5109903262a5864a807300e443140a987ee02a2043c08701c9015e043805680170cac278800b06ca0d0c34240c580060312063c0771ec23cca062c009018a09fc14689b0818b068c082895c817302e4561401582fa005205cc003127a00247a140b18162041c38b40918012258447d827f0fe101a60048068811f256c06f80f081170244047808a8123002404887e8816f24743aa803b10bd02ce19381290989021e0018667001219d4141866c80eb031405c80b080530f4c64083ce80230324014811300923294004801100063294021c0b7018e1c5a008c07d002100a6014804307260ec4084853f016618ec0bc40298212002465280c9072600a4021807508d6125c1e8851f0216021c25984c1002204941bf812b1b09042e00480430212))) (q (q (ReplayFast.packedGroup 6 0x96010825102ea01fc693811080430094010815502f6009404a8251003a37ec30c802d0066002403c8042806714bc012815f004206640bd82ad012a00746fd8619005a005431f85bf0466068c0f38067033e0bbc0d0837f1a36050464d8bad00e600cc0b082d0805b057c016817d00323f2406d402582f600942978095000a0944431804100aa05cc7674055803a0152020c041047e0254297815f003a09440028863033219142ff85cf004a068c07b8147036e04bc01f81c500ea027402b844f08aa057408b806f1a6a0b540e64057812a14bc00e8251000a218c0cc855f0b6a0104228809d00ea009400486450bfe068c07b81c508aa113c08b806f02663bac297801d0c8a173c31f815f0962358403b81cd03520e7402b4041800a0552012c251008200940408199002a025400e852f0c56182423d8127025d0206012801502ce05d40cc82510082007404a816b008f07140938046804f144403d817902320f5c013407b833201760158148803b057c26c815900ba135c00a84cf003a036a038c1b7028d017626d80d8803b118c00e817703b60172034cb910171017e0d08d6080b70dfc0d081c916b501660108118809f052409780171a4d011606280fd02f100ae002802b02bd00fe29786270b5e097c0ae81b4805700240d7803f009a14bc12883bb01b2136c31385af018a00ac005812f023206440998147047a097c0ae816702ca005402281a91aba06dc0818b990b06358448081170262072c1c684eb09d2021a01fc02b009a03640a3854901b6143c2a7854b04a20eec0d7800b025e04646ae81b7074624042f284330bb602a40ac810901e900ae026800b04a2005e0f0812e802308f4099400b81ca00ac01f816f0056005c001803f097603241ff8011002a053c0a6814b1efa02bc02c82d500b6036c263800b019900fe0018017015600ac0ae8015072601040278ca5035e31d429f81a908b205fc71c803e80b706bc02d8c9a809f005c021402b802e00ac0018043155a0b5465281af002a013c02f80db19361d7c703405f83b611ac02ec209068a132a027c0170006010c65281af155a0b5400a80411936036c23580ab009e093c2c581b11a1e024a027c1af002a01040cc8c79009e005202dc2b50231013e064804982ce0362015c01701ca0bac5564029823a041200bc01707fe039200bcd0901ca005c0bb8393002e32947558aad02e611fc24080531e02052c014802b00b60174772868909ee001c0d38b688053005c55684810726329475581731e02014c1ff8ee5034e2c445b2812902562d842208b5c802f1e0403a80b1155a0ffc0018069072600a428f8d4f00923784127815704123b3c00b404980ea02c41ff80291e1a04dc1b68393155a147c6a786bb01ba04f40a2809700ca33740ce88b902ae0122014c07501620ffc0d0837f0d7601a41c9802901ba04f40a28ee500e2017c032804f1bba337445c8ea10532041a02fc37106da0da467f800700bd01c61ff839307a60f342cd857f00e22cc40038c231756102c617402980ea02c41ff86bb03420dfc55682d5000601a40d7800918fe3784014805d005601f41dd819b016e01ec1e98f3702a615fc0ad81cf003501ee1b881b906d2152c67f864501b61774079815880530ffc1c98029018a05e41ff86bb172a3b3c6a6848501e206f443b8d3b02b501a665280e480bf30545a0812b1855005e16a8fe5034202dc062808f00d2005c048810d030e15343e14055800e0032024cceb031a13bc14c80c11d41011676781788083218c01283ba807f144406c815f014e032200dc1a90036036a01cc1d70311001600280548037001c00d4005804a00840248041000a039c231807b05ce030c01c80b30102017c163803f03860114766824f016236e40e98b1a80f7008405f4025804a012403d804d056602ec0e9801509be01040708a93025e0224010800501d6034c0748ecd017a0a94022858881a70084002804d04a2005403d8167004a02ec024808903a60acc26f804101c22a4c09780d301ce070425982c701f6017c0a18045024a2c6c05840eb804a012403d804d056602ec0e9801509be01040708a93025e039c044802102ce00145e584b3058e03ec02f8045024a0f642028bc681a7060c25d8bca817f01d405f4025801204cc02680bb00420a0401280bf9aee02c205dc0030086329402a40ad82d606dc0b84083838e2dea02ac055008101ee01080d880ab0384026809500420014024854b01b2057c09780ed071617dc208831d08d6263a026c0030191012607580418042042c002403f8276020a010c123007e01040ac812d02be01ac0a38021002a14ac2a5804901b6116c18f8e970266000c064823d009a0044097807b071609f407985d90c02178c12e8ba8809b074c0a4811b01a5012605d803f807e039c02481dd162602fa024c0eb01c201040ac815f028e008400a80db009200440d6404982b204bc03d80548083051c02481b302be000c02680ff01c2044c08a804100223dd40db814907b22dea020c0db008202b2089c1b3059a047a07fc04902da3f5a01fc021007e03ac07f8159009206cc1ab81130006001c2788141034a02b207fc03f01d606a40108015066a057c09681bf01b6001c07f840d063a076403d403f807e036c0dfc021002a06cc0ac84dd0352057c09681bf0c3e) (ReplayFast.packedGroup 5 0x8cc1d2804b00b1003e0d78549077628e401a801f015a3582006c17b0352004c06d85490006004400580d709e2001c006801b002a39bc0c984b30012151400e80a301922e24090825b001e2f341c38c74803b001c008800b0352036c22f8549035e381c322863f1b5217dc18e803d016a01a200dc0c3002100360088013000e13c40bd800301de006c063800900fa218c6bb81af0019006e009800709e200661bf81a1096630c200bc00b016a06ec04c8016802705ec00880130186002c17e84b30022002c00d81d30112006200dc0110376005c235809e803304e460d401783760742009c00903420dfc008800b05fa005c0bd81a90006004c11282330472066c6bb8051077602dc0d7801d0392016c00c8aff1a3500660b8818b00760602009c011001606841bf817b05fa005c0d4801300c600640a0801b096601f4029802302a200740e4805b17ae00a41398b9e803b00440058148803706841bf80110016006a00cc1a106fe004400582fd05a2006400dc139182500662ea80630966008c5f7810a802706841bf801100160bf40d4801900260b442c08f8f107205445f780a100c212cc7dd8cfe802705ec008800b05fa005c0a2813d01a2035470580650026021408382ea803305ec008800b05fa005c00c8145027a382c0328013016a07541d882eb019e041a009c1a106fe00440058fbb03a6186c009401983420dfc008800b05fa06a41688f8f0032029460981c9031d00662c080110966063467f8bef08a5005e008800b080a0f641bf81a102723042008c04d0032055400882b500b2006a008c021035e14bc00e80270abe16d4004801100360084128801704be05743af401b804e006c01081af0a5e094400e83bb02d600ac68b8024804f006c06c812f0a22143c2a98021035e09440a380170ebe057412f85b30bce07141d1401b8036040400d801904a202440f3802700360944015808a804f00241c4801b03ce008400e816907ae009c65880ca8037079c00d802b005a05740b38015006604bc0ca807b028e33ac1eb8401096200c409c8b008067008408c8033004206bc0af80ed0bce04bc04d8d27028d00ce0f3805d003500b609780210232006c0f3802b056600840d7852f02be026c01680ed077a179c2d780090a2e097c11e81aa805b144412f85b30bce00b40a3401b82aa00660a38021035e14bc00e82ad0a9a157c2da823f052e094400c812f002e03640bd825f02ba059c00a803f032e3b3c00d402d80420944027401982f600640168014803315342978021035e0074156815f0c56186411f82510032036c09781e1007d00b601081af055a153400e8047025d)) (q (ReplayFast.packedGroup 4 0x5419a855905aa03dc03880110016046c09080f908b637c430185bf02920e44302861f0c2602d427f84fb01b204cc0aa822b044e139c036802f19da0aec000401b802202d40058c5305aa0014001801910c6001c00d82e7002a326c00b80da8037004405f8019800a000c064801b00320ab40aa401b835e01ac06f80108033001c00880190036007400b8192803b3dcc008401b82b213640af4019800e006400a8f8702f5006600180c90a5e00140cc801902b2068409a815f1b1231ec062803702ba39840bc4019800e004400c801781f6005a00cc003019214bc00281990c7e184c2af85c50c4e00240908011016a036c22d8ef102ba058c0bc8233040a073c25f8155063a077c66b4005800e0114002400f81b2046401d8af70f85003601c8184800b000c00283bb035e001c008800b02f6003400780150032051c064814902be03640b381c7036e28f46aa80db0bf603ec22781d3002d00660078005002700540d780030192056406c812d0232059c01d81351b1d003e0bd817302f63b3c003400d8022066c47880aa800f039400984f1000e003c00c8013001e03bc006800709e2004400281af02f6036c2a48003018e002403e83bb00be057a007c01102f6030c0068013000e00140d780db0a9205ec0d48003002a39bc0c9800f0192) (ReplayFast.packedGroup 3 0x22002c0a480030022002c00081d30012051c0af8133083e06dc041810f01c2038c058826d0231000e00281548003001400480070006004400c8863000206bc006801701b60324090800f05aa0b9c64d8014801f06bc008801708260664297855f0b6a0214046825f02ba15bc0248014801b00040d7800500060064431801103320024003819b06fe068402980b70abe05640af85b5019204fc090800d05aa02140098ec704690036007800c8003006400880bf0036004400280030032218c0048007002e036c064815f002202d40058c5305ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23461 : (runProg 6 (evenMask 217) (s23461,get4 s23461 0) p23461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h66 h75 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s23461 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5138,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1105,Z1105⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7798,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3763⟩,⟨⟨(R u71 Z367 71),(R Z5248 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1397 28),(R Z5781 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2602,Z4743⟩,⟨⟨Z658,(R Z5353 u100 100),Z658,Z658⟩,⟨(R (R Z1817 u67 67) u97 97),Z6639,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u57 Z2933 57),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z908,(R Z5461 u120 120),Z908,Z908⟩,⟨(R (R Z2078 u100 100) u112 112),Z7167,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3417,Z5004⟩⟩,⟨⟨⟨Z162,(R Z5162 u120 120),Z162,Z162⟩,⟨(R u71 Z1174 71),(R Z5710 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2354 62),Z7834,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3828⟩,⟨⟨Z478,Z5273,Z478,Z478⟩,⟨Z1485,(R Z5808 u120 120),Z1485,Z1485⟩,Z2648,(R Z4777 u112 112)⟩,⟨⟨(R u71 Z739 71),Z5373,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,Z6790,Z1893,Z1893⟩,(R u121 Z2961 121),Z4911⟩,⟨⟨(R Z968 u67 67),(R (R Z5491 u112 112) u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z2157,(R (R Z7276 u52 52) u75 75),Z2157,Z2157⟩,Z3528,Z5030⟩⟩,⟨⟨⟨Z270,(R Z5184 u120 120),Z270,Z270⟩,⟨(R u57 Z1248 57),(R (R Z5736 u112 112) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2450 u112 112) u127 127),Z3874⟩,⟨⟨(R u28 Z556 28),(R Z5300 u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1582 96),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2741,Z4802⟩,⟨⟨(R u96 Z796 96),(R (R Z5400 u112 112) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1950,Z6877,Z1950,Z1950⟩,(R u121 Z3059 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1012,(R (R Z5558 u63 63) u127 127),Z1012,Z1012⟩,⟨Z2212,Z7517,Z2212,Z2212⟩,Z3591,Z5059⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5207 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5758 u120 120),Z1322,Z1322⟩,(R u121 Z2535 121),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨Z1726,(R (R (R Z5862 u63 63) u124 124) u127 127),Z1726,Z1726⟩,(R u62 Z2792 62),(R Z4856 u120 120)⟩,⟨⟨Z877,(R Z5429 u124 124),Z877,Z877⟩,⟨(R u71 Z2010 71),(R Z7029 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319,Z4962⟩,⟨⟨Z1064,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1064,Z1064⟩,⟨Z2248,(R Z7630 u52 52),Z2248,Z2248⟩,Z3708,(R (R Z5087 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5146 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2295,(R Z7810 u52 52),Z2295,Z2295⟩,Z3780⟩,⟨⟨(R u1 Z389 1),(R (R Z5255 u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1404 28),(R (R Z5786 u120 120) u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2611 u118 118) u122 122),Z4754⟩,⟨⟨Z679,(R Z5358 u100 100),Z679,Z679⟩,⟨Z1823,(R Z6683 u52 52),Z1823,Z1823⟩,(R u57 Z2939 57),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z935,(R Z5470 u120 120),Z935,Z935⟩,⟨(R u57 Z2086 57),(R Z7172 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3446,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5166,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1195,Z5719,Z1195,Z1195⟩,⟨(R u62 Z2362 62),(R Z7844 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3837⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z5283 u124 124),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5815 u63 63) u120 120) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2662,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5380 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,(R Z6816 u52 52),Z1905,Z1905⟩,(R u62 (R u57 Z2966 57) 62),(R Z4918 u120 120)⟩,⟨⟨Z973,(R (R Z5502 u63 63) u127 127),Z973,Z973⟩,⟨Z2162,Z7303,Z2162,Z2162⟩,Z3546,(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z293,(R (R Z5190 u120 120) u124 124),Z293,Z293⟩,⟨(R u121 (R u81 Z1270 81) 121),(R (R Z5742 u63 63) u127 127),(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,Z2461,Z3878⟩,⟨⟨(R u28 Z563 28),(R (R Z5306 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1640 96),(R (R Z5845 u112 112) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R Z2769 u118 118) u125 125),(R Z4824 u124 124)⟩,⟨⟨(R u81 (R u65 Z840 65) 81),(R Z5405 u120 120),(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6883 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u57 Z3129 57) 62),Z4941⟩,⟨⟨(R Z1020 u92 92),(R (R (R Z5571 u63 63) u112 112) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2223,(R Z7562 u52 52),Z2223,Z2223⟩,Z3642,(R Z5071 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5215 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5765 u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u121 (R u81 Z2548 81) 121),Z4329⟩,⟨⟨Z629,(R Z5325 u124 124),Z629,Z629⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z5868 u63 63) u124 124) u127 127),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2831,Z4860⟩,⟨⟨Z883,(R Z5445 u100 100),Z883,Z883⟩,⟨(R u71 Z2018 71),(R Z7036 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3324,(R Z4972 u112 112)⟩,⟨⟨Z1077,(R Z5666 u100 100),Z1077,Z1077⟩,⟨Z2252,(R Z7687 u52 52),Z2252,Z2252⟩,Z3715,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5151,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2320,Z7823,Z2320,Z2320⟩,Z3789⟩,⟨⟨Z447,Z5260,Z447,Z447⟩,⟨(R u28 Z1414 28),(R Z5794 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2632,Z4762⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5363,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1831,(R Z6729 u52 52),Z1831,Z1831⟩,(R u57 Z2944 57),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z942,Z5476,Z942,Z942⟩,⟨(R u57 Z2099 57),(R Z7203 u75 75),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3472,Z5016⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5174 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1213 96),(R Z5725 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u62 Z2368 62),(R Z7848 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3859⟩,⟨⟨Z503,(R Z5289 u120 120),Z503,Z503⟩,⟨(R u62 Z1510 62),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2696,Z4790⟩,⟨⟨Z773,(R Z5387 u120 120),Z773,Z773⟩,⟨(R (R Z1922 u69 69) u97 97),Z6858,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3018,Z4922⟩,⟨⟨(R u28 Z981 28),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7481 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3568,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5194,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1288,(R Z5747 u120 120),Z1288,Z1288⟩,(R Z2477 u64 64),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z585,(R (R Z5310 u120 120) u124 124),Z585,Z585⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u62 Z2777 62),(R Z4840 u100 100)⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R Z5410 u124 124),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6906 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 Z3182 62),Z4947⟩,⟨⟨Z1032,(R (R Z5583 u63 63) u127 127),Z1032,Z1032⟩,⟨(R Z2239 u75 75),Z7584,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3663,Z5077⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5221 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),(R Z5769 u112 112),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2579,(R (R Z4617 u63 63) u127 127)⟩,⟨⟨(R Z649 u69 69),(R Z5333 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1765,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z1765,Z1765⟩,(R (R Z2872 u120 120) u127 127),(R Z4869 u112 112)⟩,⟨⟨(R u81 Z892 81),(R Z5450 u100 100),(R u81 Z892 81),(R u81 Z892 81)⟩,⟨(R u71 Z2023 71),Z7094,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353,(R Z4991 u100 100)⟩,⟨⟨Z1082,(R Z5672 u100 100),Z1082,Z1082⟩,⟨Z2256,(R Z7725 u52 52),Z2256,Z2256⟩,Z3735,(R Z5113 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5155 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7828 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3806⟩,⟨⟨Z456,(R Z5265 u120 120),Z456,Z456⟩,⟨Z1469,(R (R Z5800 u112 112) u124 124),Z1469,Z1469⟩,Z2644,Z4768⟩,⟨⟨(R u7 Z720 7),Z5369,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1843 u52 52),(R Z6760 u75 75),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u57 Z2948 57),Z4904⟩,⟨⟨(R u81 Z947 81),(R Z5486 u124 124),(R u81 Z947 81),(R u81 Z947 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7227 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3501,(R Z5026 u120 120)⟩⟩,⟨⟨⟨Z266,Z5179,Z266,Z266⟩,⟨(R u96 Z1225 96),(R (R Z5731 u63 63) u127 127),(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2408,Z3863⟩,⟨⟨Z546,(R Z5294 u112 112),Z546,Z546⟩,⟨Z1553,(R (R Z5831 u63 63) u127 127),Z1553,Z1553⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z4796 u120 120)⟩,⟨⟨Z785,(R Z5394 u120 120),Z785,Z785⟩,⟨Z1937,Z6865,Z1937,Z1937⟩,(R u57 Z3032 57),(R Z4930 u112 112)⟩,⟨⟨Z1002,(R Z5539 u120 120),Z1002,Z1002⟩,⟨(R (R Z2188 u110 110) u122 122),Z7498,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3582,(R (R Z5054 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1300 28),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u57 Z2509 57),Z4127⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5315 u100 100),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1715,(R Z5858 u124 124),Z1715,Z1715⟩,(R u62 Z2786 62),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R (R Z5415 u120 120) u124 124),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,⟨(R u7 Z1993 7),Z6977,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3191 62),Z4952⟩,⟨⟨(R u81 Z1054 81),(R Z5655 u100 100),(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨Z2244,Z7624,Z2244,Z2244⟩,Z3674,(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5232 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5777 u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2585,Z4734⟩,⟨⟨Z653,(R Z5337 u120 120),Z653,Z653⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6155,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2888,Z4879⟩,⟨⟨(R u81 Z899 81),Z5454,(R u81 Z899 81),(R u81 Z899 81)⟩,⟨Z2042,Z7124,Z2042,Z2042⟩,Z3382,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1100,(R (R Z5678 u100 100) u124 124),Z1100,Z1100⟩,⟨Z2260,(R Z7774 u52 52),Z2260,Z2260⟩,Z3758,(R Z5132 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5141 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R (R Z5687 u100 100) u112 112),Z1114,Z1114⟩,⟨(R (R Z2291 u112 112) u124 124),Z7799,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3775⟩,⟨⟨(R u71 Z368 71),(R Z5249 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1398 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2607 u118 118) u122 122),(R Z4744 u112 112)⟩,⟨⟨Z663,(R Z5354 u100 100),Z663,Z663⟩,⟨Z1819,(R Z6647 u52 52),Z1819,Z1819⟩,(R u57 Z2935 57),(R (R (R Z4888 u63 63) u112 112) u127 127)⟩,⟨⟨(R Z916 u66 66),(R Z5462 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7168 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3422,(R Z5005 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z5163 u124 124),Z163,Z163⟩,⟨(R u71 Z1175 71),(R Z5715 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2356 62),Z7836,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3829⟩,⟨⟨Z479,(R Z5275 u124 124),Z479,Z479⟩,⟨Z1487,(R (R Z5810 u63 63) u127 127),Z1487,Z1487⟩,Z2649,Z4778⟩,⟨⟨(R u71 Z740 71),Z5374,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1894,(R Z6791 u52 52),Z1894,Z1894⟩,(R u121 Z2962 121),Z4913⟩,⟨⟨Z970,(R (R Z5492 u112 112) u124 124),Z970,Z970⟩,⟨Z2159,(R (R Z7285 u52 52) u75 75),Z2159,Z2159⟩,Z3531,(R Z5034 u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z5186 u63 63) u127 127),Z287,Z287⟩,⟨(R u57 Z1251 57),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2451 u112 112) u127 127),Z3875⟩,⟨⟨(R u28 Z558 28),(R Z5301 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1584 96),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2744,(R Z4806 u112 112)⟩,⟨⟨(R u96 Z798 96),(R (R Z5401 u112 112) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1951,Z6878,Z1951,Z1951⟩,(R u121 Z3060 121),Z4937⟩,⟨⟨Z1015,(R Z5564 u124 124),Z1015,Z1015⟩,⟨Z2217,(R Z7520 u52 52),Z2217,Z2217⟩,Z3593,(R Z5061 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5208,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5759 u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u121 Z2538 121),(R Z4307 u124 124)⟩,⟨⟨Z609,(R Z5320 u112 112),Z609,Z609⟩,⟨Z1729,(R (R Z5865 u63 63) u127 127),Z1729,Z1729⟩,Z2825,(R Z4857 u124 124)⟩,⟨⟨Z879,(R (R Z5430 u63 63) u127 127),Z879,Z879⟩,⟨(R u71 Z2012 71),Z7031,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3320,(R Z4963 u120 120)⟩,⟨⟨(R u81 Z1067 81),(R Z5663 u100 100),(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨Z2249,(R Z7632 u52 52),Z2249,Z2249⟩,Z3710,(R Z5090 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5147 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5696 u100 100) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2310,(R Z7813 u52 52),Z2310,Z2310⟩,Z3782⟩,⟨⟨(R u1 Z401 1),(R (R Z5256 u100 100) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1408 28),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2612 u118 118) u122 122),(R Z4756 u100 100)⟩,⟨⟨Z680,(R (R Z5360 u100 100) u120 120),Z680,Z680⟩,⟨Z1825,Z6685,Z1825,Z1825⟩,(R u57 Z2940 57),(R Z4896 u124 124)⟩,⟨⟨(R Z938 u17 17),(R Z5471 u124 124),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u57 Z2089 57),(R Z7198 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3458,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z5170 u124 124),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1198,(R Z5722 u120 120),Z1198,Z1198⟩,⟨(R u62 Z2364 62),Z7845,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3840⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z5284 u63 63) u127 127),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5816 u63 63) u124 124) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2663,Z4784⟩,⟨⟨Z758,(R (R Z5381 u63 63) u127 127),Z758,Z758⟩,⟨Z1911,Z6835,Z1911,Z1911⟩,(R u62 (R u57 Z2970 57) 62),(R Z4919 u124 124)⟩,⟨⟨(R u28 Z975 28),(R (R Z5505 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2164,Z7391,Z2164,Z2164⟩,Z3547,(R (R Z5039 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z5191 u63 63) u120 120) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 Z1274 121),Z5743,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2463,Z3879⟩,⟨⟨(R u28 Z565 28),(R Z5307 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R Z5406 u124 124),(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,⟨(R Z1973 u118 118),Z6897,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u57 Z3130 57) 62),Z4942⟩,⟨⟨(R Z1021 u92 92),(R (R Z5576 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2226,(R Z7564 u52 52),Z2226,Z2226⟩,Z3653,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5766 u124 124),Z1341,Z1341⟩,(R u121 (R u81 Z2551 81) 121),(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z635,(R (R Z5326 u63 63) u127 127),Z635,Z635⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z5869 u120 120) u124 124),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,Z2832,(R Z4861 u112 112)⟩,⟨⟨(R Z885 u17 17),(R Z5446 u100 100),(R Z885 u17 17),(R Z885 u17 17)⟩,⟨(R u71 Z2019 71),(R Z7038 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335,(R Z4976 u120 120)⟩,⟨⟨Z1078,(R (R Z5669 u100 100) u120 120),Z1078,Z1078⟩,⟨Z2253,Z7705,Z2253,Z2253⟩,Z3716,(R Z5095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5152,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,(R Z7825 u52 52),Z2336,Z2336⟩,Z3801⟩,⟨⟨Z450,(R Z5261 u112 112),Z450,Z450⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5795 u63 63) u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R Z2634 u52 52),(R Z4765 u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5365,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1833,(R Z6731 u75 75),Z1833,Z1833⟩,(R u57 Z2945 57),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R Z943 u17 17),(R Z5479 u124 124),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u121 Z2112 121),(R Z7204 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5175 u112 112) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1219 96),Z5727,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2401,(R Z7849 u52 52),Z2401,Z2401⟩,Z3860⟩,⟨⟨Z514,(R Z5290 u124 124),Z514,Z514⟩,⟨(R u62 Z1518 62),(R Z5826 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4791⟩,⟨⟨(R Z779 u32 32),(R Z5388 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6859,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u57 Z3020 57),Z4923⟩,⟨⟨Z982,(R Z5523 u100 100),Z982,Z982⟩,⟨(R (R Z2185 u110 110) u122 122),Z7483,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3569,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5196 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u28 Z1290 28),(R Z5748 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2478 u64 64),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z587,(R (R (R Z5311 u63 63) u120 120) u127 127),Z587,Z587⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2780 62),(R Z4841 u100 100)⟩,⟨⟨(R u81 (R u65 Z851 65) 81),(R (R Z5411 u63 63) u127 127),(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,⟨(R u7 Z1986 7),Z6928,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3183 62),(R Z4949 u120 120)⟩,⟨⟨(R Z1046 u17 17),(R (R Z5584 u120 120) u124 124),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2240 u75 75),(R Z7586 u52 52),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3665,Z5078⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1349 28),(R (R Z5771 u112 112) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2581 u52 52),(R (R (R Z4729 u63 63) u124 124) u127 127)⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5334,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1773,Z6047,Z1773,Z1773⟩,(R (R Z2873 u120 120) u127 127),(R Z4874 u124 124)⟩,⟨⟨(R u81 Z894 81),(R (R Z5451 u100 100) u120 120),(R u81 Z894 81),(R u81 Z894 81)⟩,⟨Z2024,Z7103,Z2024,Z2024⟩,Z3355,(R Z4993 u100 100)⟩,⟨⟨Z1087,(R (R Z5673 u100 100) u112 112),Z1087,Z1087⟩,⟨Z2257,(R Z7728 u52 52),Z2257,Z2257⟩,Z3737,(R (R Z5114 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5156 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7830 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3823⟩,⟨⟨Z459,(R Z5266 u124 124),Z459,Z459⟩,⟨Z1470,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1470,Z1470⟩,Z2645,Z4769⟩,⟨⟨(R u7 Z722 7),(R Z5370 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1844 u52 52),(R Z6761 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2955 121),Z4905⟩,⟨⟨Z952,(R (R Z5487 u63 63) u127 127),Z952,Z952⟩,⟨Z2136,(R Z7261 u75 75),Z2136,Z2136⟩,Z3503,(R Z5027 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5180 u120 120),Z267,Z267⟩,⟨(R Z1231 u120 120),(R Z5732 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2438,Z3866⟩,⟨⟨(R u28 Z549 28),(R (R Z5295 u112 112) u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1565,(R Z5832 u120 120),Z1565,Z1565⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4797 u124 124)⟩,⟨⟨(R u96 Z787 96),(R Z5395 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1945,(R Z6867 u52 52),Z1945,Z1945⟩,(R u57 Z3033 57),Z4933⟩,⟨⟨Z1003,(R (R Z5541 u63 63) u127 127),Z1003,Z1003⟩,⟨Z2189,(R Z7499 u52 52),Z2189,Z2189⟩,Z3583,(R (R (R Z5055 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5204,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1302 28),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u57 Z2512 57),(R Z4181 u124 124)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5316,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1720,(R (R Z5859 u63 63) u127 127),Z1720,Z1720⟩,(R u62 Z2787 62),(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨(R u81 Z859 81),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u81 Z859 81),(R u81 Z859 81)⟩,⟨(R u7 Z1995 7),Z7017,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3192 62),Z4955⟩,⟨⟨(R u81 Z1056 81),(R (R Z5656 u100 100) u112 112),(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨Z2245,(R Z7625 u52 52),Z2245,Z2245⟩,Z3675,Z5082⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5233 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5778 u63 63) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R Z2586 u52 52),Z4735⟩,⟨⟨Z654,(R Z5338 u124 124),Z654,Z654⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6281,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R (R Z2899 u52 52) u64 64),(R Z4881 u124 124)⟩,⟨⟨Z901,Z5456,Z901,Z901⟩,⟨Z2044,Z7158,Z2044,Z2044⟩,Z3384,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z1101,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1101,Z1101⟩,⟨Z2261,(R Z7780 u52 52),Z2261,Z2261⟩,Z3759,(R (R Z5135 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5142,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5688 u100 100) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7801 u52 52),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3776⟩,⟨⟨(R u71 Z369 71),(R Z5250 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1402 28),(R Z5784 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R (R Z2608 u118 118) u122 122),(R Z4749 u124 124)⟩,⟨⟨Z664,(R Z5355 u100 100),Z664,Z664⟩,⟨Z1820,Z6675,Z1820,Z1820⟩,(R u57 Z2936 57),(R Z4891 u120 120)⟩,⟨⟨Z917,(R (R Z5463 u63 63) u127 127),Z917,Z917⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7169,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3427,Z5006⟩⟩,⟨⟨⟨Z184,(R (R Z5164 u63 63) u127 127),Z184,Z184⟩,⟨Z1182,(R (R Z5716 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u62 Z2358 62),(R Z7842 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3830⟩,⟨⟨Z482,(R (R Z5276 u63 63) u127 127),Z482,Z482⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5813 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2659,(R Z4781 u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z5375 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,(R Z6804 u52 52),Z1899,Z1899⟩,(R u121 Z2963 121),(R Z4914 u112 112)⟩,⟨⟨Z971,(R (R (R Z5493 u63 63) u112 112) u127 127),Z971,Z971⟩,⟨Z2160,(R Z7287 u75 75),Z2160,Z2160⟩,Z3534,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5187 u120 120),Z288,Z288⟩,⟨(R u121 Z1265 121),(R Z5740 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2452 u112 112) u127 127),Z3876⟩,⟨⟨(R u28 Z560 28),(R (R Z5302 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1585 96),(R (R Z5841 u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2766 u118 118) u125 125),Z4807⟩,⟨⟨(R u96 Z801 96),(R (R (R Z5402 u63 63) u112 112) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1957,(R Z6879 u52 52),Z1957,Z1957⟩,(R (R Z3069 u124 124) u127 127),Z4938⟩,⟨⟨(R Z1017 u92 92),(R (R Z5565 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2220,(R Z7559 u52 52),Z2220,Z2220⟩,Z3596,Z5062⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5211,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5760 u63 63) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 (R u81 Z2542 81) 121),(R (R Z4309 u63 63) u127 127)⟩,⟨⟨Z621,Z5321,Z621,Z621⟩,⟨Z1732,(R (R Z5866 u120 120) u124 124),Z1732,Z1732⟩,Z2826,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z881,(R Z5443 u100 100),Z881,Z881⟩,⟨(R u71 Z2013 71),(R Z7032 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321,(R Z4964 u124 124)⟩,⟨⟨(R Z1073 u69 69),(R Z5664 u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2250,(R Z7680 u52 52),Z2250,Z2250⟩,Z3712,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2316,(R Z7815 u52 52),Z2316,Z2316⟩,Z3783⟩,⟨⟨Z440,(R (R (R Z5257 u63 63) u100 100) u127 127),Z440,Z440⟩,⟨(R u28 Z1409 28),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2613,Z4758⟩,⟨⟨Z683,(R (R Z5361 u100 100) u124 124),Z683,Z683⟩,⟨Z1827,Z6691,Z1827,Z1827⟩,(R u57 Z2942 57),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z940 u17 17),(R (R Z5472 u63 63) u127 127),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u57 Z2093 57),(R Z7199 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3469,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z5171 u63 63) u127 127),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R Z1203 u32 32),(R Z5723 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u62 Z2365 62),(R Z7846 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3854⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5287,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 Z1507 62),(R Z5817 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2664,(R Z4787 u100 100)⟩,⟨⟨Z762,(R Z5383 u112 112),Z762,Z762⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6837 u52 52),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z976,(R (R Z5506 u120 120) u124 124),Z976,Z976⟩,⟨Z2171,Z7463,Z2171,Z2171⟩,Z3564,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z5192 u63 63) u124 124) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u121 (R u81 Z1276 81) 121),(R Z5745 u124 124),(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,Z2472,Z3881⟩,⟨⟨(R u28 Z566 28),(R Z5308 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5848 u112 112) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R Z2771 u125 125),(R Z4838 u100 100)⟩,⟨⟨(R u81 (R u65 Z845 65) 81),(R (R Z5407 u63 63) u127 127),(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6903 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u57 Z3131 57) 62),Z4944⟩,⟨⟨(R Z1022 u92 92),(R (R Z5580 u63 63) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2237 u75 75),(R Z7566 u52 52),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3656,Z5074⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5219 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1344 28),(R (R Z5767 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2560,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5329,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z5870 u63 63) u120 120) u127 127),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,Z2863,(R Z4866 u124 124)⟩,⟨⟨(R Z888 u17 17),(R (R Z5447 u100 100) u112 112),(R Z888 u17 17),(R Z888 u17 17)⟩,⟨(R u71 Z2021 71),Z7064,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,(R Z4977 u124 124)⟩,⟨⟨Z1079,(R (R Z5670 u100 100) u124 124),Z1079,Z1079⟩,⟨Z2254,Z7708,Z2254,Z2254⟩,Z3719,(R Z5099 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5153,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,Z7826,Z2339,Z2339⟩,Z3803⟩,⟨⟨Z452,Z5262,Z452,Z452⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5796 u112 112),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2635 u52 52),(R Z4766 u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5366 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1836,Z6744,Z1836,Z1836⟩,(R u57 Z2946 57),(R (R (R Z4902 u63 63) u120 120) u127 127)⟩,⟨⟨(R u81 Z944 81),(R (R Z5480 u63 63) u127 127),(R u81 Z944 81),(R u81 Z944 81)⟩,⟨(R u121 Z2115 121),(R Z7212 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3498,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5176 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1220,(R Z5729 u120 120),Z1220,Z1220⟩,⟨Z2402,(R Z7851 u52 52),Z2402,Z2402⟩,Z3861⟩,⟨⟨Z515,(R (R Z5291 u63 63) u127 127),Z515,Z515⟩,⟨(R u62 Z1519 62),(R (R Z5827 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2714 u120 120) u124 124),(R Z4792 u112 112)⟩,⟨⟨(R Z781 u32 32),(R (R Z5389 u63 63) u127 127),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1924,(R Z6861 u52 52),Z1924,Z1924⟩,(R u57 Z3021 57),(R Z4925 u100 100)⟩,⟨⟨(R u28 Z987 28),(R (R Z5530 u100 100) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2186 u122 122),(R Z7484 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3570,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5197,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1291 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2480 u64 64),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z590,(R (R (R Z5312 u63 63) u124 124) u127 127),Z590,Z590⟩,⟨Z1712,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z1712,Z1712⟩,(R u62 Z2781 62),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R Z5412 u120 120),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,⟨(R u7 Z1987 7),Z6942,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3189 62),(R Z4950 u124 124)⟩,⟨⟨Z1051,(R (R (R Z5585 u63 63) u120 120) u127 127),Z1051,Z1051⟩,⟨Z2242,Z7601,Z2242,Z2242⟩,Z3666,Z5079⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5772 u112 112) u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R Z2582 u52 52),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5335,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1791,Z6081,Z1791,Z1791⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u81 Z895 81),(R (R Z5452 u100 100) u124 124),(R u81 Z895 81),(R u81 Z895 81)⟩,⟨Z2030,Z7104,Z2030,Z2030⟩,Z3373,(R Z4994 u100 100)⟩,⟨⟨Z1088,(R Z5674 u100 100),Z1088,Z1088⟩,⟨Z2258,(R Z7730 u52 52),Z2258,Z2258⟩,Z3738,(R Z5127 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5158 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7832 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3826⟩,⟨⟨Z460,(R (R Z5267 u63 63) u127 127),Z460,Z460⟩,⟨Z1471,(R (R Z5806 u63 63) u127 127),Z1471,Z1471⟩,Z2646,(R Z4772 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5371 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R (R Z6762 u52 52) u75 75),Z1871,Z1871⟩,(R u121 Z2956 121),Z4907⟩,⟨⟨(R u81 Z956 81),(R Z5489 u112 112),(R u81 Z956 81),(R u81 Z956 81)⟩,⟨Z2145,(R (R Z7270 u52 52) u75 75),Z2145,Z2145⟩,Z3509,(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5181 u124 124),Z268,Z268⟩,⟨(R u57 Z1239 57),(R Z5734 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2440,Z3868⟩,⟨⟨(R u28 Z552 28),(R (R Z5296 u112 112) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1580 96),(R Z5833 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2719,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u96 Z790 96),(R (R Z5396 u63 63) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1948,Z6874,Z1948,Z1948⟩,(R u57 Z3034 57),(R Z4934 u120 120)⟩,⟨⟨Z1006,(R Z5549 u124 124),Z1006,Z1006⟩,⟨Z2207,Z7507,Z2207,Z2207⟩,Z3585,(R (R (R Z5056 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5205 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1305,(R Z5754 u112 112),Z1305,Z1305⟩,(R u57 Z2515 57),(R Z4183 u124 124)⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5317,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1723,(R (R Z5860 u120 120) u124 124),Z1723,Z1723⟩,(R u62 Z2789 62),Z4851⟩,⟨⟨Z864,(R (R (R Z5417 u63 63) u124 124) u127 127),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z7020 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3193 62),Z4956⟩,⟨⟨Z1058,(R (R Z5660 u100 100) u120 120),Z1058,Z1058⟩,⟨Z2246,Z7627,Z2246,Z2246⟩,Z3677,Z5083⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5234 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5779,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2589,(R Z4739 u100 100)⟩,⟨⟨Z655,(R (R Z5339 u63 63) u127 127),Z655,Z655⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z6395 u52 52),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z903,(R Z5457 u112 112),Z903,Z903⟩,⟨Z2047,Z7163,Z2047,Z2047⟩,Z3385,Z5002⟩,⟨⟨Z1102,(R (R Z5684 u100 100) u120 120),Z1102,Z1102⟩,⟨Z2262,(R Z7789 u52 52),Z2262,Z2262⟩,Z3760,(R (R Z5136 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z5145 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7808,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3778⟩,⟨⟨(R u71 Z370 71),(R (R Z5251 u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1403 28),(R (R Z5785 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2610 u122 122),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z677,(R (R Z5356 u100 100) u112 112),Z677,Z677⟩,⟨Z1822,(R Z6681 u52 52),Z1822,Z1822⟩,(R u57 Z2938 57),(R Z4892 u124 124)⟩,⟨⟨Z926,(R Z5466 u112 112),Z926,Z926⟩,⟨Z2083,(R Z7170 u52 52),Z2083,Z2083⟩,Z3443,(R Z5009 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5165 u112 112),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1186,Z5717,Z1186,Z1186⟩,⟨(R u62 Z2360 62),Z7843,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3833⟩,⟨⟨Z485,(R Z5278 u112 112),Z485,Z485⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5814 u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2661,(R Z4782 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5379 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,Z6814,Z1900,Z1900⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4916⟩,⟨⟨(R u28 Z972 28),(R (R Z5498 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2161,(R (R Z7288 u52 52) u75 75),Z2161,Z2161⟩,Z3545,(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z289,(R (R Z5189 u63 63) u127 127),Z289,Z289⟩,⟨(R u121 Z1268 121),(R Z5741 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2459,Z3877⟩,⟨⟨(R u28 Z562 28),(R Z5305 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1605 u127 127),(R (R (R Z5842 u63 63) u112 112) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R Z806 u112 112),Z5404,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1963,(R Z6881 u52 52),Z1963,Z1963⟩,(R (R Z3092 u52 52) u64 64),(R Z4940 u100 100)⟩,⟨⟨(R Z1018 u92 92),(R (R Z5570 u112 112) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2221,Z7561,Z2221,Z2221⟩,Z3620,(R Z5070 u120 120)⟩⟩,⟨⟨⟨Z334,Z5214,Z334,Z334⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5761 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2544 121),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z628,(R Z5324 u120 120),Z628,Z628⟩,⟨Z1755,(R (R (R Z5867 u63 63) u120 120) u127 127),Z1755,Z1755⟩,Z2828,Z4859⟩,⟨⟨Z882,(R Z5444 u100 100),Z882,Z882⟩,⟨(R u71 Z2016 71),(R Z7034 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1076,(R (R Z5665 u100 100) u112 112),Z1076,Z1076⟩,⟨Z2251,(R Z7683 u52 52),Z2251,Z2251⟩,Z3713,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5150 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5698 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2318,Z7819,Z2318,Z2318⟩,Z3784⟩,⟨⟨Z446,Z5259,Z446,Z446⟩,⟨(R u28 Z1410 28),(R Z5793 u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2625,Z4760⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1829,(R Z6695 u52 52),Z1829,Z1829⟩,(R u57 Z2943 57),(R Z4899 u124 124)⟩,⟨⟨(R Z941 u17 17),(R Z5474 u112 112),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u57 Z2095 57),(R (R Z7200 u52 52) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471,Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5173 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1210 96),(R (R Z5724 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u62 Z2367 62),Z7847,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3858⟩,⟨⟨(R Z492 u66 66),Z5288,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u62 Z1509 62),(R (R Z5821 u112 112) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2665,Z4788⟩,⟨⟨Z771,Z5385,Z771,Z771⟩,⟨(R (R Z1920 u69 69) u97 97),Z6856,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u62 (R u57 Z2972 57) 62),Z4921⟩,⟨⟨(R u28 Z978 28),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2177,Z7464,Z2177,Z2177⟩,Z3566,(R (R (R Z5041 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5193,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u121 (R u81 Z1279 81) 121),(R (R Z5746 u63 63) u127 127),(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,(R Z2475 u64 64),(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z583,(R (R Z5309 u63 63) u127 127),Z583,Z583⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u62 Z2774 62),(R Z4839 u100 100)⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R Z5409 u120 120),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6905 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 Z3181 62),(R Z4945 u112 112)⟩,⟨⟨Z1023,(R Z5582 u124 124),Z1023,Z1023⟩,⟨(R Z2238 u75 75),Z7573,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3658,(R Z5076 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5220 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),(R Z5768 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2570,(R Z4415 u124 124)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5332,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R (R Z5871 u63 63) u124 124) u127 127),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2864,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u81 Z891 81),(R Z5449 u100 100),(R u81 Z891 81),(R u81 Z891 81)⟩,⟨(R u71 Z2022 71),Z7078,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1081,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1081,Z1081⟩,⟨Z2255,Z7714,Z2255,Z2255⟩,Z3733,(R (R Z5101 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5154 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7827,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3805⟩,⟨⟨Z453,Z5264,Z453,Z453⟩,⟨Z1447,(R Z5797 u112 112),Z1447,Z1447⟩,(R Z2637 u52 52),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z5367,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1839 u52 52),(R Z6749 u75 75),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z2947 57),(R (R (R Z4903 u63 63) u124 124) u127 127)⟩,⟨⟨(R u81 Z945 81),(R Z5481 u112 112),(R u81 Z945 81),(R u81 Z945 81)⟩,⟨(R u121 Z2121 121),(R Z7223 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3500,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5177 u63 63) u112 112) u127 127),Z247,Z247⟩,⟨(R u96 Z1222 96),(R Z5730 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2406,(R Z7852 u52 52),Z2406,Z2406⟩,Z3862⟩,⟨⟨Z518,(R Z5293 u112 112),Z518,Z518⟩,⟨(R u62 Z1520 62),(R Z5830 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2716 u100 100) u124 124),Z4793⟩,⟨⟨(R Z784 u32 32),(R Z5390 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1928,Z6864,Z1928,Z1928⟩,(R u57 Z3022 57),Z4926⟩,⟨⟨(R Z993 u52 52),(R (R (R Z5531 u63 63) u100 100) u127 127),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7486 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3581,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5201 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1299 28),(R (R Z5750 u120 120) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2507,Z4125⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5313,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1714,(R (R Z5856 u63 63) u127 127),Z1714,Z1714⟩,(R u62 Z2783 62),(R Z4845 u100 100)⟩,⟨⟨(R u81 (R u65 Z854 65) 81),(R (R Z5414 u63 63) u127 127),(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,⟨(R u7 Z1990 7),Z6954,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3190 62),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1053,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1053,Z1053⟩,⟨Z2243,Z7613,Z2243,Z2243⟩,Z3672,Z5080⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5229,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1389 u92 92),(R (R (R Z5773 u63 63) u112 112) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2584 u52 52),Z4733⟩,⟨⟨Z652,Z5336,Z652,Z652⟩,⟨Z1808,Z6083,Z1808,Z1808⟩,(R (R Z2876 u120 120) u127 127),(R Z4876 u112 112)⟩,⟨⟨(R u81 Z897 81),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u81 Z897 81),(R u81 Z897 81)⟩,⟨Z2041,Z7114,Z2041,Z2041⟩,Z3375,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z1098,(R Z5676 u100 100),Z1098,Z1098⟩,⟨Z2259,(R Z7732 u52 52),Z2259,Z2259⟩,Z3739,(R Z5128 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z161,Z5160,Z161,Z161⟩,⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2351 62),Z7833,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3827⟩,⟨⟨Z461,(R Z5270 u112 112),Z461,Z461⟩,⟨Z1472,Z5807,Z1472,Z1472⟩,Z2647,Z4773⟩,⟨⟨(R u71 Z733 71),(R (R Z5372 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6789,Z1879,Z1879⟩,(R u121 Z2957 121),Z4910⟩,⟨⟨(R u81 Z958 81),(R Z5490 u112 112),(R u81 Z958 81),(R u81 Z958 81)⟩,⟨Z2151,(R Z7273 u75 75),Z2151,Z2151⟩,Z3517,(R Z5029 u112 112)⟩⟩,⟨⟨⟨Z269,(R (R Z5182 u63 63) u127 127),Z269,Z269⟩,⟨(R u57 Z1242 57),(R (R Z5735 u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2448 u112 112) u127 127),Z3873⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1581 96),(R (R Z5834 u63 63) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2740,(R Z4801 u100 100)⟩,⟨⟨Z795,(R Z5398 u112 112),Z795,Z795⟩,⟨Z1949,(R Z6876 u52 52),Z1949,Z1949⟩,(R u121 Z3058 121),(R Z4935 u124 124)⟩,⟨⟨Z1008,(R (R Z5550 u63 63) u127 127),Z1008,Z1008⟩,⟨Z2210,Z7508,Z2210,Z2210⟩,Z3589,Z5057⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5206 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1313,Z5755,Z1313,Z1313⟩,(R u57 Z2518 57),(R (R Z4185 u63 63) u127 127)⟩,⟨⟨(R Z598 u92 92),Z5318,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1724,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1724,Z1724⟩,(R u62 Z2790 62),(R Z4852 u112 112)⟩,⟨⟨Z875,Z5427,Z875,Z875⟩,⟨(R u71 Z2007 71),Z7027,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u62 Z3194 62) u64 64),(R Z4959 u112 112)⟩,⟨⟨(R u81 Z1060 81),(R (R Z5661 u100 100) u124 124),(R u81 Z1060 81),(R u81 Z1060 81)⟩,⟨Z2247,(R Z7628 u52 52),Z2247,Z2247⟩,Z3707,(R Z5085 u120 120)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5247 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1396 28),(R Z5780 u120 120),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2596,Z4741⟩,⟨⟨Z657,(R Z5352 u100 100),Z657,Z657⟩,⟨(R (R Z1816 u67 67) u100 100),Z6635,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4886 u112 112) u120 120)⟩,⟨⟨Z905,Z5460,Z905,Z905⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7165 u52 52),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3386,Z5003⟩,⟨⟨Z1103,(R (R Z5685 u100 100) u124 124),Z1103,Z1103⟩,⟨Z2272,Z7791,Z2272,Z2272⟩,Z3762,(R (R (R Z5137 u63 63) u100 100) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23461 ok23461)
